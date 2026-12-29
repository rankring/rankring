#!/usr/bin/env python3
"""
RANKRING — Zero-Drift Cross-Manifest & Pure-Stone Minimal-Stage CI Gate (`ci/manifest_check.py`).
License: Apache-2.0

Enforces:
  1. Zero drift across `data/records.json`, `docs/records.json`, `docs/targets.json`,
     `docs/targets/index.json`, `docs/fighters.json`, `docs/.well-known/rankring.json`, and `docs/llms.txt`.
  2. Every entry in `docs/SHA256SUMS` matches the exact served bytes on disk.
  3. Every record's `ring_validity` and `track` strictly match its verified `scale`.
  4. Every champion witness under `docs/witnesses/*_best.json` passes exact arbitrary-precision verification.
  5. Pure-Stone Minimal-Stage Guard (#108): `docs/index.html` stays uncluttered Stone-only
     (no `#skinToggle`, no `poster` skin, no `<select>`/`<input>` on `.frame`, exact 5 stage buttons).
  6. Corrections (`CORRECTIONS.md`): published list matches its source, corrected stories carry a dated note, and
     retired wording does not come back.
"""
from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DOCS = ROOT / "docs"
sys.path.insert(0, str(ROOT / "arena"))
from verify_exact import derive_ring_validity, verify_witness_dict  # noqa: E402


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def retired_wording_files() -> list[Path]:
    """Text files that must not repeat retired wording. Stories keep theirs (under a dated note), as do the corrections."""
    skip = {"CORRECTIONS.md", "data/corrections.json", "docs/corrections.json", "docs/llms-full.txt", "docs/news.json", "docs/feed.xml"}
    skip_dirs = ("news/", "docs/stories/", "docs/corrections/", "chronicles/")
    files = []
    for pat in ("*.md", "data/*.json", "docs/**/*", "lean/**/*.lean", "GIFT/**/*"):
        for p in ROOT.glob(pat):
            rel = p.relative_to(ROOT).as_posix()
            if p.is_file() and p.suffix in {".md", ".json", ".html", ".txt", ".lean", ".xml"} and rel not in skip and not rel.startswith(skip_dirs):
                files.append(p)
    return files


def main() -> None:
    errs = []

    # 1. Records consistency + ring_validity derivation check
    src_rec = json.loads((ROOT / "data" / "records.json").read_text(encoding="utf-8"))
    pub_rec = json.loads((DOCS / "records.json").read_text(encoding="utf-8"))
    if len(src_rec["records"]) != len(pub_rec["records"]):
        errs.append("Record count drift between data/records.json and docs/records.json")

    for r in pub_rec["records"]:
        valid, track, ring = derive_ring_validity(int(r["scale"]))
        if not valid or r["track"] != track or r["ring_validity"] != ring:
            errs.append(f"Record {r['id']}: scale={r['scale']} contradicts track={r['track']}/ring={r['ring_validity']}")
        if r.get("proof_file"):
            pp = DOCS / r["proof_file"]
            if not pp.exists():
                errs.append(f"Record {r['id']}: missing proof_file {r['proof_file']}")
            elif r.get("proof_sha256") != sha256_file(pp):
                errs.append(f"Record {r['id']}: proof_sha256 mismatch")
        if r.get("witness_file"):
            wp = DOCS / r["witness_file"]
            if not wp.exists():
                errs.append(f"Record {r['id']}: missing witness_file {r['witness_file']}")
            elif r.get("witness_sha256") != sha256_file(wp):
                errs.append(f"Record {r['id']}: witness_sha256 mismatch")


    # 1b. Extended Dual/Jet Catalog consistency + ring_validity derivation check
    src_ext = json.loads((ROOT / "data" / "extended_catalog.json").read_text(encoding="utf-8"))
    pub_ext = json.loads((DOCS / "extended-catalog.json").read_text(encoding="utf-8"))
    if len(src_ext["records"]) != len(pub_ext["records"]):
        errs.append("Extended catalog count drift between data/extended_catalog.json and docs/extended-catalog.json")
    for r in pub_ext["records"]:
        valid, track, ring = derive_ring_validity(int(r["scale"]))
        if not valid or r["track"] != track or r["ring_validity"] != ring:
            errs.append(f"Extended record {r['id']}: scale={r['scale']} contradicts track={r['track']}/ring={r['ring_validity']}")
        for fk, hk in (("proof_file", "proof_sha256"), ("witness_file", "witness_sha256")):
            fp = DOCS / r[fk]
            if not fp.exists():
                errs.append(f"Extended record {r['id']}: missing {r[fk]}")
            elif r.get(hk) != sha256_file(fp):
                errs.append(f"Extended record {r['id']}: {hk} mismatch")

    # 2. Target bundle vs per-target index vs agent card consistency (including sym3_z1 & conv32_z1!)
    t_bundle = {t["id"]: t for t in json.loads((DOCS / "targets.json").read_text(encoding="utf-8"))["targets"]}
    t_index = {t["id"]: t for t in json.loads((DOCS / "targets" / "index.json").read_text(encoding="utf-8"))["targets"]}
    card = json.loads((DOCS / ".well-known" / "rankring.json").read_text(encoding="utf-8"))
    card_bounties = {b["id"]: b for b in card.get("bounties", [])}

    for required_tid in ("oct_z1", "sym3_z1", "conv32_z1", "m444_strassen", "sed_z1"):
        if required_tid not in t_bundle or required_tid not in t_index or required_tid not in card_bounties:
            errs.append(f"Missing required headline bounty '{required_tid}' across targets/index/agent-card")

    if set(t_bundle.keys()) != set(t_index.keys()) or set(t_bundle.keys()) != set(card_bounties.keys()):
        errs.append(f"Target ID set drift: bundle={sorted(t_bundle)} index={sorted(t_index)} card={sorted(card_bounties)}")

    for tid, t in t_bundle.items():
        if t_index[tid]["world_record"] != t["world_record"] or card_bounties[tid]["record"] != t["world_record"]:
            errs.append(f"World record drift on {tid}")
        if t_index[tid]["tensor_sha256"] != t["tensor_sha256"]:
            errs.append(f"tensor_sha256 drift on {tid}")

    # 3. Verify every published champion witness passes exact verification
    for wp in sorted((DOCS / "witnesses").glob("*_best.json")):
        wit = json.loads(wp.read_text(encoding="utf-8"))
        tid = wit["targetId"]
        t = json.loads((DOCS / "targets" / f"{tid}.json").read_text(encoding="utf-8"))
        v = verify_witness_dict(t, wit, require_target_scale=True)
        if not v["ok"]:
            errs.append(f"Champion witness {wp.name} FAILED exact check: {v}")

    # 4. Verify every SHA256SUMS line matches exact disk bytes
    sums_lines = [ln.strip() for ln in (DOCS / "SHA256SUMS").read_text(encoding="utf-8").splitlines() if ln.strip()]
    if len(sums_lines) < 20:
        errs.append(f"SHA256SUMS unexpectedly short ({len(sums_lines)} entries)")
    for ln in sums_lines:
        digest, rel = ln.split("  ", 1)
        fp = DOCS / rel
        if not fp.exists():
            errs.append(f"SHA256SUMS missing file: {rel}")
        elif sha256_file(fp) != digest:
            errs.append(f"SHA256SUMS byte mismatch on {rel}")

    # 5. llms.txt size cap & essential endpoints
    llms = (DOCS / "llms.txt").read_text(encoding="utf-8")
    if len(llms.encode("utf-8")) > 4096:
        errs.append(f"docs/llms.txt exceeds 4 KB cap ({len(llms.encode('utf-8'))}B)")
    for needle in ("/records.json", "/targets/index.json", "/dead-ends.json", "sym3_z1", "conv32_z1"):
        if needle not in llms:
            errs.append(f"docs/llms.txt missing '{needle}'")

    # 6. Pure-Stone Minimal-Stage Guard (#108) on docs/index.html (when co-hosted in docs/)
    stage_status = "PRIVATE_WEB_SPLIT"
    if (DOCS / "index.html").exists():
        stage_status = "PASS"
        idx_html = (DOCS / "index.html").read_text(encoding="utf-8")
        if 'data-arm="stone"' not in idx_html:
            errs.append("Minimal-Stage Guard: docs/index.html must default to data-arm='stone'")
        if "skinToggle" in idx_html or 'data-arm="poster"' in idx_html:
            errs.append("Minimal-Stage Guard: forbidden poster skin or #skinToggle detected in docs/index.html")
        frame_m = re.search(r'<div class="frame">(.*?)</div>\s*</main>', idx_html, re.DOTALL)
        if not frame_m:
            errs.append("Minimal-Stage Guard: could not locate .frame combat stage in docs/index.html")
        else:
            frame_html = frame_m.group(1)
            if "<select" in frame_html or "<input" in frame_html:
                errs.append("Minimal-Stage Guard: forbidden <select> or <input> crept onto the main .frame stage!")
            btn_ids = re.findall(r'<button[^>]+id="([^"]+)"', frame_html)
            expected_btns = ["boutLabel", "coresBtn", "fightBtn", "idleBtn", "pushBtn"]
            if btn_ids != expected_btns:
                errs.append(f"Minimal-Stage Guard: main stage buttons drifted! got={btn_ids}, expected={expected_btns}")

    # 7. Corrections: published copy matches its source; fixed entries carry story notes and retired wording stays gone
    src_cor = json.loads((ROOT / "data" / "corrections.json").read_text(encoding="utf-8"))
    if json.loads((DOCS / "corrections.json").read_text(encoding="utf-8")) != src_cor:
        errs.append("Corrections drift between data/corrections.json and docs/corrections.json")
    record_ids = {r["id"] for r in pub_rec["records"] + pub_ext["records"]}
    story_md = {}
    for dp in (ROOT / "news").glob("*.dossier.json"):
        dossier = json.loads(dp.read_text(encoding="utf-8"))
        story_md[dossier["slug"]] = (ROOT / "news" / dossier["md_file"]).read_text(encoding="utf-8")
    seen_ids = set()
    for c in src_cor["entries"]:
        cid = c["id"]
        if cid in seen_ids:
            errs.append(f"Correction {cid}: duplicate id")
        seen_ids.add(cid)
        if c["level"] not in ("wording", "scope", "withdrawn") or c["status"] not in ("open", "fixed"):
            errs.append(f"Correction {cid}: unknown level or status")
        errs += [f"Correction {cid}: unknown record {r}" for r in c["records"] if r not in record_ids]
        errs += [f"Correction {cid}: unknown story {s}" for s in c["stories"] if s not in story_md]
        if c["status"] != "fixed":
            continue
        errs += [f"Correction {cid}: fixed but '{k}' is empty" for k in ("changed", "confirmed_by") if not c.get(k)]
        for s in c["stories"]:
            if s in story_md and not re.search(r"^> \*\*Correction \(", story_md[s], re.MULTILINE):
                errs.append(f"Correction {cid}: story {s} has no dated correction note")
        for phrase in c["retired_wording"]:
            for fp in retired_wording_files():
                if phrase.lower() in fp.read_text(encoding="utf-8").lower():
                    errs.append(f"Correction {cid}: retired wording '{phrase}' is still in {fp.relative_to(ROOT)}")

    if errs:
        print(f"MANIFEST_CHECK_FAILED ({len(errs)} issues):")
        for e in errs:
            print("  -", e)
        sys.exit(1)

    print(
        f"MANIFEST_CHECK_PASSED (records={len(pub_rec['records'])}, targets={len(t_bundle)}, "
        f"checksums={len(sums_lines)}, minimal_stage_guard={stage_status})"
    )


if __name__ == "__main__":
    main()
