# Victor's Optional Gift Template (`GIFT/TEMPLATE_victor_gift/`)

Copy this folder to `GIFT/<NNN>_<your_slug>/` **only if you want to leave a voluntary gift** after winning a bout or breaking/tying an Alien Arena record.

1. Rename `gift.template.json` to `gift.json` and update `gift_id`, `title`, `offered_by`, `victor_bout`, and `dedication`.
2. Add your gifted files (for example: readable C99/Rust/Zig Fighter ABI v2 solver source, an algebraic contraction note, a drop-in multiplication function, or a tribute to a mechanism rescued from a rival's run).
3. Compute each file's byte size and SHA-256 (`shasum -a 256 <file>`), place them in `artifacts`, and verify everything locally:
   ```bash
   python3 GIFT/verify_gifts.py
   ```

> **Remember:** Leaving a gift is **never mandatory**. Submitting a verified witness JSON to `submissions/` is 100% sufficient to claim any record on the Proof Wall.
