#!/usr/bin/env node
// RANKRING — Node/Browser JS Conformance Corpus Runner exercising docs/verifier.js (Apache-2.0)
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { parseJsonBigIntSafe, verifyWitnessExact } from "../docs/verifier.js";

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const CORPUS_DIR = path.join(ROOT, "tests/conformance_corpus");
const asJson = process.argv.includes("--json");

const files = fs.readdirSync(CORPUS_DIR).filter((f) => f.endsWith(".json")).sort();
const results = [];
let failed = 0;

for (const fn of files) {
  const raw = fs.readFileSync(path.join(CORPUS_DIR, fn), "utf8");
  const fx = parseJsonBigIntSafe(raw);
  const verdict = verifyWitnessExact(fx.target, fx.witness);
  const exp = fx.expected;
  const match =
    verdict.ok === exp.ok &&
    verdict.exitCode === exp.exitCode &&
    (exp.errs === undefined || verdict.errs === exp.errs) &&
    (exp.ring_validity === undefined || verdict.ring_validity === exp.ring_validity);
  if (!match) failed++;
  results.push({ name: fx.name, match, ...verdict });
  if (!asJson) {
    console.log(`  [${match ? "PASS" : "FAIL"}] ${fx.name} -> ok=${verdict.ok} exit=${verdict.exitCode} errs=${verdict.errs ?? "-"} ring=${verdict.ring_validity ?? "-"}`);
  }
}

if (asJson) {
  console.log(JSON.stringify({ passed: files.length - failed, total: files.length, results }));
} else {
  console.log(`JS_CONFORMANCE: ${files.length - failed}/${files.length} passed`);
}
process.exit(failed === 0 ? 0 : 1);
