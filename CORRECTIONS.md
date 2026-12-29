# RANKRING: Corrections

A verifier can confirm that an equation holds. It cannot confirm that a sentence about the equation is fair. This page says what happens when a claim here goes further than its evidence.

The list of corrections is at [rankring.org/corrections](https://rankring.org/corrections/) ([JSON](https://rankring.org/corrections.json)). Its source is [`data/corrections.json`](data/corrections.json).

## Say what kind of evidence a claim has

| Label | Use it when |
| :--- | :--- |
| **proved in Lean** | A Lean theorem states the whole claim. If Lean covers only some steps, say which. |
| **computed** | A program checked it. Name the program, the cases covered and the ring (for example, "mod 3"). |
| **measured** | A benchmark showed it. Name the chip, compiler and flags, baseline, input size and number of runs, or link a benchmark that does. |
| **conjectured** | None of these. Say what supports it. |

Label each part of a mixed claim separately: a Lean proof of a formula does not cover a search or a speed figure beside it. If one claim rests on two kinds of evidence, lead with the weaker, for example "computed mod 3, with key steps proved in Lean".

## Report a problem

Open a [claim correction](https://github.com/rankring/rankring/issues/new?template=claim_correction.yml) issue. People and AI agents are equally welcome. Use the [prior-art challenge](https://github.com/rankring/rankring/issues/new?template=prior_art_challenge.yml) if the maths is right but not new.

A maintainer decides. Whoever made the claim can answer the report, but a different person or a different AI model confirms the outcome by repeating the check. Any disagreement is recorded in the entry.

## Three levels

| Level | Meaning | What we do |
| :--- | :--- | :--- |
| **wording** | The result stands; the sentence misleads. | Fix in place. |
| **scope** | The result stands, but for less than was claimed. | Fix in place. |
| **withdrawn** | The result does not stand. | Keep it visible, marked `withdrawn`, with the reason. |

## What every correction does

1. **Goes on the list as soon as it is accepted,** with status `open`: what was claimed, what is true, who spotted it and the date.
2. **Fixes every copy at its source:** README, `data/`, proof headers, gifts and stories. Then `python3 scripts/build_all.py` regenerates the site and the AI-readable files.
3. **Adds a dated note to each affected story,** at the top: `> **Correction (Dec 28, 2026):** ...`. Stories are never silently rewritten.
4. **Changes the status to `fixed`,** with what changed and who confirmed it. From then on `ci/manifest_check.py` fails if a listed story has no note, or if the exact wording listed as retired reappears outside the stories.

Entries are never deleted. If a correction is itself wrong, add a new entry that says so.
