# A Chrome Bot Broke a Math Record. Its Creator Forgot to Hit Download.

*By Milo Vance · Los Angeles Press Corps*

The border on the button was wrong.

That was the problem on the table at 10:23 PM in Los Angeles on Sunday, December 27, 2026. RANKRING's creator had Chrome open and was chasing a CSS glitch. To test the button, they did what you do with buttons. They clicked it.

The button said FIGHT. The opponent happened to be the octonions, an exotic number system in which every number has eight parts. Multiply two of them the schoolbook way and you need 64 separate multiplications. Clever regrouping gets you much lower, and the published record for doing it without any division stood at 29.

The bot in the browser tab, a 147 KB WebAssembly file, came back with 27.

A results window popped up, offering a Download button. But its Enter key hadn't been wired up yet, and the creator was still thinking about borders. Download never got clicked. The record had existed only in the browser's memory, and then it didn't exist at all.

Fishermen have a story like this. Theirs usually ends here.

This one had a rematch. Moments later, the creator loaded fresh random seeds and sent the bot back in. It took 0.959 seconds to reach 27 again. The recipe it found is startlingly plain: every weight in it is -1, 0, or +1. You add things, subtract things, or leave them out, and you never divide.

This time, somebody kept the receipt. The recipe was checked against all 512 entries in the table that defines octonion multiplication, and every one matched exactly. Then it went to Lean 4, a proof checker that accepts no hand-waving and has no interest in how good your anecdote is. Lean confirmed the result in 4.6 seconds.

The next record fell almost for free. Octonions have a bigger sibling, the 16-part sedenions, and a doubling trick builds the larger recipe from four copies of the smaller one. Four times 27 is 108. The previous best was 115. Two multiplications saved downstairs had become seven saved upstairs.

The lost record left a mark on the software, too. RANKRING promptly gained an auto-save vault, so a winning result no longer depends on a distracted human remembering to press a button.

It's a sensible fix, and a slightly humbling one. The search needed less than a second. The arithmetic was flawless. The weakest component in the whole system was the person at the keyboard, who was, in fairness, trying to fix a border.

## Verified Receipts

- **Formal Lean 4 Proof (`[propext]`, 4.625s):** [oct_z1_r27_ternary.lean](../lean/sample_proofs/oct_z1_r27_ternary.lean)
- **16D Sedenions `R = 108` Domino Witness:** [sed_z1_r108_ternary_witness.json](../lean/sample_proofs/sed_z1_r108_ternary_witness.json)
- **Try It Yourself:** Open [rankring.fun/?p=oct_z1](https://rankring.fun/?p=oct_z1) and press **FIGHT**.
