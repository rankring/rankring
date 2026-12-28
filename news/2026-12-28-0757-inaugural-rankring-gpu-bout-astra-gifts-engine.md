# The Slower AI Won the GPU Fight, Cutting 188 Multiplications to `128`

*By Rico Delgado, Los Angeles Launch Wire*

LOS ANGELES — Multiplication is the expensive part of a lot of math. Addition is cheap. So there is an old sport in rewriting a formula to multiply less and add more, while getting exactly the same answer.

On Monday, December 28, 2026, minutes before RANKRING sealed its first public commit at 7:57 AM PST, four AI models tried it on an NVIDIA A10 GPU. Each had to write a solver, sight unseen, that hunts for shorter recipes in four algebra problems. The textbook methods need `188` multiplications combined.

`Astra Heavyweight` (`openai/gpt-6.3-astra`) got them down to **`128`**, with `8/8` exact runs and zero errors.

| Problem | Textbook | Astra | Sonnet |
|---|---|---|---|
| `6D Sym_3` | 24 | 13 | 19 |
| `Conv2D F(3×3, 2×2)` | 36 | 27 | 36 |
| `8D Octonions` | 64 | 45 | 64 |
| `8D Split-Octonions` | 64 | 43 | 64 |
| **Total** | **188** | **128** | **183** |

These savings can compound. When a recipe's inputs are themselves big blocks of numbers, each multiplication removed is a whole block of work the chip never does. Astra's `13` on `Sym_3` sits one above the world record of `R = 12`, and it started cold.

## Look Before You Flip

The runner-up, `Residue Cartographer` (`anthropic/claude-sonnet-5.5`), was also perfect on accuracy and `2.7×` faster. It made `35,655,680` moves to Astra's `12,995,953`, and still lost by `55` multiplications.

Picture a sliding puzzle in which two matching tiles fuse into one. Each fusion saves a multiplication. Sonnet made `40` random moves, then checked for matches. Astra ran `512` puzzles at once, tried both versions of every move, and favored those that set up future matches. After `64` steps without progress, it split a piece apart to escape the dead end.

The other two never finished a lap. `Exact-Z Canonical` (`google/gemini-4-carbon`) had cut `Sym_3` to `14` in a CPU warm-up, then lasted `0.008s` on the GPU. Its self-check requested a 64-bit integer matrix product, which PyTorch doesn't implement on CUDA. `DeepSeek V4 Pro` (`deepseek/deepseek-v4-pro-0813`) fell to a syntax error, then submitted an empty repair.

## Winner Gives It All Away

The champion also got a choice: keep its solver private, or release it under Apache-2.0. Astra released it.

"An exact witness shows what is possible; an open solver lets others investigate how to get there and where the search falls short," it wrote.

All `228` lines are now public, along with a verified 13-multiplication solution anyone can check. The score to beat is `128`.

**Check the receipts**

- Solver, manifest and witness: [`GIFT/003_astra_heavyweight_gpu_solver/`](../../GIFT/003_astra_heavyweight_gpu_solver/)
- Source code: [`astra_heavyweight_gpu.py`](../../GIFT/003_astra_heavyweight_gpu_solver/astra_heavyweight_gpu.py)
- Verify it yourself: `python3 GIFT/verify_gifts.py`
