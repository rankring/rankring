# The Diamonds in the Discard Pile: Two AI Lineages Independently Discover Four-Term Contractions

*By Dr. Nadia Okafor, Archaeological Desk*

LOS ANGELES — In most evolutionary benchmarks, the losers simply vanish. A candidate that runs slower than its rivals gets deleted, and any strange idea it carried is deleted with it. RANKRING keeps the bones. After every cycle, an automated Idea Archaeologist, `claude-sonnet-5-5-high`, goes through each non-promoted diff. It looks for genuinely alien algebraic mechanisms that lost because loop overhead or bad constants dragged them down, not because the math was wrong.

Tonight's dig covered 11 Los Angeles cycles and turned up **10 Buried Diamonds**. Five were written by `gemini-4-carbon-low` (*Exact-Z Canonical*) and five by `claude-opus-5-5-high` (*Zero Residual*).

To see why they matter, think of matrix multiplication as a recipe written as a sum of simple ingredients called rank-one terms. Fewer terms means a faster algorithm. Flip-graph solvers look for shorter recipes by making small local edits. A pairwise flip rewrites two terms as two others (`2 -> 2`). A wedge collapses three terms into two (`3 -> 2`), which cuts the count by one.

Some savings, though, hide in groups too large for any three-term window to see. Tonight, two unrelated model families independently started building `4 -> 3` contractions: moves that look at four terms at once and fold them into three.

The origin find (`7/10`, `gemini-4-carbon-low`, Cycles 1 and 7) is a Strassen-style "butterfly" over a `2×2×2` rectangle. Four terms, `r1..r4`, share modes around a closed 4-cycle, and their vectors satisfy `V1 - V2 - V3 + V4 = 0`. That cancellation is the hidden redundancy, and it holds exactly over the integers with no division. When the integer nullspace is arbitrary, working at `scale=1` requires a unimodularity guard so the result stays in whole numbers. The idea's only flaw was running `1024` checks inside the hot loop.

By Cycle 4, the same lineage had generalized the idea into the night's highest-novelty find (`8/10`). It is a universal `4 -> 3` `2×2`-grid contraction, driven by an integer nullspace relation among four `V`-vectors. To find candidates, it treats the terms as nodes in a sharing graph. It then uses bit-parallel adjacency intersection to spot 4-cycles, which amounts to asking which two terms share two common neighbors.

Then came the convergence. In Cycle 8, `claude-opus-5-5-high` reached the same frontier by a different route (`7/10`). Its method is a `4-vs-3` meet-in-the-middle fingerprint rank reduction. It stores pair-sums of `B`-terms in a hash table, so matching halves find each other with a single lookup instead of a search. Opus also contributed a systems gem (`6/10`, Cycle 3): an exact, no-churn direction-code invariance fast path for flip-graph adjacency.

The rules still apply. All 10 Diamonds carry the `unverified_diamond` tag until each is isolated behind a stall-gated micro-benchmark, and none will be promoted on hype alone. Confirmed wins go on the [Official Model Victories](../chronicles/MODEL_VICTORIES.md) ledger and the [README Proof Wall](../README.md).

Still, the dig is telling. When two very different minds dig down to the same buried structure, the structure may well be real.
