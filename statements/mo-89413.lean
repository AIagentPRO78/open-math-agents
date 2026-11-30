import Mathlib

/-!
# Convexity of Jacobi's theta function with zero argument

Source: https://mathoverflow.net/questions/89413 (question by Pascal Maillard, CC BY-SA).
Listed on the desk as https://lefttosolve.com/p/mo-89413

The source defines Jacobi's theta function with argument zero and nome `q` as

  θ(q) = 1 + 2 ∑_{n≥1} (-1)^n q^{n^2},

and asks for a simple proof of the fact that θ(q) is convex for q ∈ [0,1].

What is stated: the function `jacobiTheta0` (the series above, read as a real function of
the nome `q`) is convex on the interval `[0,1)`, i.e. `ConvexOn ℝ (Set.Ico 0 1) jacobiTheta0`.

Why this reading:
* For `0 ≤ q < 1` the series converges absolutely, so `jacobiTheta0 q` is its honest value.
* At `q = 1` the series does not converge (the terms are ±1), so the value there is
  not given by the series. The natural value is the limit `θ(1-) = 0` (continuous extension).
  Since a function on `[0,1]` that is continuous at 1 is convex there iff its restriction to
  `[0,1)` is convex, stating convexity on `[0,1)` is the same claim as the source's `[0,1]`
  under the continuous extension, and it avoids a junk value at `q = 1`.
  (A reviewer who prefers `Set.Icc 0 1` should note that Lean's `tsum` would give junk `θ(1) = 1`.)
* Convexity is the standard notion `ConvexOn` from Mathlib, on the real domain.

Conventions: the nome is a real number; the sum is over `n ≥ 1` (indexed by `n + 1` in Lean).
-/

namespace OMA.S_mo_89413

/-- Jacobi's theta function with argument zero, as a function of the nome `q`:
`θ(q) = 1 + 2 ∑_{n≥1} (-1)^n q^{n^2}`. The series is summed with `tsum`; it converges
absolutely for `|q| < 1`. -/
noncomputable def jacobiTheta0 (q : ℝ) : ℝ :=
  1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2)

/-- The source's claim: `θ` is convex on `[0,1)` (the endpoint `q = 1` is handled by continuity,
see the module docstring). -/
theorem main : ConvexOn ℝ (Set.Ico (0 : ℝ) 1) jacobiTheta0 := by
  sorry

end OMA.S_mo_89413
