import Mathlib

/-!
# Equidistribution of $\{\sqrt{p}: p \text{ primes }\}$ modulo 1

Source: https://mathoverflow.net/questions/366757 (question posed by Kyle Yip, 2020-07-28).
The question text reads: "I am trying to show $\{\sqrt{p}: p \text{ primes }\}$ is equidistributed
modulo 1."

What is stated: the sequence of square roots of the primes, listed in increasing order of the
primes, is equidistributed modulo 1. Concretely, the sequence is `n ↦ √(p_n)` where `p_n` is the
`n`-th prime (`Nat.nth Nat.Prime n`, indexed from `0`; the index shift does not affect any limit).
Equidistribution modulo 1 is the usual Weyl notion: for every closed interval `[c, d] ⊆ [0, 1]`,
the proportion of the first `n` terms whose fractional part lies in `[c, d]` tends to `d - c` as
`n → ∞`. The definition `IsEquidistributedModuloOne` below is the same notion as the one used in the
formal-conjectures project (`FormalConjecturesForMathlib/Analysis/Equidistribution/ModOne.lean`),
restated here so that this file is self-contained.

Conventions: `Int.fract` is the fractional part; the count is over indices `m < n` (the first `n`
terms, as in the Weyl criterion the question uses); the limit is along `n → ∞`, with the
proportion divided by `n`. No special case, range restriction or strengthening is added.
The question asks for a proof, so the conjectured truth of the statement is what is formalized.

Status note: the MathOverflow question has no answers. The question itself points to
Iwaniec–Kowalski, *Analytic Number Theory*, Chapter 13, Exercise 2 (p. 348), whose bound
`∑_{n ≤ x} e(α√n) Λ(n) ≪_α x^{5/6} (log x)^4` for real `α ≠ 0` would give the claim through
Weyl's criterion, as the question explains. The update to the question asking for the best known
upper bound for that sum is a separate question and is not stated here.
-/

namespace OMA.S_mo_366757

/-- A real sequence `s 0, s 1, s 2, ...` is equidistributed modulo 1 if for every closed
subinterval `[c, d]` of `[0, 1]`, the proportion of the first `n` terms whose fractional part lies in
`[c, d]` tends to `d - c` as `n → ∞`. -/
def IsEquidistributedModuloOne (s : ℕ → ℝ) : Prop :=
  ∀ c d : ℝ, c ≤ d → Set.Icc c d ⊆ Set.Icc 0 1 →
    Filter.Tendsto
      (fun n : ℕ =>
        (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c d).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds (d - c))

/-- The square roots of the primes, in increasing order of the primes:
the `n`-th term is `√p_n`, where `p_n = Nat.nth Nat.Prime n` is the `n`-th prime. -/
theorem main :
    IsEquidistributedModuloOne (fun n : ℕ => Real.sqrt ((Nat.nth Nat.Prime n : ℕ) : ℝ)) := by
  sorry

end OMA.S_mo_366757
