import Mathlib

/-!
# Error bounds for $\pi(x)-Li(x)$ and convergence of the associated Dirichlet integral

Source: https://mathoverflow.net/questions/341487 (question text by its author, CC BY-SA)
Listed on the desk as https://lefttosolve.com/p/mo-341487

Status. The question has no answers. Its comments do not settle it: they note that `I_Θ`
diverges if `Θ = 1/2` or if `ζ` has a zero on `Re s = Θ`, converges if `Θ = 1`, and that both
"yes" and "no" are consistent with current knowledge.

The source defines, for a real parameter `s`,
`I_s = ∫_1^∞ (π(x) - Li(x)) x^(-s-1) dx`, where `π` is the prime counting function and `Li` the
logarithmic integral, and asks whether `I_s` converges at `s = Θ`, where `Θ` is the minimal real
number such that `π(x) - Li(x) ≪ x^(Θ+ε)` for every `ε > 0`.

Which part is stated. The question is a yes/no question with no conjectured answer in the source.
`main` states its positive form: the improper integral `∫_1^T (π(x) - Li(x)) x^(-Θ-1) dx`
(as `T → ∞`) converges to a finite real limit. A proof answers the question yes; a refutation
(the limit does not exist) answers it no.

Conventions.
- `π(x)` is `Nat.primeCounting ⌊x⌋₊`, the number of primes `≤ x`, as a real number.
- `Li(x)` is the principal value `PV ∫_0^x dt / log t`, the standard logarithmic integral. For
  `x > 1` it is the symmetric limit as `δ → 0⁺` of `∫_0^{1-δ} + ∫_{1+δ}^x` of `1 / log t`.
  A different base point would shift `π(x) - Li(x)` by a constant `c`; this changes neither `Θ`
  nor the convergence question, because `Θ ≥ 1/2 > 0` (Littlewood), so `c ∫_1^T x^(-Θ-1) dx`
  converges as `T → ∞` anyway.
- `≪` is Landau's `O` as `x → ∞`: `Asymptotics.IsBigO atTop`.
- `Θ` is the infimum of the set of real `θ` with `∀ ε > 0, π(x) - Li(x) = O(x^(θ+ε))`. This set is
  nonempty (`θ = 1` works, by the known bound `π(x) - Li(x) ≪ x exp(-c√log x)`) and bounded below
  by `1/2` (Littlewood: `π(x) - Li(x)` is not `O(x^(1/2 - δ))`), so `sInf` is the honest minimum
  reading of "minimal real number".
- "Converges" is the improper Riemann integral over `[1, ∞)` (limit of `∫_1^T` as `T → ∞`), not
  absolute convergence.
-/

namespace OMA.S_mo_341487

open Filter Topology Asymptotics

/-- The logarithmic integral `Li(x)` for real `x > 1`, as the principal value
`PV ∫_0^x dt / log t`: the symmetric limit as `δ → 0⁺` of `∫_0^{1-δ} + ∫_{1+δ}^x` of `1 / log t`. -/
noncomputable def logIntegralPV (x : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ =>
    (∫ t in (0 : ℝ)..(1 - δ), (Real.log t)⁻¹) + ∫ t in (1 + δ)..x, (Real.log t)⁻¹

/-- The minimal real `Θ` such that `π(x) - Li(x) ≪ x^(Θ+ε)` for every `ε > 0`,
where `π(x) = Nat.primeCounting ⌊x⌋₊`. -/
noncomputable def theta : ℝ :=
  sInf {θ : ℝ | ∀ ε > 0,
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - logIntegralPV x) =O[atTop]
      (fun x : ℝ => x ^ (θ + ε))}

/-- The integral `∫_1^∞ (π(x) - Li(x)) x^(-Θ-1) dx` (as an improper integral) converges at
`s = Θ`: the truncations `∫_1^T` have a finite limit as `T → ∞`. -/
theorem main :
    ∃ L : ℝ, Tendsto
      (fun T : ℝ => ∫ x in (1 : ℝ)..T,
        ((Nat.primeCounting ⌊x⌋₊ : ℝ) - logIntegralPV x) * x ^ (-theta - 1))
      atTop (𝓝 L) := by
  sorry

end OMA.S_mo_341487
