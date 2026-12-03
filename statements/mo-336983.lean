import Mathlib

/-!
# Shannon–McMillan–Breiman for random walks on expanders: uniformity in the group

Source: https://mathoverflow.net/questions/336983
Listed on the desk as https://lefttosolve.com/p/mo-336983

The source (a MathOverflow question, 2019) asks whether the following uniform SMB
statement is true. Let `G = ⟨S⟩` be a finite group, `μ` the uniform probability measure on a
symmetric generating set `S` with `|S| = d`, and spectral gap at least `c > 0`. Quoting the
statement: "For any `δ > 0`, there is `N` such that `n ≥ N` implies
`μ^{*n}({x ∈ G : -log μ^{*n}(x) ∈ [(1-δ)H(n), (1+δ)H(n)]}) > 1 - δ`, where
`H(n) = ∫ -log μ^{*n}(x) dμ^{*n}(x)`." The author wants `N` independent of `|G|` (it may depend
on `d` and `c`), and is interested in `n = Ω(log |G|)`.

Which part is stated. `main` states the uniform reading of the source's statement: for every
`d > 0`, `c ∈ (0, 1]` and `δ > 0` there is one `N` such that, for EVERY finite group `G` and
EVERY symmetric generating `S ⊆ G` with `|S| = d` and spectral gap at least `c`, and every
`n ≥ N`, the `μ^{*n}`-mass of the entropy window exceeds `1 - δ`. The source's question
"is this true?" is answered by proving `main` (yes) or its negation (no). The source gives no
other claim, and no answer or comment settles it on the page.

Conventions.
- Finite groups are `G : Type` with `[Group G] [Fintype G] [DecidableEq G]`; quantifying over
  `Type` covers all finite groups up to isomorphism.
- Densities are functions `G → ℝ`. `uniformOn S x = 1/|S|` on `S` and `0` off `S`, the uniform
  probability measure on `S`. The hypothesis `0 < d` is needed: a probability measure on an
  empty set does not exist, and the all-zero density would make the statement false for the
  trivial group with `S = ∅`.
- `convPow μ n` is `μ^{*n}`, with `μ^{*0} = δ_1` and `μ^{*(n+1)} (x) = ∑ y, μ^{*n} (y) μ (y⁻¹ x)`.
- `entropy p = ∑ x, p x * (-log (p x))`. This is the integral `∫ -log p dp` of the source. Terms
  with `p x = 0` are zero in both readings (`Real.log 0 = 0` in Lean is multiplied by `0`).
  The window set in `main` is handled the same way, since its complement carries mass `0`.
- Spectral gap is the absolute gap of the random walk `x ↦ x s` (`s` uniform in `S`): the
  averaging operator `P f (x) = (1/|S|) ∑ s ∈ S, f (x s)` is self-adjoint because `S` is
  symmetric, and `HasSpectralGap S c` says `‖P f‖₂ ≤ (1 - c) ‖f‖₂` for all mean-zero `f`.
  This is equivalent to `1 - max |λ| ≥ c` over the eigenvalues on `1^⊥`. For `c > 1` no
  nontrivial group satisfies the gap condition, so the restriction `c ≤ 1` (the gap is always
  at most `1`) does not change the question.
-/

namespace OMA.S_mo_336983

/-- The uniform probability measure on a finite set `S ⊆ G`, as a density:
`uniformOn S x = 1/|S|` if `x ∈ S`, and `0` otherwise. -/
noncomputable def uniformOn {G : Type} [Group G] [DecidableEq G] (S : Finset G) : G → ℝ :=
  fun x => if x ∈ S then 1 / (S.card : ℝ) else 0

/-- The `n`-fold convolution power `μ^{*n}` of a density `μ` on the finite group `G`:
`μ^{*0} = δ_1` and `μ^{*(n+1)} (x) = ∑ y, μ^{*n} (y) * μ (y⁻¹ * x)`. -/
noncomputable def convPow {G : Type} [Group G] [Fintype G] [DecidableEq G] (μ : G → ℝ) :
    ℕ → G → ℝ
  | 0 => fun x => if x = 1 then 1 else 0
  | n + 1 => fun x => ∑ y, convPow μ n y * μ (y⁻¹ * x)

/-- The Shannon entropy `H = ∫ -log p dp = ∑ x, p x * (-log (p x))` of a density `p` on `G`. -/
noncomputable def entropy {G : Type} [Fintype G] (p : G → ℝ) : ℝ :=
  ∑ x, p x * (-Real.log (p x))

/-- The symmetric set `S` has spectral gap at least `c` for the random walk `x ↦ x * s`
(`s` uniform in `S`): the averaging operator `P f (x) = (1/|S|) ∑ s ∈ S, f (x * s)` satisfies
`‖P f‖₂ ≤ (1 - c) ‖f‖₂` for every mean-zero `f : G → ℝ`. -/
def HasSpectralGap {G : Type} [Group G] [Fintype G] [DecidableEq G] (S : Finset G) (c : ℝ) :
    Prop :=
  ∀ f : G → ℝ, ∑ x, f x = 0 →
    ∑ x, ((1 / (S.card : ℝ)) * ∑ s ∈ S, f (x * s)) ^ 2 ≤ (1 - c) ^ 2 * ∑ x, (f x) ^ 2

/-- Uniform Shannon–McMillan–Breiman with the rate `N` independent of the group: for every
`d > 0`, `c ∈ (0, 1]` and `δ > 0` there is `N` such that for every finite group `G` and every
symmetric generating set `S ⊆ G` with `|S| = d` and spectral gap at least `c`, and every
`n ≥ N`, the `μ^{*n}`-mass of `{x : -log μ^{*n} (x) ∈ [(1-δ) H(n), (1+δ) H(n)]}` is greater
than `1 - δ`, where `μ` is uniform on `S` and `H(n)` is the entropy of `μ^{*n}`. -/
theorem main :
    ∀ d : ℕ, 0 < d → ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ δ : ℝ, 0 < δ →
      ∃ N : ℕ, ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (S : Finset G),
        S.card = d → (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
        HasSpectralGap S c →
        ∀ n : ℕ, N ≤ n →
          1 - δ < ∑ x, (if (1 - δ) * entropy (convPow (uniformOn S) n) ≤
                -Real.log (convPow (uniformOn S) n x) ∧
              -Real.log (convPow (uniformOn S) n x) ≤ (1 + δ) * entropy (convPow (uniformOn S) n)
            then convPow (uniformOn S) n x else 0) := by
  sorry

end OMA.S_mo_336983
