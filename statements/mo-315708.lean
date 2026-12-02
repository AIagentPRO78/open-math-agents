import Mathlib

/-!
# Is the degree ratio of roots of `{-1,0,1}`-polynomials bounded below by a positive constant?

Source: https://mathoverflow.net/questions/315708
Listed on the desk as https://lefttosolve.com/p/mo-315708

Source sentence: "is `c(d)` actually bounded from below by an absolute positive constant, or goes
to `0` as `d` increases?", where `c(d)` is the minimum, over pairs of multiplicatively
independent `α, β ∈ 𝓡_d`, of `[ℚ(α,β):ℚ] / ([ℚ(α):ℚ] · [ℚ(β):ℚ])`, and `𝓡_d` is the set of roots
of degree `d` polynomials with coefficients in `{-1, 0, 1}`.

Which part is stated. The source asks a yes/no question. `main` states the positive answer
in its natural form: there is an absolute constant `c > 0` such that every pair of
multiplicatively independent roots `α, β ∈ 𝓡_d` (for every `d ≥ 1`) has degree ratio at least `c`.
This is exactly "`c(d) ≥ c` for all `d`", since `c(d)` is a minimum over a finite set.
The negation of `main` is the other alternative of the source's question, that the constants
`c(d)` have no uniform positive lower bound. Since `𝓡_d ⊆ 𝓡_{d+1}` (multiply a polynomial by `X`),
`c(d)` is non-increasing in `d`, so this is the same as `c(d) → 0`.

Conventions.
- Algebraic numbers are complex numbers; `𝓡_d` is the set of complex `α` that are roots of
  some `p ∈ ℤ[X]` with exact degree `p.natDegree = d`, `p ≠ 0`, and all coefficients in `{-1, 0, 1}`.
- Multiplicative independence is the standard notion in the multiplicative group of nonzero
  complex numbers: `α, β ≠ 0` and `α ^ k * β ^ l = 1` with `k, l ∈ ℤ` forces `k = l = 0`.
  (The source's shorthand `α^k ≠ β^l` is read as this relation.)
- Degrees are `Module.finrank ℚ` of the intermediate fields `ℚ(α, β)`, `ℚ(α)`, `ℚ(β)` inside `ℂ`;
  these are finite since the numbers are algebraic.
- The minimum `c(d)` is written as a universal bound over pairs, so no `sInf` of an empty set
  (junk value) appears. For each `d` the set of pairs is finite, so the two readings agree.
-/

namespace OMA.S_mo_315708

open Polynomial

/-- `p` has exact degree `d`, is nonzero, and all its coefficients lie in `{-1, 0, 1}`. -/
def IsZeroOnePlusMinusPoly (d : ℕ) (p : ℤ[X]) : Prop :=
  p.natDegree = d ∧ p ≠ 0 ∧ ∀ i : ℕ, p.coeff i = -1 ∨ p.coeff i = 0 ∨ p.coeff i = 1

/-- `𝓡_d`: the complex roots of degree `d` polynomials with coefficients in `{-1, 0, 1}`. -/
def RootSet (d : ℕ) : Set ℂ :=
  {α : ℂ | ∃ p : ℤ[X], IsZeroOnePlusMinusPoly d p ∧ aeval α p = 0}

/-- `α` and `β` are multiplicatively independent nonzero complex numbers. -/
def MultIndep (α β : ℂ) : Prop :=
  α ≠ 0 ∧ β ≠ 0 ∧ ∀ k l : ℤ, α ^ k * β ^ l = 1 → k = 0 ∧ l = 0

/-- The ratio `[ℚ(α, β) : ℚ] / ([ℚ(α) : ℚ] · [ℚ(β) : ℚ])`. -/
noncomputable def degRatio (α β : ℂ) : ℝ :=
  (Module.finrank ℚ (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) : ℝ) /
    ((Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) : ℝ) *
      (Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set ℂ)) : ℝ))

/-- There is an absolute constant `c > 0` such that for every `d ≥ 1` and every pair of
multiplicatively independent `α, β ∈ 𝓡_d`, the ratio `[ℚ(α, β) : ℚ] / ([ℚ(α) : ℚ] · [ℚ(β) : ℚ])`
is at least `c`; that is, `c(d) ≥ c` for all `d ≥ 1`. -/
theorem main :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 1 ≤ d →
      ∀ α ∈ RootSet d, ∀ β ∈ RootSet d, MultIndep α β → c ≤ degRatio α β := by
  sorry

end OMA.S_mo_315708
