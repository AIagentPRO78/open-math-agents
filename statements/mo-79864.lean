import Mathlib

/-!
# Is the class `𝒞^?` of compactly supported homeomorphisms of `ℝ` contained in `𝒞^1`?

Source: https://mathoverflow.net/questions/79864
Listed on the desk as https://lefttosolve.com/p/mo-79864

The source defines, for compactly supported homeomorphisms `φ : ℝ → ℝ`, the class `𝒞^?` by two
conditions: (1) `λ` and `φ^*λ` are absolutely continuous with respect to each other, and (2) the
kernel `1/(x-y) - sqrt(φ'(x) φ'(y)) / (φ x - φ y)` lies in `L²(ℝ²)`. The source's one concrete
question is: "Is it the case that `𝒞^? ⊂ 𝒞^1`?" (it notes that a `𝒞^1` homeomorphism outside
`𝒞^?` is known, which does not decide this inclusion).

What is stated. `main` states exactly this inclusion: every compactly supported homeomorphism
of `ℝ` satisfying conditions (1) and (2) is continuously differentiable (`ContDiff ℝ 1`). The
source's other wish, a more concrete description of `𝒞^?`, is not a yes/no question and is not
stated.

Conventions.
- `φ'` is the Radon–Nikodym derivative of the pullback measure `φ^*λ`, which is the measure
  `A ↦ λ(φ(A))` (Mathlib: `Measure.map φ.symm volume`). With this convention `φ'` agrees with
  the ordinary derivative of a smooth `φ` (since `λ(φ(A)) = ∫_A φ'`), as the source says. The
  density is taken as a real number via `ENNReal.toReal`; it is finite almost everywhere.
- `1/(x-y)` and the quotient at `x = y` use Lean's convention `a / 0 = 0`. The diagonal of `ℝ²`
  is Lebesgue-null, and `φ x ≠ φ y` for `x ≠ y` because `φ` is injective, so the kernel is
  determined almost everywhere and `L²` membership is unaffected.
- `L²(ℝ²)` is `MemLp _ 2` for the product Lebesgue measure `volume` on `ℝ × ℝ`.
- Compact support: `∃ N > 0, ∀ x, N < |x| → φ x = x`, as in the source.
-/

namespace OMA.S_mo_79864

open MeasureTheory

/-- A homeomorphism `φ` of `ℝ` is compactly supported if there is `N > 0` with `φ x = x`
whenever `|x| > N`. -/
def IsCompactlySupportedHomeo (φ : ℝ ≃ₜ ℝ) : Prop :=
  ∃ N : ℝ, 0 < N ∧ ∀ x : ℝ, N < |x| → φ x = x

/-- The derivative `φ'` in the source: the Radon–Nikodym derivative with respect to Lebesgue
measure of the pullback measure `φ^*λ`, which is the measure `A ↦ λ(φ(A))`, as a real number. -/
noncomputable def pullDeriv (φ : ℝ ≃ₜ ℝ) (x : ℝ) : ℝ :=
  ((Measure.map (⇑φ.symm) (volume : Measure ℝ)).rnDeriv (volume : Measure ℝ) x).toReal

/-- The kernel `1/(x-y) - sqrt(φ'(x) φ'(y)) / (φ x - φ y)` on `ℝ × ℝ`. -/
noncomputable def kernel (φ : ℝ ≃ₜ ℝ) (p : ℝ × ℝ) : ℝ :=
  1 / (p.1 - p.2) - Real.sqrt (pullDeriv φ p.1 * pullDeriv φ p.2) / (φ p.1 - φ p.2)

/-- The class `𝒞^?`: a compactly supported homeomorphism `φ` such that `λ` and `φ^*λ` are
absolutely continuous with respect to each other, and the kernel lies in `L²(ℝ²)`. -/
def InCQ (φ : ℝ ≃ₜ ℝ) : Prop :=
  IsCompactlySupportedHomeo φ ∧
    (volume : Measure ℝ) ≪ Measure.map (⇑φ.symm) (volume : Measure ℝ) ∧
    Measure.map (⇑φ.symm) (volume : Measure ℝ) ≪ (volume : Measure ℝ) ∧
    MemLp (kernel φ) 2 (volume : Measure (ℝ × ℝ))

/-- Is every compactly supported homeomorphism of `ℝ` in the class `𝒞^?` continuously
differentiable (`𝒞^1`)? -/
theorem main : ∀ φ : ℝ ≃ₜ ℝ, InCQ φ → ContDiff ℝ 1 (⇑φ) := by
  sorry

end OMA.S_mo_79864
