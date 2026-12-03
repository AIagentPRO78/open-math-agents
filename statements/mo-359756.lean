import Mathlib

/-!
# The bidual of the space of divergence-free vector fields

Source: https://mathoverflow.net/questions/359756
Listed on the desk as https://lefttosolve.com/p/mo-359756

Quote (the question): "Is $N$ complemented in $N^{**}$?", where `N` is the subspace of
`L_1(ℝⁿ, ℝⁿ)` of vector fields whose distributional divergence is zero, for `n > 1`.

Which part is stated. The post asks two questions. The first ("Is there any workable
description of `N^{**}`?") is informal and is not stated. `main` states the second, yes/no
question in its natural universal reading: for every `n > 1`, the subspace `N` is complemented
in its bidual `N^{**}`, i.e. there is a bounded linear map `R : N^{**} → N` that is a left
inverse of the canonical embedding `N → N^{**}` (equivalently, a bounded projection of
`N^{**}` onto the image of `N`). A proof answers the question yes; a single `n > 1` for which
no such `R` exists refutes this reading.

Conventions.
- `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with Lebesgue measure `volume`, and vector values carry
  the Euclidean norm, so `L_1(ℝⁿ, ℝⁿ)` is `MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 1`.
  (Any other norm on `ℝⁿ` gives an isomorphic space, and being complemented in the bidual is
  invariant under isomorphism.)
- Test functions are `C^∞` (`ContDiff ℝ (⊤ : ℕ∞)`, i.e. smoothness `∞`, not analyticity `ω`)
  and compactly supported, real-valued.
- Distributional divergence zero: `div f = 0` in `𝒟'(ℝⁿ)` means
  `∫ ⟪f, ∇φ⟫ = 0` for every smooth compactly supported test function `φ`
  (since `⟨div f, φ⟩ = -∫ ⟪f, ∇φ⟫`). Here `∇φ = gradient φ` is the Mathlib gradient.
- `N^{**}` is `StrongDual ℝ (StrongDual ℝ N)` and the embedding is
  `NormedSpace.inclusionInDoubleDual ℝ N`.
-/

open MeasureTheory

namespace OMA.S_mo_359756

/-- The Banach space `L_1(ℝⁿ, ℝⁿ)` of integrable vector fields. -/
abbrev VectorFieldL1 (n : ℕ) : Type :=
  Lp (EuclideanSpace ℝ (Fin n)) 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-- `f` has distributional divergence zero: for every smooth compactly supported test function
`φ : ℝⁿ → ℝ` we have `∫ ⟪f(x), ∇φ(x)⟫ dx = 0`. -/
def IsDivergenceFree {n : ℕ} (f : VectorFieldL1 n) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∫ x, inner ℝ (f x) (gradient φ x) = 0

/-- The closed subspace `N` of divergence-free vector fields in `L_1(ℝⁿ, ℝⁿ)`. -/
def divergenceFreeSubspace (n : ℕ) : Submodule ℝ (VectorFieldL1 n) where
  carrier := {f | IsDivergenceFree f}
  zero_mem' := by
    intro φ _ _
    have h : (fun x => inner ℝ ((0 : VectorFieldL1 n) x) (gradient φ x))
        =ᵐ[volume] fun _ => (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 1 volume] with x hx
      rw [hx]
      simp
    rw [integral_congr_ae h]
    simp
  add_mem' := by
    intro f g hf hg φ hφ hc
    have integrable_pairing : ∀ (f : VectorFieldL1 n) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        Integrable (fun x => inner ℝ (f x) (gradient φ x)) volume := by
      intro f φ hφ hc
      have hcont : Continuous (gradient φ) := by
        unfold gradient
        exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
          (hφ.continuous_fderiv (by simp))
      have hcomp : HasCompactSupport (gradient φ) := by
        unfold gradient
        exact (HasCompactSupport.fderiv (𝕜 := ℝ) hc).comp_left
          (g := (InnerProductSpace.toDual ℝ _).symm) (by simp)
      obtain ⟨C, hC⟩ := hcont.norm.bounded_above_of_compact_support hcomp.norm
      refine Integrable.mono' (g := fun x => ‖f x‖ * C)
        ((L1.integrable_coeFn f).norm.mul_const C)
        (AEStronglyMeasurable.inner (Lp.aestronglyMeasurable f) hcont.aestronglyMeasurable) ?_
      refine Filter.Eventually.of_forall (fun x => ?_)
      have hx := hC x
      rw [norm_norm] at hx
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    have h : (fun x => inner ℝ ((f + g) x) (gradient φ x))
        =ᵐ[volume] fun x => inner ℝ (f x) (gradient φ x) + inner ℝ (g x) (gradient φ x) := by
      filter_upwards [Lp.coeFn_add f g] with x hx
      rw [hx, Pi.add_apply, inner_add_left]
    rw [integral_congr_ae h,
      integral_add (integrable_pairing f φ hφ hc) (integrable_pairing g φ hφ hc),
      hf φ hφ hc, hg φ hφ hc, add_zero]
  smul_mem' := by
    intro c f hf φ hφ hc
    have h : (fun x => inner ℝ ((c • f) x) (gradient φ x))
        =ᵐ[volume] fun x => c * inner ℝ (f x) (gradient φ x) := by
      filter_upwards [Lp.coeFn_smul c f] with x hx
      rw [hx, Pi.smul_apply, real_inner_smul_left]
    rw [integral_congr_ae h, integral_const_mul, hf φ hφ hc, mul_zero]

/-- The main open question: for every `n > 1`, `N` is complemented in `N^{**}`, i.e. there is a
bounded linear retraction `R : N^{**} → N` of the canonical embedding `N → N^{**}`. -/
theorem main :
    ∀ n : ℕ, 1 < n →
      ∃ R : StrongDual ℝ (StrongDual ℝ (divergenceFreeSubspace n)) →L[ℝ]
          (divergenceFreeSubspace n),
        ∀ x : divergenceFreeSubspace n,
          R (NormedSpace.inclusionInDoubleDual ℝ (divergenceFreeSubspace n) x) = x := by
  sorry

end OMA.S_mo_359756
