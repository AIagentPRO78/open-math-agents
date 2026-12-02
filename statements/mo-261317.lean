import Mathlib

/-!
# Does the notion of a critical point extend from set theory to braid groups?

Source: https://mathoverflow.net/questions/261317
Listed on the desk as https://lefttosolve.com/p/mo-261317

Which part is stated. The source asks one yes/no question: does there exist a linear
ordering `L` and a map `Γ : B_∞ → L` with the two stated properties, where `*` is the
self-distributive operation `x * y = x · sh(y) · σ₁ · sh(x⁻¹)` and `sh` is the homomorphism
with `sh(σᵢ) = σᵢ₊₁` for `i ≥ 1`. `main` states exactly this existence question.

Conventions.
- `B_∞` is the infinite strand braid group, given by the presentation with generators
  `σ i` for `i : ℕ+` (that is, `i ≥ 1`) and the usual braid relations: `σᵢ σⱼ = σⱼ σᵢ` when
  `i + 2 ≤ j`, and `σᵢ σᵢ₊₁ σᵢ = σᵢ₊₁ σᵢ σᵢ₊₁`. This is the direct limit of the braid groups
  `B_n`, the strand braid group on infinitely many strands.
- `sh` is the endomorphism obtained from the universal property of the presentation, with
  `sh (σ i) = σ (i + 1)`; its well-definedness is proved in `sh_relation`, so it is not
  assumed.
- `op x y = x * sh y * σ 1 * sh x⁻¹` is the operation of the source.
- `L` is an arbitrary linear order in `Type`. Restricting `Γ` to its image gives a countable
  linear order, and every countable linear order embeds in `ℚ`, so `Type` loses no
  generality.
- Both properties are stated with `≤` and `<` in the order of `L`, exactly as in the source:
  `Γ (x * y) ≤ Γ y` whenever `Γ y < Γ x`, and `Γ y < Γ (x * y)` whenever `Γ x ≤ Γ y`.
-/

namespace OMA.S_mo_261317

open Subgroup

/-- The defining relations of the infinite strand braid group, with generators indexed by
`i : ℕ+`: commutation of `σ i` and `σ j` when `i + 2 ≤ j`, and the braid relation
`σ i σ (i+1) σ i = σ (i+1) σ i σ (i+1)`. -/
def braidRels : Set (FreeGroup ℕ+) :=
  {r | ∃ i j : ℕ+, (i : ℕ) + 2 ≤ (j : ℕ) ∧
      r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹} ∪
  {r | ∃ i : ℕ+, r = FreeGroup.of i * FreeGroup.of (i + 1) * FreeGroup.of i *
      (FreeGroup.of (i + 1) * FreeGroup.of i * FreeGroup.of (i + 1))⁻¹}

/-- The infinite strand braid group `B_∞`. -/
abbrev BInf : Type := PresentedGroup braidRels

/-- The generator `σ i` of `B_∞` for `i ≥ 1`. -/
def sig (i : ℕ+) : BInf := PresentedGroup.of i

/-- The shift map on generators, `σ i ↦ σ (i + 1)`, respects the braid relations. -/
def sh_relation : ∀ r ∈ braidRels, FreeGroup.lift (fun i : ℕ+ => sig (i + 1)) r = 1 := by
  rintro r (⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    have hmem : (FreeGroup.of (i + 1) * FreeGroup.of (j + 1) * (FreeGroup.of (i + 1))⁻¹ *
        (FreeGroup.of (j + 1))⁻¹ : FreeGroup ℕ+) ∈ braidRels :=
      Or.inl ⟨i + 1, j + 1, by simp only [PNat.add_coe, PNat.one_coe]; omega, rfl⟩
    have h1 := PresentedGroup.one_of_mem (rels := braidRels) hmem
    simpa [sig, PresentedGroup.of, map_mul, map_inv] using h1
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    have hmem : (FreeGroup.of (i + 1) * FreeGroup.of (i + 1 + 1) * FreeGroup.of (i + 1) *
        (FreeGroup.of (i + 1 + 1) * FreeGroup.of (i + 1) * FreeGroup.of (i + 1 + 1))⁻¹ :
          FreeGroup ℕ+) ∈ braidRels :=
      Or.inr ⟨i + 1, rfl⟩
    have h1 := PresentedGroup.one_of_mem (rels := braidRels) hmem
    simpa [sig, PresentedGroup.of, map_mul, map_inv] using h1

/-- The shift endomorphism `sh : B_∞ → B_∞` with `sh (σ i) = σ (i + 1)`. -/
def sh : BInf →* BInf :=
  PresentedGroup.toGroup (rels := braidRels) (f := fun i : ℕ+ => sig (i + 1)) sh_relation

/-- The self-distributive operation `x * y = x · sh(y) · σ₁ · sh(x⁻¹)` on `B_∞`. -/
def op (x y : BInf) : BInf := x * sh y * sig 1 * sh x⁻¹

/-- Does there exist a linear ordering `L` and a map `Γ : B_∞ → L` such that
`Γ (x * y) ≤ Γ y` whenever `Γ y < Γ x`, and `Γ (x * y) > Γ y` whenever `Γ y ≥ Γ x`? -/
theorem main :
    ∃ (L : Type) (_ : LinearOrder L) (Γ : BInf → L),
      (∀ x y : BInf, Γ y < Γ x → Γ (op x y) ≤ Γ y) ∧
      (∀ x y : BInf, Γ x ≤ Γ y → Γ y < Γ (op x y)) := by
  sorry

end OMA.S_mo_261317
