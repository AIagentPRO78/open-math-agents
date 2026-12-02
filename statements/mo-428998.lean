import Mathlib

/-!
# Subsets of `S²` fixed by an orientation-reversing self-homeomorphism (Question 2)

Source: https://mathoverflow.net/questions/428998
Listed on the desk as https://lefttosolve.com/p/mo-428998

Quote: "Let $Z \subset \mathbb{S}^2$ be closed. Is it true that $Z$ is ambiently-reversible iff
it is homeomorphic with a subspace of $\mathbb{S}^1$?"

Which part is stated. Question 2 of the source, for `n = 2` and closed `Z`. Question 1 (which
subsets of `Sⁿ` are ambiently-reversible) is open-ended and is not stated. `main` says: for every
closed `Z ⊆ S²`, `Z` is ambiently-reversible if and only if some subset `T` of the circle `S¹` is
homeomorphic to `Z` (with the subspace topology).

Conventions.
- `Z` is ambiently-reversible: there is a homeomorphism `h : S² → S²` fixing every point of `Z`
  and orientation-reversing.
- Orientation-reversing: the induced map `H₂(h; ℤ)` on the second singular homology of `S²`
  is multiplication by `-1`. Since `H₂(S²; ℤ) ≅ ℤ`, this is the usual notion (degree `-1`).
- `S² = {x ∈ ℝ³ : ‖x‖ = 1}` and `S¹ = Circle ⊆ ℂ`, both with the subspace topology.
- The statement is for closed `Z` only, as in the source (the source notes the question fails
  without closedness).
-/

open AlgebraicTopology CategoryTheory

namespace OMA.S_mo_428998

/-- The unit 2-sphere `S² ⊂ ℝ³` as a type, with the subspace topology. -/
abbrev Sph : Type := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The 2-sphere as an object of `TopCat`. -/
abbrev S2 : TopCat.{0} := TopCat.of Sph

/-- The second singular homology `H₂(X; ℤ)` of a topological space `X`, an abelian group. -/
noncomputable abbrev H2 (X : TopCat.{0}): ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj X

/-- The map `H₂(f; ℤ)` induced by a continuous map `f`. -/
noncomputable abbrev H2map {X Y : TopCat.{0}} (f : X ⟶ Y) : H2 X ⟶ H2 Y :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map f

/-- A self-homeomorphism `h` of `S²` is orientation-reversing: `H₂(h; ℤ)` is multiplication
by `-1` on `H₂(S²; ℤ)`. -/
def IsOrientationReversing (h : Sph ≃ₜ Sph) : Prop :=
  ∀ x : H2 S2, (H2map (TopCat.ofHom ⟨h, h.continuous⟩ : S2 ⟶ S2)).hom x = -x

/-- A set `Z ⊆ S²` is ambiently-reversible if some orientation-reversing self-homeomorphism
of `S²` fixes `Z` pointwise. -/
def IsAmbientReversible (Z : Set Sph) : Prop :=
  ∃ h : Sph ≃ₜ Sph, (∀ z ∈ Z, h z = z) ∧ IsOrientationReversing h

/-- For every closed `Z ⊆ S²`: `Z` is ambiently-reversible if and only if `Z` is homeomorphic
to a subspace of the circle `S¹`. -/
theorem main :
    ∀ Z : Set Sph, IsClosed Z →
      (IsAmbientReversible Z ↔ ∃ T : Set Circle, Nonempty (↥Z ≃ₜ ↥T)) := by
  sorry

end OMA.S_mo_428998
