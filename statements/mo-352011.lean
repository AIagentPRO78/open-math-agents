import Mathlib

/-!
# Non-separable non-postliminal C*-algebra with injective `π ↦ ker π`

Source: https://mathoverflow.net/questions/352011
Listed on the desk as https://lefttosolve.com/p/mo-352011

Source sentence (Question 1): "Does there exist a non-separable non-postliminal C*-algebra with
injective π↦ker π?"

Which part is stated. Only Question 1. Question 2 (whether such an algebra can be simple) is a
separate question and is not stated here. The source says the answer to Question 1 is unknown;
the second edition of Pedersen's book calls it "mysterious". One comment mentions that Akemann and
Weaver obtained such an algebra under additional set-theoretic assumptions. That is not a ZFC
answer, so the statement is left open and `main` is an existence claim.

Conventions.
- C*-algebras are not assumed unital: `NonUnitalCStarAlgebra`, representations are non-unital
  `*`-homomorphisms `A →⋆ₙₐ[ℂ] (H →L[ℂ] H)` into the bounded operators on a complex Hilbert space.
- Irreducible: the representation is nonzero and the only closed subspaces of `H` invariant under
  all `π a` are `⊥` and `⊤`.
- Hilbert spaces are taken in the same universe as `A`. An irreducible representation of `A` acts on
  a space of density at most that of `A`, so this loses no generality.
- Equivalence of representations is unitary equivalence: a linear isometry equivalence `U` with
  `U (π₁ a x) = π₂ a (U x)`. So `π ↦ ker π` is injective on equivalence classes exactly when
  irreducible representations with equal kernels are unitarily equivalent.
- Postliminal is equivalent to GCR for C*-algebras. `IsGCR A` says that for every irreducible
  representation `π` on `H`, the image `π(A)` contains every compact operator on `H`.
- Separable: `TopologicalSpace.SeparableSpace`.
-/

namespace OMA.S_mo_352011

universe u

/-- `π` is an irreducible representation of `A` on the complex Hilbert space `H`: `π` is a nonzero
non-unital `*`-homomorphism into the bounded operators on `H`, and the only closed subspaces of `H`
invariant under every `π a` are `⊥` and `⊤`. -/
def IsIrreducibleRep (A : Type u) [NonUnitalCStarAlgebra A] (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  (∃ a : A, π a ≠ 0) ∧
    ∀ K : Submodule ℂ H, IsClosed (K : Set H) →
      (∀ a : A, ∀ x ∈ K, π a x ∈ K) → K = ⊥ ∨ K = ⊤

/-- Two representations `π₁`, `π₂` on Hilbert spaces `H₁`, `H₂` are unitarily equivalent when there
is a unitary `U : H₁ → H₂` intertwining them: `U (π₁ a x) = π₂ a (U x)` for all `a`, `x`. -/
def UnitarilyEquivalent {A : Type u} [NonUnitalCStarAlgebra A]
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (a : A) (x : H₁), U (π₁ a x) = π₂ a (U x)

/-- `A` is GCR, equivalently postliminal: for every irreducible representation `π` of `A` on a
Hilbert space `H`, the image `π(A)` contains every compact operator on `H`. -/
def IsGCR (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), IsIrreducibleRep A H π →
    ∀ K : H →L[ℂ] H, IsCompactOperator (⇑K) → ∃ a : A, π a = K

/-- The map `π ↦ ker π` from (equivalence classes of) irreducible representations is injective:
irreducible representations with equal kernels are unitarily equivalent. -/
def KernelMapInjective (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ (H₁ : Type u) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (H₂ : Type u) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)),
    IsIrreducibleRep A H₁ π₁ → IsIrreducibleRep A H₂ π₂ →
    {a : A | π₁ a = 0} = {a : A | π₂ a = 0} → UnitarilyEquivalent π₁ π₂

/-- Question 1: there exists a non-separable, non-postliminal (non-GCR) C*-algebra `A` for which
the map `π ↦ ker π` on irreducible representations is injective. -/
theorem main :
    ∃ (A : Type u) (_ : NonUnitalCStarAlgebra A),
      ¬ TopologicalSpace.SeparableSpace A ∧ ¬ IsGCR A ∧ KernelMapInjective A := by
  sorry

end OMA.S_mo_352011
