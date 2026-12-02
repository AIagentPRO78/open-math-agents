import Mathlib

/-!
# Cartan determinant of stable categories: Question 1

Source: https://mathoverflow.net/questions/334752
Listed on the desk as https://lefttosolve.com/p/mo-334752

Quote (Question 1): "Is the determinant of $M_A$ always greather than or equal to zero?"

Which part is stated. The source asks two questions. This statement is Question 1 only:
for every finite dimensional algebra `A` with finitely many indecomposable non-projective
modules `M_1, …, M_n`, the determinant of the stable Cartan matrix
`a_{i,j} = dim_k (stable Hom_A(M_j, M_i))` is `≥ 0`. Question 2 (finite global dimension of the
stable Auslander algebra versus determinant `= 1`) is not stated.

Conventions.
- `k` is a field and `A` is a ring with `Algebra k A` and `FiniteDimensional k A`. The algebra is
  a finite dimensional algebra over `k`.
- A module `M` over `A` carries its `k`-structure through `IsScalarTower k A M`, which determines
  it uniquely from the `A`-structure. Modules are finitely generated over `A`
  (`Module.Finite A M`). Over a finite dimensional algebra this is the same as finite dimensional
  over `k`, so each `Hom` space is finite dimensional over `k`.
- `IsIndecomposable A M` means `M` is nonzero and has no decomposition `M = N₁ ⊕ N₂` into two
  nonzero submodules (`IsCompl N₁ N₂` for submodules, i.e. internal direct sum).
- A map `f : M → N` is stable-zero when it factors through a projective module. The projective
  `Q` in the factorization ranges over `Type v`, the universe of `A`. For a finite dimensional
  algebra every projective is a direct sum of finitely generated projectives, so this is the usual
  notion.
- The stable Hom space is `Hom_A(M, N)` modulo the `k`-span of the stable-zero maps. Its
  dimension over `k` is `stableHomDim k M N`, computed with `Module.finrank`.
- The family `M : Fin n → Type v` lists the indecomposable non-projective modules up to
  isomorphism: each entry is indecomposable, non-projective and finitely generated, two entries
  are isomorphic only if they are equal, and every indecomposable non-projective finitely
  generated module is isomorphic to some entry. The determinant does not depend on the order of
  the list, since rows and columns are indexed by the same list.
- The determinant is taken over `ℤ`, with entries `(stableHomDim k (M j) (M i) : ℤ)`.
-/

universe u v

namespace OMA.S_mo_334752

/-- `M` is indecomposable: it is nonzero and has no decomposition into two nonzero
submodules `N₁ ⊕ N₂`. -/
def IsIndecomposable (A : Type v) [Ring A] (M : Type v) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ N₁ N₂ : Submodule A M, IsCompl N₁ N₂ → N₁ = ⊥ ∨ N₂ = ⊥

/-- `f : M →ₗ[A] N` factors through a projective `A`-module `Q`, `f = g ∘ h`. -/
def FactorsThroughProjective {A : Type v} [Ring A] {M N : Type v}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) : Prop :=
  ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module A Q), Module.Projective A Q ∧
    ∃ (h : M →ₗ[A] Q) (g : Q →ₗ[A] N), f = g.comp h

/-- The `k`-dimension of the stable Hom space `\underline{Hom}_A(M, N)`: the quotient of
`Hom_A(M, N)` by the `k`-span of the maps factoring through a projective module. -/
noncomputable def stableHomDim (k : Type u) [Field k] {A : Type v} [Ring A] [Algebra k A]
    (M N : Type v) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
    [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N] : ℕ :=
  Module.finrank k
    ((M →ₗ[A] N) ⧸ Submodule.span k {f : M →ₗ[A] N | FactorsThroughProjective f})

/-- For every finite dimensional algebra `A` over a field `k`, let `M_1, …, M_n` be the
indecomposable non-projective finitely generated modules, listed once each up to isomorphism.
Then the determinant of the matrix `(dim_k \underline{Hom}_A(M_j, M_i))_{i,j}` is nonnegative. -/
theorem main :
    ∀ (k : Type u) [Field k] (A : Type v) [Ring A] [Algebra k A] [FiniteDimensional k A]
      (n : ℕ) (M : Fin n → Type v) [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
      [∀ i, Module k (M i)] [∀ i, IsScalarTower k A (M i)],
      (∀ i, Module.Finite A (M i)) →
      (∀ i, IsIndecomposable A (M i)) →
      (∀ i, ¬ Module.Projective A (M i)) →
      (∀ i j, Nonempty (M i ≃ₗ[A] M j) → i = j) →
      (∀ (X : Type v) [AddCommGroup X] [Module A X] [Module k X] [IsScalarTower k A X],
        Module.Finite A X → IsIndecomposable A X → ¬ Module.Projective A X →
          ∃ i, Nonempty (M i ≃ₗ[A] X)) →
      0 ≤ (Matrix.of fun i j => ((stableHomDim k (A := A) (M j) (M i) : ℕ) : ℤ)).det := by
  sorry

end OMA.S_mo_334752
