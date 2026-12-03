import Mathlib

/-!
# Hom-order and maximal submodules

Source: https://mathoverflow.net/questions/95972
Listed on the desk as https://lefttosolve.com/p/mo-95972

Source sentence (the question asked): "Given a maximal submodule `M_1` of `M` does there exist a
maximal submodule `N_1` of `N` such that `M_1 ≤_hom N_1`?", where `M ≤_hom N` means that
`dim_k Hom_R(X, M) ≤ dim_k Hom_R(X, N)` for all finite dimensional `R`-modules `X`, and `M`, `N`
are `d`-dimensional modules over a `k`-algebra `R` (`k` a field).

Which part is stated. Only the existence question of the source, in its natural universal reading:
for every field `k`, every `k`-algebra `R`, every pair of `R`-modules `M`, `N` of the same
finite `k`-dimension `d` with `M ≤_hom N`, and every maximal submodule `M₁` of `M`, there is a
maximal submodule `N₁` of `N` with `M₁ ≤_hom N₁`. The follow-up questions in the source (about
dimensions of endomorphism rings and closedness of the family of maximal submodules with maximal
endomorphism ring) are not stated.

Conventions.
- `k` is a field and `R` is a `k`-algebra (`Ring R`, `Algebra k R`); the modules `M`, `N`, and
  the modules `X` in the hom-order are `k`-vector spaces that are `R`-modules with
  `IsScalarTower k R _`, so `R` acts `k`-linearly. The modules are finite-dimensional over `k`.
- The source says "a `k`-algebra `R`"; in a comment the asker adds that he has finite dimensional
  `k`-algebras in mind. `R` is left arbitrary here, as in the question body. This does not change
  the question: with `I` the annihilator of `M ⊕ N` in `R`, the quotient `R / I` is finite
  dimensional, `Hom_R(X, L) = Hom_{R/I}(X / I X, L)` for every submodule `L` of `M` or `N`, and
  submodules over `R` and over `R / I` coincide, so the statement for `R` is the statement for
  the finite dimensional algebra `R / I`.
- `M₁ ≤_hom N₁` is the same inequality of hom-dimensions for the submodules; no equality of the
  dimensions of `M₁` and `N₁` is imposed, as none is stated in the source.
- "d-dimensional" means `Module.finrank k M = d` and `Module.finrank k N = d`.
- "finite dimensional `R`-modules `X`" means `X : Type` with `Module.Finite k X`.
- `Hom_R(X, M)` is `X →ₗ[R] M`, a `k`-vector space since `M` is a `k`-module with compatible
  actions; `dim_k` is `Module.finrank k`. Since `Hom_R(X, M) ⊆ Hom_k(X, M)` with `M` finite
  dimensional, this finrank is the genuine dimension and not a junk value.
- Maximal submodule means `IsCoatom` in the lattice of `R`-submodules (a proper submodule that is
  maximal among proper submodules).
- Universes: all types are in `Type` (universe 0); every finite-dimensional module over `k` is
  isomorphic to one in `Type` when `k`, `R` live in `Type`, so the quantification over `X` is the
  full one.
- No natural-number subtraction, division or junk values occur in the statement.
-/

namespace OMA.S_mo_95972

/-- The hom-order: `M ≤_hom N` means that `dim_k Hom_R(X, M) ≤ dim_k Hom_R(X, N)` for every
finite dimensional `R`-module `X`. -/
def HomLE (k R M N : Type) [Field k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N] : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module R X] [Module k X] [IsScalarTower k R X]
    [Module.Finite k X],
    Module.finrank k (X →ₗ[R] M) ≤ Module.finrank k (X →ₗ[R] N)

/-- For every field `k`, every `k`-algebra `R`, and every two `d`-dimensional finite
dimensional `R`-modules `M`, `N` with `M ≤_hom N`, and every maximal submodule `M₁` of `M`,
there is a maximal submodule `N₁` of `N` with `M₁ ≤_hom N₁`. -/
theorem main :
    ∀ (k R : Type) [Field k] [Ring R] [Algebra k R] (M N : Type)
      [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite k M]
      [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N] [Module.Finite k N]
      (d : ℕ), Module.finrank k M = d → Module.finrank k N = d → HomLE k R M N →
      ∀ M₁ : Submodule R M, IsCoatom M₁ →
        ∃ N₁ : Submodule R N, IsCoatom N₁ ∧ HomLE k R M₁ N₁ := by
  sorry

end OMA.S_mo_95972
