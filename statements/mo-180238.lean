import Mathlib

/-!
# Dimension of totally reflexive modules

Source: https://mathoverflow.net/questions/180238
Listed on the desk as https://lefttosolve.com/p/mo-180238

Source text (the question): "Suppose `(R, m)` is a local ring and `M` is totally reflexive. Is it
true that `dim M = dim R`?" Here `R` is commutative and Noetherian (the source's standing
assumption), and `M` is a finitely generated `R`-module.

Definition (from the source): `M` is totally reflexive if
(i) `Ext^i_R(M, R) = 0` for all `i > 0`,
(ii) `Ext^i_R(M*, R) = 0` for all `i > 0`, where `M* = Hom_R(M, R)`,
(iii) the canonical map `δ_M : M → M**` is an isomorphism, where `M** = Hom_R(M*, R)`.

Which part is stated. The question is stated in full: for every commutative Noetherian local
ring `R` and every finitely generated totally reflexive `R`-module `M`, the Krull dimension of
`M` equals the Krull dimension of `R`.

Conventions.
- `dim M` is the Krull dimension of the support of `M`, i.e. `dim R/Ann(M)`, which is Mathlib's
  `Module.supportDim R M`. `dim R` is `ringKrullDim R`.
- `Ext^i_R(X, R)` is Mathlib's `CategoryTheory.Abelian.Ext` on `ModuleCat R` (with the standard
  `HasExt` instance), and "`= 0`" is expressed as `Subsingleton`.
- `M*` is `Module.Dual R M` and `δ_M` is `Module.Dual.eval R M`; "isomorphism" is
  `Function.Bijective` (an `R`-linear bijection is an isomorphism).
- The zero module is excluded by the hypothesis `Nontrivial M`. It satisfies (i)-(iii) trivially,
  but its support is empty, so its dimension is `⊥` (the convention for `-∞`) and the question is
  about nonzero modules. This is the one addition beyond the source text; the source does not
  state it.
-/

namespace OMA.S_mo_180238

open CategoryTheory

/-- `M` is totally reflexive over `R`: the conditions (i), (ii), (iii) of the source. -/
def IsTotallyReflexive (R : Type) [CommRing R] (M : ModuleCat.{0} R) : Prop :=
  letI : HasExt.{1} (ModuleCat.{0} R) := HasExt.standard _
  (∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext M (ModuleCat.of R R) i)) ∧
  (∀ i : ℕ, 0 < i →
      Subsingleton (Abelian.Ext (ModuleCat.of R (Module.Dual R M)) (ModuleCat.of R R) i)) ∧
  Function.Bijective (Module.Dual.eval R M)

/-- For every commutative Noetherian local ring `R` and every nonzero, finitely generated,
totally reflexive `R`-module `M`, the Krull dimension of `M` equals the Krull dimension of `R`. -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (M : ModuleCat.{0} R),
      Nontrivial M → Module.Finite R M → IsTotallyReflexive R M →
        Module.supportDim R M = ringKrullDim R := by
  sorry

end OMA.S_mo_180238
