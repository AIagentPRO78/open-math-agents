import Mathlib

/-!
# Henselian couples and finite étale morphisms

Source: https://mathoverflow.net/questions/149231/henselian-couples-and-finite-etale-morphisms
Listed on the desk as https://lefttosolve.com/p/mo-149231

Which part is stated. The question asks whether, for every Henselian couple `(S, S₀)`, base change
along `S₀ ↪ S` gives an equivalence between finite étale `S`-schemes and finite étale `S₀`-schemes.
The source says this holds when `S` is affine (Elkik; a short argument in the answers) and that the
general case is open. `main` states the general question: for EVERY scheme `S`, every closed
subscheme `S₀` with `(S, S₀)` a Henselian couple, base change is fully faithful on finite étale
`S`-schemes and essentially surjective onto finite étale `S₀`-schemes. Together these two clauses
are exactly the statement that the base change functor restricts to an equivalence of the full
subcategories of finite étale objects.

Conventions.
- A Henselian couple `(S, S₀)` with `i : S₀ ⟶ S` a closed immersion means: for every finite
  morphism `f : X ⟶ S`, with `X₀ := X ×_S S₀` (the pullback of `f` and `i`, with first projection
  `pullback.fst f i : X₀ ⟶ X`), the map sending a clopen `U ⊆ X` to its preimage `U ×_S S₀` in `X₀`
  is a bijection from the clopen subsets of `X` onto those of `X₀`.
- Finite étale means `IsFinite` and `Etale` as morphisms to the base; base change is
  `Over.pullback i : Over S ⥤ Over S₀`.
- Schemes live in one fixed universe `u`.
-/

namespace OMA.S_mo_149231

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/-- `(S, S₀)` is a Henselian couple, where `i : S₀ ⟶ S`: for every finite `f : X ⟶ S`, the map
`U ↦ U ×_S S₀` from clopen subsets of `X` to clopen subsets of `X ×_S S₀` is bijective. -/
def IsHenselianCouple {S S₀ : Scheme.{u}} (i : S₀ ⟶ S) : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ S), IsFinite f →
    Function.Bijective (fun U : {U : Set X // IsClopen U} =>
      (⟨pullback.fst f i ⁻¹' U.1, U.2.preimage (pullback.fst f i).continuous⟩ :
        {V : Set (↑(pullback f i : Scheme.{u})) // IsClopen V}))

/-- For every scheme `S` and closed subscheme `S₀ ⊆ S` forming a Henselian couple, base change
along `S₀ ⟶ S` is fully faithful on finite étale `S`-schemes and essentially surjective onto
finite étale `S₀`-schemes. -/
theorem main :
    ∀ (S S₀ : Scheme.{u}) (i : S₀ ⟶ S), IsClosedImmersion i → IsHenselianCouple i →
      (∀ X Y : Over S, IsFinite X.hom → Etale X.hom → IsFinite Y.hom → Etale Y.hom →
        Function.Bijective (fun φ : X ⟶ Y => (Over.pullback i).map φ)) ∧
      (∀ Y : Over S₀, IsFinite Y.hom → Etale Y.hom →
        ∃ X : Over S, IsFinite X.hom ∧ Etale X.hom ∧ Nonempty ((Over.pullback i).obj X ≅ Y)) := by
  sorry

end OMA.S_mo_149231
