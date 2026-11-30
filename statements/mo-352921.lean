import Mathlib

/-!
# Approximating ring maps of finite Tor-dimension

Source: https://mathoverflow.net/questions/352921 (title: "Approximating ring maps of finite Tor-dimension").

The question asks, for a commutative ring `R` and a finitely presented `R`-algebra `S` of finite
Tor-dimension over `R`: can `R → S` be obtained as a base change along some ring map `R₀ → R`
of a finitely presented map `R₀ → S₀` of finite Tor-dimension with `R₀` Noetherian, and can
`R₀` furthermore be taken to be of finite type over `ℤ`?

What is stated: the two questions, each as a yes/no existence claim, for all commutative rings
`R` and all finitely presented `R`-algebras `S` of finite Tor-dimension over `R`.
* Part 1 (`∃ R₀ Noetherian ...`): there exist a Noetherian commutative ring `R₀`, a ring map
  `f : R₀ → R`, and a finitely presented `R₀`-algebra `S₀` of finite Tor-dimension over `R₀`,
  such that `S ≅ R ⊗[R₀] S₀` as `R`-algebras (the base change of `S₀` along `f`).
* Part 2 (`∃ R₀ of finite type over ℤ ...`): the same, with the stronger requirement that
  `R₀` is of finite type over `ℤ` (which in particular forces `R₀` to be Noetherian, so
  Part 2 is the "furthermore" clause of the question). The two parts are kept as separate
  existential claims, joined by `∧`, following the two questions in the source.
  `main` is the answer "yes and yes" (the answer claimed, via Lurie's SAG Prop. 6.1.6.1, in one
  reply on the source page; another reply shows that argument is incomplete and suspects "no").
  Since Part 2 implies Part 1, a proof of `main` answers both questions yes, and a proof of
  `¬ main` gives some `R`, `S` for which at least the "furthermore" question has answer no.

Conventions and choices:
* "Finite Tor-dimension over `R`" for an `R`-module `N` is the standard definition: there is
  `n : ℕ` such that `Tor_i^R(N, M) = 0` for all `i > n` and all `R`-modules `M`. Mathlib has no
  Tor-dimension, so this is written with Mathlib's `CategoryTheory.Tor` (the left-derived
  functor of the tensor product on `ModuleCat R`), via `HasFiniteTorDim`.
* `S` and `R₀` are taken in the same universe as `R`, and `S₀` too (all rings in `Type u`).
  This loses nothing: a ring `R₀` of finite type over `ℤ` is countable, and a Noetherian `R₀`
  that works can be replaced by a countable subring `R₁ ⊆ R₀` over which `R₀` is faithfully
  flat and which holds the coefficients of a presentation of `S₀`; `R₁` is then Noetherian
  and the corresponding `S₁` again has finite Tor-dimension (faithfully flat descent).
* "Realized as the base change" is read as an `R`-algebra isomorphism
  `S ≃ₐ[R] R ⊗[R₀] S₀`, where `R` is an `R₀`-algebra via `f`.
* "Finitely presented" is Mathlib's `Algebra.FinitePresentation`.
* No further hypotheses are added; the question is stated for all `R` and `S` as asked.
-/

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace OMA.S_mo_352921

/-- An `R`-algebra `S` has finite Tor-dimension over `R` if there is `n : ℕ` with
`Tor_i^R(S, M) = 0` for every `i > n` and every `R`-module `M`. -/
def HasFiniteTorDim (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∃ n : ℕ, ∀ i : ℕ, n < i → ∀ M : ModuleCat.{u} R,
    IsZero (((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R S)).obj M)

theorem main :
    ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra R S],
      Algebra.FinitePresentation R S → HasFiniteTorDim R S →
      (∃ (R₀ : Type u) (_ : CommRing R₀) (_ : IsNoetherianRing R₀) (f : R₀ →+* R)
          (S₀ : Type u) (_ : CommRing S₀) (_ : Algebra R₀ S₀),
          Algebra.FinitePresentation R₀ S₀ ∧ HasFiniteTorDim R₀ S₀ ∧
          letI : Algebra R₀ R := f.toAlgebra
          Nonempty (S ≃ₐ[R] R ⊗[R₀] S₀)) ∧
      (∃ (R₀ : Type u) (_ : CommRing R₀) (_ : Algebra.FiniteType ℤ R₀) (f : R₀ →+* R)
          (S₀ : Type u) (_ : CommRing S₀) (_ : Algebra R₀ S₀),
          Algebra.FinitePresentation R₀ S₀ ∧ HasFiniteTorDim R₀ S₀ ∧
          letI : Algebra R₀ R := f.toAlgebra
          Nonempty (S ≃ₐ[R] R ⊗[R₀] S₀)) := by
  sorry

end OMA.S_mo_352921
