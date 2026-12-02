import Mathlib

/-!
# Asymptotically discrete ultrafilters

Source: https://mathoverflow.net/questions/326372 (MathOverflow, "Asymptotically discrete ultrafilters",
Definitions 1 and 2 and Problem 1 of the question; no answers or comments at the time of writing).

Source's question (Problem 1): "Does an asymptotically discrete ultrafilter exist in ZFC?"

What is stated: the existence claim `∃ 𝒰, IsAsymptoticallyDiscreteUltrafilter 𝒰`, where
`𝒰` ranges over ultrafilters on `ω = ℕ`. The question is open, so the proof of `main` is not given here.
A proof of `main` answers the question affirmatively (the answer the source expects, Remark 1); note that
Lean's foundations are slightly stronger than ZFC, and a negative answer (a model of ZFC with no such
ultrafilter) would be a consistency result, not a Lean proof of `¬ main`.

Conventions and reading:
* A subset `D` of a metric space `X` is asymptotically discrete if for every `r ∈ ℕ` there is a bounded
  set `B ⊆ X` with `r ≤ dist x y` for all distinct `x, y ∈ D \ B` (the source's definition, applied to `X = ℤ`
  with its standard Euclidean metric `dist x y = |x - y|`). "Bounded" is Mathlib's `Bornology.IsBounded`
  (in `ℤ` this is the same as finite).
* Definition 2 of the source: an ultrafilter `𝒰` on `ω` is asymptotically discrete if for every injective
  `f : ω → ℤ` there is `U ∈ 𝒰` such that `f '' U` is asymptotically discrete in `ℤ`.
* "Ultrafilter on ω" is read as a non-principal (free) ultrafilter, i.e. every member is infinite. This is the
  standard reading in set theory (the source's examples, p-points, q-points and Kunen's OK-ultrafilters, are
  non-principal). It is needed for the question to be non-trivial: a principal ultrafilter is asymptotically
  discrete by Definition 2 (its members' images are finite, hence eventually empty), which would make the
  existence claim trivially true.
-/

namespace OMA.S_mo_326372

open Filter Set

/-- A subset `D` of the metric space `ℤ` is asymptotically discrete if for every `r : ℕ` there is a bounded
set `B ⊆ ℤ` such that `r ≤ dist x y` for all distinct points `x, y ∈ D \ B`. -/
def IsAsymptoticallyDiscrete (D : Set ℤ) : Prop :=
  ∀ r : ℕ, ∃ B : Set ℤ, Bornology.IsBounded B ∧
    ∀ x ∈ D \ B, ∀ y ∈ D \ B, x ≠ y → (r : ℝ) ≤ dist x y

/-- A (non-principal) ultrafilter `𝒰` on `ω = ℕ` is asymptotically discrete if every member of `𝒰` is infinite
and for every injective `f : ℕ → ℤ` there is `U ∈ 𝒰` such that `f '' U` is asymptotically discrete in `ℤ`. -/
def IsAsymptoticallyDiscreteUltrafilter (𝒰 : Ultrafilter ℕ) : Prop :=
  (∀ U ∈ 𝒰, U.Infinite) ∧
    ∀ f : ℕ → ℤ, Function.Injective f → ∃ U ∈ 𝒰, IsAsymptoticallyDiscrete (f '' U)

/-- Problem 1 of the source: does an asymptotically discrete ultrafilter on `ω` exist? -/
theorem main : ∃ 𝒰 : Ultrafilter ℕ, IsAsymptoticallyDiscreteUltrafilter 𝒰 := by
  sorry

end OMA.S_mo_326372
