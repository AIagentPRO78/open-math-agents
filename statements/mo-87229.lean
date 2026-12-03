import Mathlib

/-!
# Continuous images of Cantor cubes

Source: https://mathoverflow.net/questions/87229 (question by Ramiro de la Vega, 2012;
the question text is CC BY-SA, the original question is due to Efimov, 1965).

The source asks, in its own words: "Suppose that `ℵ₁ < 𝔠 < 2^ℵ₁`. Is there a zero-dimensional
homogeneous dyadic space of weight `𝔠` that is not homeomorphic to `2^𝔠`?" It calls this
"the real question (perhaps still open)". Its bullet list of known answers to Efimov's
question is: Pashenkov (1974), yes if `κ = 2^μ` for some uncountable `μ`; Shapiro (1993) and
Bell (1994), no if `κ = ℵ₁`. (Its sentence "yes when `𝔠 = ℵ₁`, no when `𝔠 = 2^ℵ₁`" answers
the original title question "is there only one such space?", which is the opposite of
Efimov's question, so it agrees with the bullets.) The hypotheses `ℵ₁ < 𝔠 < 2^ℵ₁` exclude
both known cases: `𝔠 = ℵ₁` is excluded, and `𝔠 = 2^μ` with `μ` uncountable would give
`𝔠 ≥ 2^ℵ₁`.

Which part is stated. `main` states exactly the question above, under its two hypotheses
`ℵ₁ < 𝔠` and `𝔠 < 2^ℵ₁`, with the answer "yes" as an existence claim. A proof of `main`
answers yes. The answer no is the different implication "under the same hypotheses, every
zero-dimensional homogeneous dyadic space of weight `𝔠` is homeomorphic to `2^𝔠`"; it is not
the negation of `main`. Since `ℵ₁ < 𝔠` is independent of the usual axioms, the negation of
`main` (which asserts the hypotheses) cannot be proved, so `main` records only the answer yes.

Definitions used (none of them is in Mathlib, so they are given here completely).
- A space `X` is dyadic if it is a compact Hausdorff continuous image of a Cantor cube
  `2^κ = (κ → Bool)` (product topology, `Bool` discrete), for some index type `κ`.
  (Efimov's dyadic spaces; compactness is automatic from the continuous surjection, it is
  stated for clarity.)
- Zero-dimensional: there is a base of the topology consisting of clopen sets.
- Homogeneous: for all `x y` there is a self-homeomorphism sending `x` to `y`.
- Weight `w(X) = κ`: `w(X)` is the least cardinality of a base of `X`. This is stated as:
  some base has cardinality `≤ κ`, and every base has cardinality `≥ κ`. The cardinality
  of a base `B : Set (Set X)` is `Cardinal.mk B`, a `Cardinal.{0}` since `X : Type`.
- `2^𝔠` is any Cantor cube whose index type `ι` has cardinality `𝔠`; the statement "not
  homeomorphic to `2^𝔠`" quantifies over all such `ι` (they all give homeomorphic cubes, so
  the choice does not matter).

Conventions. Spaces are types in universe `0` (`X : Type`), and all cardinals are `Cardinal.{0}`.
`𝔠 = Cardinal.continuum`, `ℵ₁ = Cardinal.aleph 1`, and
`2 ^ ℵ₁` is cardinal exponentiation. The index type `κ` of the Cantor cube in the dyadic
definition ranges over all types `Type`, which realises every cardinal.
-/

namespace OMA.S_mo_87229

open Cardinal

/-- `X` is a dyadic space: compact, Hausdorff, and a continuous surjective image of some
Cantor cube `κ → Bool` (product topology, `Bool` discrete). -/
def IsDyadicSpace (X : Type) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ T2Space X ∧
    ∃ (κ : Type) (f : (κ → Bool) → X), Continuous f ∧ Function.Surjective f

/-- `X` is zero-dimensional: it has a base consisting of clopen sets. -/
def IsZeroDimensionalSpace (X : Type) [TopologicalSpace X] : Prop :=
  ∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧ ∀ U ∈ B, IsClopen U

/-- `X` is homogeneous: for all points `x y` there is a self-homeomorphism of `X` with
`h x = y`. -/
def IsHomogeneousSpace (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x y : X, ∃ h : X ≃ₜ X, h x = y

/-- The weight of `X` is `κ`: the least cardinality of a base of the topology of `X` is `κ`.
A base of cardinality `≤ κ` exists, and every base has cardinality `≥ κ`. -/
def HasWeight (X : Type) [TopologicalSpace X] (κ : Cardinal.{0}) : Prop :=
  (∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧ Cardinal.mk B ≤ κ) ∧
    ∀ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B → κ ≤ Cardinal.mk B

/-- Efimov's question with `κ = 𝔠`, under the hypotheses `ℵ₁ < 𝔠 < 2^ℵ₁` of the source:
is there a zero-dimensional homogeneous dyadic space of weight `𝔠` that is not homeomorphic
to the Cantor cube `2^𝔠`? Here `2^𝔠` is `ι → Bool` for an index type `ι` of cardinality `𝔠`. -/
theorem main :
    (Cardinal.aleph 1 : Cardinal.{0}) < 𝔠 → 𝔠 < (2 : Cardinal.{0}) ^ Cardinal.aleph 1 →
      ∃ (X : Type) (_ : TopologicalSpace X),
        IsDyadicSpace X ∧ IsZeroDimensionalSpace X ∧ IsHomogeneousSpace X ∧ HasWeight X 𝔠 ∧
          ∀ ι : Type, Cardinal.mk ι = 𝔠 → ¬ Nonempty (X ≃ₜ (ι → Bool)) := by
  sorry

end OMA.S_mo_87229
