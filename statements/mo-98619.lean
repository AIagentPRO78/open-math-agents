import Mathlib

/-!
# Uncountable Lüroth problem

Source: https://mathoverflow.net/questions/98619 (posed by Ali Enayat; tagged ac.commutative-algebra, model-theory;
no answers on the page at the time of writing).

The source states the problem as:
"Let $F(X)$ be the field obtained by adding an uncountable collection of indeterminates (mutually
transcendental elements) to a prime field $F$. Is there an example of a subfield $E$ of $F(X)$ of the
same cardinality as $X$ that is not isomorphic to $F(X)$?"

Which part is stated. `main` states the question in its existence form, as the source asks it: for every
prime field `F` and every uncountable set `X` of indeterminates, there is a subfield `E` of the rational
function field `F(X)` with `|E| = |X|` such that `E` is not isomorphic to `F(X)`. The source does not say
whether the answer is yes or no, so `main` is neither claimed nor refuted here.

Reading. The source introduces `F` and `X` with "Let", so they are fixed but arbitrary, and the question
is read in its natural universal form: for each prime field `F` and each uncountable `X`, is there such an
`E`? A proof of `main` answers the question yes (for every `F` and `X`). A prime field `F` and an
uncountable `X` for which every subfield of `F(X)` of cardinality `|X|` is isomorphic to `F(X)` refute
`main`. A weaker existential reading (one example for some `F` and some `X`) follows from `main`.

Conventions.
- `F(X)` is the field of fractions `FractionRing (MvPolynomial X F)` of the polynomial ring over `F` in
  indeterminates indexed by `X`. The indeterminates are mutually transcendental by construction.
- "Prime field": a field `F` whose prime subfield is all of `F`, i.e. `(⊥ : Subfield F) = ⊤`, equivalently
  `F` has no proper subfield (Mathlib's `Mathlib.FieldTheory.PrimeField` phrases this as
  `Subsingleton (Subfield F)`). Up to isomorphism such a field is `ℚ` or `ZMod p` for a prime `p`.
- "Uncountable collection": `X` is not countable (`¬ Countable X`).
- "Of the same cardinality as `X`": `Cardinal.mk E = Cardinal.mk X`, where `E` is viewed as a type.
- "Not isomorphic to `F(X)`": there is no ring isomorphism `E ≃+* F(X)`. A ring isomorphism between fields
  is a field isomorphism.
- `F` and `X` range over `Type` (universe 0), as the source does not restrict them further.
-/

namespace OMA.S_mo_98619

/-- A prime field: a field equal to its prime subfield, i.e. with no proper subfield. -/
def IsPrimeFieldMO (F : Type) [Field F] : Prop :=
  (⊥ : Subfield F) = ⊤

/-- The question: for every prime field `F` and every uncountable set `X` of indeterminates, is there a
subfield `E` of `F(X)` with the same cardinality as `X` which is not isomorphic to `F(X)`?
Stated in the existence form the source asks for. -/
theorem main : ∀ (F : Type) [Field F], IsPrimeFieldMO F → ∀ (X : Type), ¬ Countable X →
    ∃ E : Subfield (FractionRing (MvPolynomial X F)),
      Cardinal.mk E = Cardinal.mk X ∧
        ¬ Nonempty (E ≃+* FractionRing (MvPolynomial X F)) := by
  sorry

end OMA.S_mo_98619
