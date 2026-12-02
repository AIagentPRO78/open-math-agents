import Mathlib

/-!
# Around Chertanov's problem: a ZFC compact ccc radial space which is not separable

Source: https://mathoverflow.net/questions/489665 (posed by Santi Spadaro; listed on the desk
as https://lefttosolve.com/p/mo-489665).

The source's own question (its `QUESTION:` line): "What's a ZFC example of a compact ccc
radial space which is not separable?" Background from the source: Chertanov asked in the 70s
whether there is a compact ccc radial space which is not Fréchet; Alan Dow (1997) showed that
strengthening ccc to separable makes the answer consistently no; under CH there are examples
(Murray Bell; Argyros, Mercourakis and Negrepontis), but no ZFC example is known.

Which part is stated. The question asks for the existence of a ZFC example, so `main` states
exactly that existence: there is a Hausdorff compact space which is ccc, radial and not
separable. The existence is stated outright, with no extra set-theoretic hypothesis such as
CH or a Suslin tree, matching "ZFC example". A proof of `main` answers the question; no
statement of a negation is given here.

Conventions.
- All spaces are Hausdorff (`T2Space`), as the source assumes.
- Compact: `CompactSpace` (every open cover has a finite subcover, no separation axiom beyond
  the Hausdorff one above).
- ccc (countable chain condition): every family of pairwise disjoint nonempty open sets is
  countable.
- Radial: for every subset `A` and every point `x` in the closure of `A` there is a transfinite
  sequence `(f i)_{i ∈ W}` (a well-ordered index set `W`, equivalently an ordinal) with all
  terms in `A` which converges to `x`, i.e. every open neighbourhood of `x` contains all `f i`
  from some index on. This is the generalisation of Fréchet (countable sequences) obtained by
  replacing "countable sequence" with "transfinite sequence", as the source explains.
- Separable: `SeparableSpace` (Mathlib), i.e. there is a countable dense subset.
-/

namespace OMA.S_mo_489665

/-- `X` is ccc: every family of pairwise disjoint nonempty open subsets of `X` is countable. -/
def IsCCC (X : Type) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → 𝒰.PairwiseDisjoint id → 𝒰.Countable

/-- `X` is radial: for every `A ⊆ X` and every `x` in the closure of `A` there is a well-ordered
index set `W` and a transfinite sequence `f : W → X` with all terms in `A` that converges to `x`,
meaning that every open neighbourhood of `x` contains `f i` for all `i` beyond some index. -/
def IsRadial (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (A : Set X) (x : X), x ∈ closure A →
    ∃ (W : Type) (_ : LinearOrder W) (_ : WellFoundedLT W) (f : W → X), (∀ i, f i ∈ A) ∧
      ∀ U : Set X, IsOpen U → x ∈ U → ∃ i₀ : W, ∀ i : W, i₀ ≤ i → f i ∈ U

/-- The question of the source: there is a (ZFC) compact ccc radial Hausdorff space which is not
separable. -/
theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T2Space X ∧ CompactSpace X ∧ IsCCC X ∧ IsRadial X ∧
        ¬ TopologicalSpace.SeparableSpace X := by
  sorry

end OMA.S_mo_489665
