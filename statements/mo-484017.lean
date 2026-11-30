import Mathlib

/-!
# Are the natural powers of two conservatively embedded in $\mathbb{C}$?

Source: https://mathoverflow.net/questions/484017 (posed by Noah Schweber; lo.logic, model-theory)

The question, as the source states it: consider $\mathbb{C}$ as a structure in the sense of
first-order logic with the graphs of addition and multiplication. Let $\mathcal{X}$ be the
substructure with underlying set $\{2^n : n \in \mathbb{N}\}$. Is there a relation on
$\mathcal{X}$ which is definable in $\mathbb{C}$ together with a predicate for $\mathcal{X}$,
but which is not definable in $\mathcal{X}$ itself?

What `main` states: the existence question itself, as a proposition. It asserts that there are
an arity `n` and a relation `R` on `𝒳` (a set of `n`-tuples of powers of two) such that `R` is
definable in `(ℂ, 𝒳)` (with a predicate for `𝒳`) and `R` is not definable in `𝒳`. The
existence claim is open; the body is `sorry`.

Conventions (the reading chosen; each one is the standard reading of the source):
* `ℂ` is a relational structure in the language `{+, ×}` whose two symbols are ternary
  relations, interpreted as the graphs `x + y = z` and `x * y = z`, as the source says "graphs".
  There are no other symbols (no constants `0`, `1`); equality is part of first-order logic.
  The asker confirms this signature in a comment on the source.
* `𝒳` is the substructure with the induced relations (restrictions of the two graphs to
  `{2^n}`). Since the language has no function symbols, every subset is a substructure. The
  induced `+` relation is not a function on `𝒳` (the set is not closed under addition).
* "Definable" is first-order definability with parameters (the usual model-theoretic
  convention): in `(ℂ, 𝒳)` the parameters come from `ℂ`, and in `𝒳` from `𝒳`. Parameter sets
  are finite; since a formula uses finitely many parameters this is the same as arbitrary
  parameter sets. The source does not mention parameters. On the `𝒳` side they make no
  difference: every element of `𝒳` is definable without parameters (`1` is the only `x` with
  `x * x = x`, and `2^(k+1)` is the only `y` with `2^k + 2^k = y`).
* "A predicate for `𝒳`" is a unary relation symbol interpreted as membership in `𝒳`.
* Arities `n` range over all natural numbers, and an `n`-ary relation on `𝒳` is a subset of
  `𝒳^n`. We view it as a subset `R` of `ℂ^n` with every coordinate in `𝒳`. Definability of the
  relation in `𝒳` is definability of `{y | (y i : ℂ) ∈ R}` in the induced structure on `𝒳`.
* `ℕ` contains `0`, so the powers are `1, 2, 4, …`.
-/

namespace OMA.S_mo_484017

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

/-- Relation symbols of the language `{+, ×}`: the graphs of addition and multiplication. -/
inductive GraphRel : ℕ → Type
  | add : GraphRel 3
  | mul : GraphRel 3

/-- The relational language `{+, ×}` (graphs), with no function symbols. -/
def LGraph : Language := ⟨fun _ => Empty, GraphRel⟩

/-- Relation symbols of `{+, ×}` together with a unary predicate symbol. -/
inductive GraphPredRel : ℕ → Type
  | add : GraphPredRel 3
  | mul : GraphPredRel 3
  | pred : GraphPredRel 1

/-- The language `{+, ×}` expanded by a predicate for `𝒳`. -/
def LGraphP : Language := ⟨fun _ => Empty, GraphPredRel⟩

/-- The set `{2^n : n ∈ ℕ}` of natural powers of two, as a subset of `ℂ`. -/
def powersOfTwo : Set ℂ := {z | ∃ n : ℕ, z = 2 ^ n}

/-- `ℂ` as a structure with the graphs of addition and multiplication. -/
instance instLGraphComplex : LGraph.Structure ℂ where
  funMap := fun {_} f _ => nomatch f
  RelMap := fun {n} r xs => match n, r with
    | _, .add => xs 0 + xs 1 = xs 2
    | _, .mul => xs 0 * xs 1 = xs 2

/-- `ℂ` with the graphs of addition and multiplication and a predicate for `𝒳`. -/
instance instLGraphPComplex : LGraphP.Structure ℂ where
  funMap := fun {_} f _ => nomatch f
  RelMap := fun {n} r xs => match n, r with
    | _, .add => xs 0 + xs 1 = xs 2
    | _, .mul => xs 0 * xs 1 = xs 2
    | _, .pred => xs 0 ∈ powersOfTwo

/-- The substructure `𝒳 = {2^n : n ∈ ℕ}` of `ℂ` in the language `{+, ×}`. The language has no
function symbols, so this is an arbitrary subset with the induced relations. -/
def Xsub : LGraph.Substructure ℂ where
  carrier := powersOfTwo
  fun_mem := fun {_} f => nomatch f

/-- Main statement: there exist an arity `n` and a relation `R` on `𝒳`, given as a set of
`n`-tuples in `ℂ` with all coordinates in `𝒳`, such that `R` is definable in `(ℂ, 𝒳)` (with
parameters from `ℂ`) and `R` is not definable in `𝒳` (with parameters from `𝒳`). -/
theorem main : ∃ (n : ℕ) (R : Set (Fin n → ℂ)),
    (∀ x ∈ R, ∀ i, x i ∈ powersOfTwo) ∧
    (∃ A : Set ℂ, A.Finite ∧ Set.Definable A LGraphP R) ∧
    ¬ ∃ B : Set (↥Xsub), B.Finite ∧
      Set.Definable B LGraph {y : Fin n → ↥Xsub | (fun i => ((y i : ↥Xsub) : ℂ)) ∈ R} := by
  sorry

end OMA.S_mo_484017
