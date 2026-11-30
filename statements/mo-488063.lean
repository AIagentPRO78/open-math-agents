import Mathlib

/-!
# Word problem for finite colimit of finite groups

Source: https://mathoverflow.net/questions/488063 (question by user68822, asked 2025-02-18;
at the time of writing it has no answers, and its three comments relate it to complexes of
groups (Bridson–Haefliger) without settling it; the question text is CC BY-SA).
Listed on the desk as https://lefttosolve.com/p/mo-488063

The question: let `I` be a finite category and `F : I ⥤ Grp` a functor into the category of
groups such that `F c` is a finite group for every object `c`. Does `colim F` always have a
solvable word problem?

Which part is stated. `main` states the question in its universal reading: for EVERY finite
category `I` and EVERY functor `F : I ⥤ Grp` with all `F c` finite, the colimit group
`colim F` has a solvable word problem. A proof answers the question yes; a counterexample
(a finite `I` and finite groups `F c` whose colimit has an unsolvable word problem) refutes
the statement as written.

Not stated. The author's follow-up questions are separate problems and are not stated here:
whether there is a single uniform algorithm taking `I` and `F` as encoded input, and the
author's remark that one may assume every `F f` is a monomorphism (that is a WLOG remark,
so the statement above does not assume it).

Conventions.
- A finite category is a `SmallCategory` with `FinCategory` (finitely many objects and
  finitely many morphisms), as in Mathlib.
- A group `H` has a solvable word problem if for some finite generating family
  `g : Fin k → H` (its image generates `H`) the set of words `w : List (Fin k × Bool)`
  (letter `(i, true)` for `g i`, `(i, false)` for `(g i)⁻¹`) that evaluate to `1` is a
  computable set. This is the standard definition; it does not depend on the chosen
  generating family. The definition mirrors `SolvableWordProblem` used in the other
  statements of this repository.
- `colim F` is the vertex of a colimit cocone of `F` in `GrpCat` (see `main`).
-/

namespace OMA.S_mo_488063

open CategoryTheory CategoryTheory.Limits

/-- A group `H` has a solvable word problem: for some finite generating family `g` of `H`,
the words in the letters `g i` and their inverses that evaluate to `1` form a computable set. -/
def SolvableWordProblem (H : Type*) [Group H] : Prop :=
  ∃ (k : ℕ) (g : Fin k → H), Function.Surjective (FreeGroup.lift g) ∧
    ComputablePred (fun w : List (Fin k × Bool) => FreeGroup.lift g (FreeGroup.mk w) = 1)

/-- For every finite category `I` and every functor `F : I ⥤ Grp` into groups with each `F c`
a finite group, the colimit group `colim F` has a solvable word problem. Here the colimit is
expressed as the vertex `C.pt` of any colimit cocone `C` (Mathlib does not yet provide all
colimits in `GrpCat`; any two colimit cocones have isomorphic vertices, and solvability of the
word problem is preserved by group isomorphisms, so this is the same statement). -/
theorem main :
    ∀ (I : Type) [SmallCategory I] [FinCategory I] (F : I ⥤ GrpCat.{0}),
      (∀ c : I, Finite (F.obj c)) → ∀ C : Cocone F, IsColimit C → SolvableWordProblem C.pt := by
  sorry

end OMA.S_mo_488063
