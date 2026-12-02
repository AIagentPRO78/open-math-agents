import Mathlib

/-!
# Does homology of free loop spaces detect weak homotopy equivalences?

Source: https://mathoverflow.net/questions/358601
Listed on the desk as https://lefttosolve.com/p/mo-358601

Quote (first question of the source): "Given `f:X \to Y` a continuous map between two spaces
(*unpointed* CW-complexes) such that `f` induces an isomorphism in homology with integer
coefficient, and `f` induces an isomorphism on homology of the free loop spaces:
`H_*(X^{S^1}) \to H_*(Y^{S^1})` (also with integer coefficient). Does `f` has to be a weak
homotopy equivalence ?"

Which part is stated. Only the first question is stated. The second question (the variant with
`H_*(X^K)` for every finite CW complex `K`) is a separate question and is not stated here. The
statement `main` asks the question in its universal reading: for every pair of CW complexes
`X`, `Y` and every continuous map `f : X → Y` that is an isomorphism on integral singular
homology and on integral singular homology of the free loop spaces, `f` is a weak homotopy
equivalence. A proof answers the question yes; a counterexample answers it no.

Conventions.
- All spaces are unpointed. CW complexes are the classical (Whitehead) `CWComplex` on `Set.univ`
  of a Hausdorff space. Mathlib's class does not itself include the Hausdorff condition, so
  `T2Space` is assumed explicitly.
- `X^{S^1}` is the unbased free loop space `C(Circle, X)` with the compact-open topology, and
  the induced map is postcomposition with `f`.
- Integral singular homology is `singularHomologyFunctor (ModuleCat ℤ) n` applied to the
  coefficient module `ℤ`, evaluated on the space.
- `f` is a weak homotopy equivalence when, for every `n : ℕ` and every basepoint `x`, the
  map induced on `n`-th homotopy groups is bijective. For `n = 0` this is the bijection on path
  components, since `HomotopyGroup (Fin 0)` is `ZerothHomotopy`.
-/

noncomputable section

namespace OMA.S_mo_358601

open CategoryTheory AlgebraicTopology Topology Topology.Homotopy ContinuousMap

/-- Postcomposition with `f` on generalized loops `I^N → X` sending the boundary to `x`. -/
def genLoopMap (N : Type) [DecidableEq N] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x : X) (p : Ω^ N X x) : Ω^ N Y (f x) :=
  ⟨f.comp p.1, fun y hy => congrArg f (p.2 y hy)⟩

/-- The map `π_N(X, x) → π_N(Y, f x)` induced by `f`, on the quotient defining the homotopy
group. -/
def homotopyGroupMap (N : Type) [DecidableEq N] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    HomotopyGroup N X x → HomotopyGroup N Y (f x) :=
  Quotient.map (genLoopMap N f x) (fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h f)

/-- `f` is a weak homotopy equivalence: for every `n` and every basepoint `x`, the map induced
on the `n`-th homotopy group (path components for `n = 0`) is bijective. -/
def IsWeakHomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Prop :=
  ∀ (n : ℕ) (x : X), Function.Bijective (homotopyGroupMap (Fin n) f x)

/-- The map `X^{S^1} → Y^{S^1}` on unbased free loop spaces induced by `f`. -/
def freeLoopMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(C(Circle, X), C(Circle, Y)) :=
  ⟨fun γ => f.comp γ, ContinuousMap.continuous_postcomp f⟩

/-- Integral singular homology `H_n` of a space. -/
abbrev intHomology (n : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat ℤ :=
  ((singularHomologyFunctor (ModuleCat ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

/-- The map `H_n(X) → H_n(Y)` induced by `f`. -/
abbrev intHomologyMap (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : intHomology n X ⟶ intHomology n Y :=
  ((singularHomologyFunctor (ModuleCat ℤ) n).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)

/-- The map `H_n(X^{S^1}) → H_n(Y^{S^1})` induced by `f`. -/
abbrev freeLoopHomologyMap (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    ((singularHomologyFunctor (ModuleCat ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of C(Circle, X)) ⟶
      ((singularHomologyFunctor (ModuleCat ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of C(Circle, Y)) :=
  ((singularHomologyFunctor (ModuleCat ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom (freeLoopMap f))

/-- For unpointed CW complexes `X` and `Y` and a continuous map `f : X → Y` that is an
isomorphism on integral homology and on integral homology of the free loop spaces, `f` is a
weak homotopy equivalence. -/
theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
      [CWComplex (Set.univ : Set X)] [CWComplex (Set.univ : Set Y)] (f : C(X, Y)),
      (∀ n : ℕ, IsIso (intHomologyMap n f)) →
      (∀ n : ℕ, IsIso (freeLoopHomologyMap n f)) →
      IsWeakHomotopyEquiv f := by
  sorry

end OMA.S_mo_358601

end
