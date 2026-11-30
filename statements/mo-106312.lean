import Mathlib

/-!
# Strange normal subgroups of profinite groups

Source: https://mathoverflow.net/questions/106312 (posed by Colin Reid, 2012-09-04;
no answers at the time of formalizing).
Listed on the desk as https://lefttosolve.com/p/mo-106312

Question (paraphrased): is there an infinite profinite group `G` with a dense normal
subgroup `N` such that `N` contains no non-trivial closed normal subgroup of `G`, and
such that, in addition, every open subgroup of `G` is directly indecomposable and has
no abelian normal subgroups?

What is stated: the existence question itself, with the additional conditions of the
second part of the question. The statement asks for a witness `G` (a group with a
compact, Hausdorff, totally disconnected topological group structure, i.e. a profinite
group, which is infinite), a normal subgroup `N` that is dense, and the two conditions
on `N` and on the open subgroups. The answer is not given by the source; this is an
open question, so `main` is not claimed to be true or false.

Conventions and readings:
* "Profinite group" is taken as a group with a topology that is compact, Hausdorff and
  totally disconnected and makes multiplication and inversion continuous. This is the
  standard characterisation and matches Mathlib's `ProfiniteGrp`.
* "Dense normal subgroup `N`": `N` is a normal subgroup of `G` (as an abstract subgroup,
  not necessarily closed) whose closure is all of `G`.
* "`N` does not contain any non-trivial closed normal subgroup of `G`": every normal
  subgroup `M` of `G` that is closed in the topology and satisfies `M ≤ N` is trivial.
* "Directly indecomposable" for a group `H`: `H` is not an internal direct product of two
  non-trivial subgroups, i.e. there are no subgroups `A`, `B` with `A ≠ ⊥`, `B ≠ ⊥`,
  `A ⊔ B = ⊤`, `A ⊓ B = ⊥` and all elements of `A` commuting with all elements of `B`.
* "Has no abelian normal subgroups" is read as "has no non-trivial abelian normal
  subgroups": the trivial subgroup is always abelian and normal, so it is excluded.
* "All the open subgroups of `G`": quantified over every subgroup `H` of `G` whose
  underlying set is open, each viewed as a group in its own right.
* The two conditions on `H` are stated algebraically, but they agree with their
  topological readings. The closure of a non-trivial abelian normal subgroup of `H` is a
  non-trivial closed abelian normal subgroup, so it makes no difference whether the
  abelian normal subgroups are required to be closed. Once `H` has no non-trivial abelian
  normal subgroups, its centre is trivial. So in any decomposition `H = A × B` each factor
  is the centraliser of the other and is therefore closed, and since `H` is compact the
  decomposition is then also one of topological groups.
-/

namespace OMA.S_mo_106312

/-- A group is directly indecomposable if it is not the internal direct product of two
non-trivial subgroups. -/
def IsDirectlyIndecomposableGroup (H : Type*) [Group H] : Prop :=
  ¬ ∃ A B : Subgroup H, A ≠ ⊥ ∧ B ≠ ⊥ ∧ A ⊔ B = ⊤ ∧ A ⊓ B = ⊥ ∧
    ∀ a ∈ A, ∀ b ∈ B, a * b = b * a

/-- A group has no non-trivial abelian normal subgroups. -/
def HasNoNontrivialAbelianNormalSubgroup (H : Type*) [Group H] : Prop :=
  ∀ A : Subgroup H, A.Normal → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → A = ⊥

/-- There is an infinite profinite group `G` with a dense normal subgroup `N` that contains
no non-trivial closed normal subgroup of `G`, such that every open subgroup of `G` is directly
indecomposable and has no non-trivial abelian normal subgroups. -/
theorem main :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
      Infinite G ∧
      ∃ N : Subgroup G, N.Normal ∧ Dense (N : Set G) ∧
        (∀ M : Subgroup G, M.Normal → IsClosed (M : Set G) → M ≤ N → M = ⊥) ∧
        ∀ H : Subgroup G, IsOpen (H : Set G) →
          IsDirectlyIndecomposableGroup H ∧ HasNoNontrivialAbelianNormalSubgroup H := by
  sorry

end OMA.S_mo_106312
