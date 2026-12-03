import Mathlib

/-!
# Lifting embeddings of `X × N` into the plane, up to isotopy

Source: https://mathoverflow.net/questions/383063
Listed on the desk as https://lefttosolve.com/p/mo-383063

Which part is stated. The post asks several related things. This file states only the
question the author marks as the more elaborate version: for `N = {0} ∪ {1/n : n ≥ 1}`
(a countable compact set with the topology from `ℝ`), if `f̃ : X × N → ℝ²` is an embedding
with Hausdorff dimension `1`, and `g : X → ℝ²` is another embedding with Hausdorff dimension
`1`, then there is an embedding `g̃ : X × N → ℝ²` whose restriction to each slice `X × {n}`
is isotopic to `g`. The Cantor-set version and the "stronger" follow-up about prescribing the
slices `g_n` are not stated.

Conventions.
- `X` is a continuum: a nonempty compact connected Hausdorff topological space.
- An embedding is `Topology.IsEmbedding`, into the plane `EuclideanSpace ℝ (Fin 2)`.
- `dimH` is Hausdorff dimension (valued in `ℝ≥0∞`).
- Two maps `a b : X → ℝ²` are isotopic if there is a continuous `H : X × [0,1] → ℝ²` such
  that every slice `H (·, t)` is an embedding, `H (·, 0) = a` and `H (·, 1) = b`.
  This is isotopy of embeddings (not ambient isotopy), as the post uses it.
- `N` is the set `{x : ℝ | x = 0 ∨ ∃ n : ℕ, 0 < n ∧ x = 1 / n}`; `n` ranges over `ℕ` with
  `n ≥ 1`, so no junk value `1/0` enters.
-/

namespace OMA.S_mo_383063

open scoped unitInterval

/-- The set `N = {0} ∪ {1/n : n ∈ ℕ, n ≥ 1}` inside `ℝ`. -/
def N : Set ℝ := {x | x = 0 ∨ ∃ n : ℕ, 0 < n ∧ x = 1 / (n : ℝ)}

/-- Two maps `a b : X → EuclideanSpace ℝ (Fin 2)` are isotopic, as embeddings:
there is a continuous `H : X × [0,1] → ℝ²` with every slice `H (·, t)` an embedding,
`H (·, 0) = a` and `H (·, 1) = b`. -/
def IsotopicEmb {X : Type*} [TopologicalSpace X] (a b : X → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ H : X × unitInterval → EuclideanSpace ℝ (Fin 2),
    Continuous H ∧
    (∀ t : unitInterval, Topology.IsEmbedding (fun x => H (x, t))) ∧
    (∀ x, H (x, 0) = a x) ∧
    (∀ x, H (x, 1) = b x)

/-- If `f̃ : X × N → ℝ²` is an embedding with `dimH (f̃(X × N)) = 1`, and `g : X → ℝ²` is an
embedding with `dimH (g(X)) = 1`, then there is an embedding `g̃ : X × N → ℝ²` such that for
each `n ∈ N` the restriction `x ↦ g̃ (x, n)` is isotopic to `g`. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      (f : X × ↥N → EuclideanSpace ℝ (Fin 2)),
      Topology.IsEmbedding f → dimH (Set.range f) = 1 →
      ∀ g : X → EuclideanSpace ℝ (Fin 2),
        Topology.IsEmbedding g → dimH (Set.range g) = 1 →
        ∃ gt : X × ↥N → EuclideanSpace ℝ (Fin 2),
          Topology.IsEmbedding gt ∧
          ∀ n : ↥N, IsotopicEmb (fun x => gt (x, n)) g := by
  sorry

end OMA.S_mo_383063
