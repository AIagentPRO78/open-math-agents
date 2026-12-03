import Mathlib

/-!
# Transitive action by a compact group from a finite-commutator fundamental group

Source: https://mathoverflow.net/questions/410058
Listed on the desk as https://lefttosolve.com/p/mo-410058

Which part is stated. The source asks a yes/no question: suppose a Lie group `G` acts
transitively on a compact connected manifold `M` and the fundamental group of `M` has finite
commutator subgroup; must some compact group `K` act transitively on `M`? The question is
stated here exactly as asked, with no added hypothesis and no answer. The parenthetical
guess in the source ("probably related to the maximal compact subgroup of `G`") is not part
of the question and is not stated. The source's remark that the stronger hypothesis "π₁(M)
finite" gives the answer (Montgomery) is not stated either.

Conventions.
- `M` is a compact connected topological manifold of dimension `m`: a Hausdorff compact
  connected space with a `ChartedSpace` structure modelled on `EuclideanSpace ℝ (Fin m)`.
  Compactness makes the atlas finite, so second countability holds automatically.
- `G` is a Lie group of dimension `k`, in Mathlib's sense `LieGroup (𝓡 k) ∞ G`, and it is
  second countable, as in the standard definition of a Lie group. Mathlib's `LieGroup` does
  not include second countability; without it every group with the discrete topology would
  count as a Lie group of dimension `0`, and the hypothesis on `G` would say nothing.
- "`G` acts transitively" is a group action `G × M → M` that is jointly continuous
  (`ContinuousSMul`) and transitive (`MulAction.IsPretransitive`); it is not assumed to be
  smooth.
- "`K` is a compact group acting transitively" means `K` is a compact topological group
  (`IsTopologicalGroup` and `CompactSpace`) with a continuous transitive action on `M`.
- `π₁(M)` is the fundamental group `FundamentalGroup M x₀` at a fixed basepoint `x₀`. Since
  `M` is connected, the choice of basepoint does not change whether its commutator subgroup
  is finite.
- The commutator subgroup is Mathlib's `commutator`, the subgroup `⁅⊤, ⊤⁆`.
-/

namespace OMA.S_mo_410058

open scoped Manifold ContDiff

/-- The manifold `M` admits a continuous transitive action of some compact topological group. -/
def HasTransitiveCompactGroupAction (M : Type) [TopologicalSpace M] : Prop :=
  ∃ (K : Type) (_ : TopologicalSpace K) (_ : Group K) (_ : IsTopologicalGroup K)
    (_ : CompactSpace K) (_ : MulAction K M) (_ : ContinuousSMul K M),
    MulAction.IsPretransitive K M

/-- For every compact connected topological manifold `M` of dimension `m` with a basepoint
`x₀` whose fundamental group has finite commutator subgroup: if a (second countable) Lie group `G` of dimension
`k` acts continuously and transitively on `M`, then some compact group acts continuously and
transitively on `M`. -/
theorem main :
    ∀ (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] (x₀ : M),
      Finite (commutator (FundamentalGroup M x₀)) →
      ∀ (k : ℕ) (G : Type) [Group G] [TopologicalSpace G]
        [SecondCountableTopology G]
        [ChartedSpace (EuclideanSpace ℝ (Fin k)) G] [LieGroup (𝓡 k) ∞ G]
        [MulAction G M] [ContinuousSMul G M],
        MulAction.IsPretransitive G M → HasTransitiveCompactGroupAction M := by
  sorry

end OMA.S_mo_410058
