import Mathlib

/-!
# Smooth isotopy of smoothly homotopic open embeddings of Hilbert manifolds

Source: https://mathoverflow.net/questions/153046
Listed on the desk as https://lefttosolve.com/p/mo-153046

Source text (question): "A theorem of Chapman (Chapman, T. A. Homotopic homeomorphisms of
infinite-dimensional manifolds. Compositio Math. 27 (1973), 135–140) states that every two open
embeddings `f,g:M→N` of Hilbert manifolds (he states it more generally) which are homotopic are
also isotopic in the sense that each level is an open embedding. Is it also true in the smooth
category? Is it true if we replace open embedding with submersion?"

Which part is stated. `main` states the first question, the smooth-category version of
Chapman's theorem, as the title reads: smooth open embeddings `f, g` of Hilbert manifolds which
are smoothly homotopic are smoothly isotopic, through smooth open embeddings. The second
question (submersions in place of open embeddings) is NOT stated here: it needs a notion of
isotopy through submersions that the source does not pin down, so it is left out.

Conventions.
- Hilbert manifolds are taken as in Chapman's paper, where an `F`-manifold is a paracompact
  manifold modelled on `F`, and `F` may be any infinite-dimensional Hilbert space (separable or
  not). So the model is an arbitrary infinite-dimensional real Hilbert space `E`
  (`InnerProductSpace ℝ E`, `CompleteSpace E`, `¬ FiniteDimensional ℝ E`); `M` and `N` are
  Hausdorff, paracompact `C^∞` manifolds modelled on `E` (`ChartedSpace E` plus `IsManifold`
  with the model `𝓘(ℝ, E)`). Both are modelled on the same `E`, as in Chapman's theorem.
  Infinite dimension is needed: in `ℝⁿ`, `n ≥ 1`, the identity and a reflection are homotopic
  open embeddings that are not isotopic through open embeddings.
- A smooth open embedding `f : M → N` is a `C^∞` map which is a topological open embedding
  (`Topology.IsOpenEmbedding`) and whose inverse is `C^∞` on its open image: there is a map
  `g : N → M` with `g ∘ f = id` and `g` `C^∞` on `range f`. This is exactly a diffeomorphism
  of `M` onto an open subset of `N`.
- A smooth homotopy from `f` to `g` is a `C^∞` map `H : ℝ × M → N` with `H (0, ·) = f` and
  `H (1, ·) = g`. Using all of `ℝ` as the parameter line is equivalent to using `[0,1]`
  (reparametrize by a smooth function `ℝ → [0,1]` that is `0` near `(-∞, 0]` and `1` near
  `[1, ∞)`).
- A smooth isotopy from `f` to `g` is a `C^∞` map `G : ℝ × M → N` with `G (0, ·) = f`,
  `G (1, ·) = g`, and each level `G (t, ·)` for `t ∈ [0,1]` a smooth open embedding.
  The parameter values outside `[0,1]` are unconstrained beyond smoothness.
-/

open scoped Manifold ContDiff
open Set

namespace OMA.S_mo_153046

/-- `f : M → N` is a smooth open embedding of manifolds modelled on `E`: `f` is `C^∞`, a
topological open embedding, and it has a `C^∞` inverse `g` on the open set `range f`. -/
def IsSmoothOpenEmbedding (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace E N] (f : M → N) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f ∧ Topology.IsOpenEmbedding f ∧
    ∃ g : N → M, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g (range f) ∧ ∀ x, g (f x) = x

universe w u v

/-- Smooth open embeddings `f, g : M → N` of Hilbert manifolds (Hausdorff, paracompact, modelled
on an infinite-dimensional real Hilbert space `E`) which are smoothly homotopic (by a `C^∞` map
`H` on `ℝ × M` with `H (0, ·) = f` and `H (1, ·) = g`) are smoothly isotopic: there is a `C^∞`
map `G` on `ℝ × M` with `G (0, ·) = f`, `G (1, ·) = g`, and each level `G (t, ·)` with
`t ∈ [0,1]` a smooth open embedding. -/
theorem main :
    ∀ (E : Type w) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
      ¬ FiniteDimensional ℝ E →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ParacompactSpace M] [ChartedSpace E M]
        [IsManifold 𝓘(ℝ, E) ∞ M]
        (N : Type v) [TopologicalSpace N] [T2Space N] [ParacompactSpace N] [ChartedSpace E N]
        [IsManifold 𝓘(ℝ, E) ∞ N]
        (f g : M → N), IsSmoothOpenEmbedding E f → IsSmoothOpenEmbedding E g →
        (∃ H : ℝ × M → N, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ H ∧
          (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = g x)) →
        ∃ G : ℝ × M → N, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G ∧
          (∀ x, G (0, x) = f x) ∧ (∀ x, G (1, x) = g x) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothOpenEmbedding E (fun x => G (t, x)) := by
  sorry

end OMA.S_mo_153046
