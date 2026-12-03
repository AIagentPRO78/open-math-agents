import Mathlib

/-!
# All complex surfaces embed into a common complex manifold

Source: https://mathoverflow.net/questions/372786
Listed on the desk as https://lefttosolve.com/p/mo-372786

Which part is stated. The question asks whether there is a closed complex manifold into which
every closed complex surface embeds. `main` states exactly this existence question. "Closed"
means compact without boundary; all manifolds are Hausdorff. "Complex surface" means complex
dimension 2. "Embeds" means a holomorphic embedding: a holomorphic map that is a topological
embedding and whose complex differential is injective at every point.

Conventions.
- The target manifold may have any complex dimension `n : ℕ`; the statement asks for the
  existence of some `n` and some `M`.
- A complex manifold is a topological space with a `ChartedSpace` modeled on `ℂⁿ`
  (`EuclideanSpace ℂ (Fin n)`) and `IsManifold` for the standard model `𝓘(ℂ, _)` at smoothness
  `⊤` (which is `ω`, analytic). Over `ℂ`, analytic transition maps are exactly holomorphic
  transition maps, so this is a holomorphic atlas.
- Holomorphicity of a map is `MDifferentiable` for the complex standard models.
- The surfaces range over all types in universe `0`, as is standard for manifolds.
- Neither `S` nor `M` is required to be connected. This does not change the existence question:
  if a compact `M` receives every connected closed surface, then `M × ℙ¹` receives every closed
  surface (send the finitely many components to distinct fibres), and a compact `M` with
  several components can be replaced by the product of its components.
-/

namespace OMA.S_mo_372786

open Manifold

/-- `M` is a closed complex manifold of complex dimension `n`: a compact Hausdorff space with
a holomorphic atlas modeled on `ℂⁿ`. -/
def IsClosedComplexManifold (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M] : Prop :=
  T2Space M ∧ CompactSpace M ∧ IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ⊤ M

/-- `f : S → M` is a holomorphic embedding of a complex `m`-dimensional manifold `S` into a
complex `n`-dimensional manifold `M`: `f` is holomorphic, is a topological embedding, and its
complex differential is injective at every point. -/
def IsHolomorphicEmbedding (m n : ℕ) {S M : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℂ (Fin m)) S] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M] (f : S → M) : Prop :=
  MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) f ∧
    Topology.IsEmbedding f ∧
    ∀ x : S, Function.Injective (mfderiv 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) f x)

/-- There is a closed complex manifold `M` (of some complex dimension `n`) such that every
closed complex surface `S` (complex dimension `2`) admits a holomorphic embedding into `M`. -/
theorem main :
    ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℂ (Fin n)) M),
      IsClosedComplexManifold n M ∧
      ∀ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℂ (Fin 2)) S),
        IsClosedComplexManifold 2 S → ∃ f : S → M, IsHolomorphicEmbedding 2 n f := by
  sorry

end OMA.S_mo_372786
