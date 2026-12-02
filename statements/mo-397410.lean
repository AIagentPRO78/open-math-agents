import Mathlib

/-!
# Embedding of `S² × ℝ²` with vanishing images of homotopy groups, inside a copy of `ℝ⁴`

Source: https://mathoverflow.net/questions/397410
Listed on the desk as https://lefttosolve.com/p/mo-397410

The question (MathOverflow 397410, title "Embedding with vanishing images of homotopy groups")
reads, quoted exactly:

  Let $f$ be a locally flat embedding from $S^2 \times \mathbb R^2$ to $S^2 \times \mathbb R^2$
  such that $f_*(\pi_k(S^2 \times \mathbb R^2))=0$ for any $k \ge 2$.

  Can we find a domain $U$ that contains the image of $f$ such that $U$ is homeomorphic to
  $\mathbb R^4$?

The only comment (score 3) says that if `f_*` vanishes on `π_2` then `f` is nullhomotopic. It
does not answer the question, and there are no answers. So the statement is the question itself.

Which part is stated. `main` states the question exactly, with the universal reading of
"let f be ... Can we find U": for EVERY locally flat embedding `f` of `S² × ℝ²` into itself with
`f_*` zero on all `π_k`, `k ≥ 2`, there is a domain `U` containing the image of `f` and
homeomorphic to `ℝ⁴`. A proof answers the question yes; a counterexample `f` (no such `U`)
answers it no.

Conventions.
- `S²` is the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` (as a subtype) and
  `ℝ²` is `Fin 2 → ℝ` with the product (= Euclidean) topology. The space is `X := S² × ℝ²`.
- Locally flat embedding: both spaces are 4-dimensional, so a locally flat embedding is one
  where every point has a neighbourhood carried by `f` homeomorphically onto an open subset of
  the target. This is exactly an open embedding, so `f` is a continuous map `X → X` with
  `IsOpenEmbedding`. (Invariance of domain makes every topological embedding of `X` into `X`
  open, so this is the literal notion.)
- `π_k` at a basepoint is Mathlib's generalized loops `GenLoop (Fin k) X x` (continuous maps
  `I^k → X` sending the boundary of the cube to `x`) modulo homotopy rel boundary, which is
  `GenLoop.Homotopic`. The basepoint is `basept := (north pole, 0)`. Since `X` is path connected,
  the choice of basepoint does not change whether `f_*` vanishes on all `π_k`.
- `f_*` is induced by composition: a loop `p` at `basept` maps to `f ∘ p`, a loop at `f basept`
  (`compLoop`). So `f_*(π_k) = 0` says that for every `p` the loop `f ∘ p` is homotopic rel
  boundary to the constant loop at `f basept`.
- `U` is a domain, i.e. an open set in `X`; `U ≃ₜ (Fin 4 → ℝ)` (product topology, which is the
  usual `ℝ⁴`). Any such `U` is automatically connected.
-/

namespace OMA.S_mo_397410

open Topology.Homotopy

/-- The unit 2-sphere in `ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The space `S² × ℝ²`. -/
abbrev X : Type := S2 × (Fin 2 → ℝ)

/-- The basepoint `(north pole, 0)` of `S² × ℝ²`. -/
noncomputable def basept : X := (⟨EuclideanSpace.single 0 1, by simp⟩, fun _ => 0)

/-- The map on generalized loops induced by a continuous map `g`: `p ↦ g ∘ p`. -/
def compLoop {N : Type} {x : X} (g : C(X, X)) (p : GenLoop N X x) : GenLoop N X (g x) :=
  ⟨g.comp p.1, fun y hy => by simp [p.2 y hy]⟩

/-- Main statement. For every locally flat (= open) embedding `f` of `S² × ℝ²` into itself
such that `f_*` kills `π_k(S² × ℝ², basept)` for every `k ≥ 2`, there is an open set `U`
containing the image of `f` that is homeomorphic to `ℝ⁴`. -/
theorem main :
    ∀ f : C(X, X), Topology.IsOpenEmbedding f →
      (∀ k : ℕ, 2 ≤ k → ∀ p : GenLoop (Fin k) X basept,
        GenLoop.Homotopic (compLoop f p) GenLoop.const) →
      ∃ U : Set X, IsOpen U ∧ Set.range (⇑f) ⊆ U ∧ Nonempty (↥U ≃ₜ (Fin 4 → ℝ)) := by
  sorry

end OMA.S_mo_397410
