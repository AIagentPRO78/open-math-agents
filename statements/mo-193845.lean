import Mathlib

/-!
# Embedding of two-dimensional CW complexes which induces a zero homomorphism on second homotopy groups

Source: https://mathoverflow.net/questions/193845 (question by Samarkand, asked 2015-01-13; the
question text is CC BY-SA, see the page). Listed on the desk as https://lefttosolve.com/p/mo-193845

The source asks: how to find three two-dimensional CW complexes `K₁, K₂, K₃` with non-trivial `π₂`
and injective embeddings `f : K₁ → K₂`, `g : K₂ → K₃` such that the induced homomorphisms `f_*`
and `g_*` on `π₂` are trivial. The source notes that one embedding is easy (`K₁ = ℝP²`,
`K₂ = ℝP² ∪ C`, with `C` a 2-cell killing `π₁`, so that `f_* = 0` by Hurewicz since `H₂(ℝP²) = 0`),
and asks for the chain with two embeddings. The only answer on the page (score -1) proposes
`K₂ = ℝP² ∪ C ∪ ℝP²`, `K₃ = ℝP² ∪ C ∪ ℝP² ∪ C`; the comments under it explain why it fails
(an embedding of 2-complexes is injective on `H₂`, and `π₂(ℝP² ∪ C) → π₂(K₃)` is non-zero), so the
question is not settled there.

Which part is stated. `main` states the existence of such a chain `K₁ → K₂ → K₃` exactly as the
question asks it: three two-dimensional CW complexes, each with non-trivial `π₂`, and two injective
embeddings whose induced maps on `π₂` are both trivial. The source does not ask for a specific
chain, so `main` is the existence statement with no further constraint on the complexes.

Conventions.
- A two-dimensional CW complex is a Hausdorff space carrying a classical CW structure (Mathlib's
  `CWComplex` on the whole space; Mathlib's class does not include the Hausdorff axiom of
  Whitehead's definition, so `T2Space` is added) with no cells of dimension `n > 2`. Since `π₂` is
  non-trivial, such a complex has 2-cells, so "dimension at most 2" and "dimension exactly 2" give
  the same class here. Finiteness is not required, as the source does not ask for it.
- The source writes `π₂` without a basepoint, which presupposes connected complexes (as in its
  example `ℝP² ⊂ ℝP² ∪ C`), so each `Kᵢ` is required to be path-connected (for CW complexes this
  is the same as connected). Then all conditions below are independent of the basepoint.
- `π₂(X, x)` is the quotient of the based 2-spheres `Ω^(Fin 2) X x` (continuous maps `I² → X`
  sending the boundary of `I²` to `x`) by homotopy relative to the boundary. This is Mathlib's
  `π_ 2 X x`, written here through `GenLoop` and `GenLoop.Homotopic`.
- `π₂` is non-trivial at `x` if some based 2-sphere is not null-homotopic relative to the boundary.
- The induced homomorphism `f_* : π₂(K₁, x) → π₂(K₂, f x)` sends `[γ]` to `[f ∘ γ]`. It is trivial
  when every `f ∘ γ` is null-homotopic relative to the boundary. The condition is imposed for every
  basepoint `x` (for path-connected complexes this is equivalent to one basepoint).
- An injective embedding is a map that is injective and a homeomorphism onto its image
  (`Function.Injective` together with `Topology.IsEmbedding`, as the source words it). Inclusions
  of subcomplexes, as in the source's example, are such embeddings.
-/

namespace OMA.S_mo_193845

open scoped Topology.Homotopy

/-- `X` is a two-dimensional CW complex: a Hausdorff space carrying a classical CW structure
(Mathlib's `CWComplex` on the whole space) with no cells of dimension `n > 2`. -/
def IsTwoDimCW (X : Type) [TopologicalSpace X] : Prop :=
  T2Space X ∧ ∃ C : Topology.CWComplex (Set.univ : Set X),
    ∀ n : ℕ, 2 < n → IsEmpty (@Topology.CWComplex.cell X _ Set.univ C n)

/-- The map on based generalized loops induced by a continuous map `f`: a loop `γ : I^N → X`
with boundary sent to `x` is sent to the composite `f ∘ γ`, a loop based at `f x`. -/
def mapLoop {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {N : Type} {x : X}
    (f : C(X, Y)) (γ : Ω^ N X x) : Ω^ N Y (f x) :=
  ⟨f.comp γ.1, fun y hy => by
    have h : γ.1 y = x := γ.2 y hy
    simp [h]⟩

/-- Non-trivial second homotopy group at the basepoint `x`: some based 2-sphere is not
null-homotopic relative to the boundary. -/
def PiTwoNontrivialAt {X : Type} [TopologicalSpace X] (x : X) : Prop :=
  ∃ γ : Ω^ (Fin 2) X x, ¬ GenLoop.Homotopic γ GenLoop.const

/-- The homomorphism `π₂(X, x) → π₂(Y, f x)` induced by `f` is trivial, for every basepoint `x`:
every based 2-sphere `γ` is sent to a `f ∘ γ` that is null-homotopic relative to the boundary. -/
def InducedPiTwoTrivial {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Prop :=
  ∀ (x : X) (γ : Ω^ (Fin 2) X x),
    GenLoop.Homotopic (mapLoop f γ) (GenLoop.const : Ω^ (Fin 2) Y (f x))

/-- There are three connected two-dimensional CW complexes `K₁, K₂, K₃`, each with non-trivial
`π₂`, and injective embeddings `f : K₁ → K₂`, `g : K₂ → K₃` such that the induced homomorphisms
on `π₂` are trivial. -/
theorem main :
    ∃ (K₁ : Type) (_ : TopologicalSpace K₁) (K₂ : Type) (_ : TopologicalSpace K₂)
      (K₃ : Type) (_ : TopologicalSpace K₃),
      IsTwoDimCW K₁ ∧ IsTwoDimCW K₂ ∧ IsTwoDimCW K₃ ∧
      PathConnectedSpace K₁ ∧ PathConnectedSpace K₂ ∧ PathConnectedSpace K₃ ∧
      (∃ x : K₁, PiTwoNontrivialAt x) ∧ (∃ x : K₂, PiTwoNontrivialAt x) ∧
      (∃ x : K₃, PiTwoNontrivialAt x) ∧
      (∃ f : C(K₁, K₂), Function.Injective f ∧ Topology.IsEmbedding f ∧ InducedPiTwoTrivial f) ∧
      (∃ g : C(K₂, K₃), Function.Injective g ∧ Topology.IsEmbedding g ∧ InducedPiTwoTrivial g) := by
  sorry

end OMA.S_mo_193845
