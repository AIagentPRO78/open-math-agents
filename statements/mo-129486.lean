import Mathlib

/-!
# Is there a better function (linear or even a projection)?

Source: https://mathoverflow.net/questions/129486
Listed on the desk as https://lefttosolve.com/p/mo-129486

Quote (the first general question of the post): "Does there exist a linear map
$\lambda : \mathbb R^B\rightarrow \mathbb R^A$ such that $\lambda\circ f: X\rightarrow \mathbb R^A$
has an essential value?"

Which part is stated. Only the first of the two general questions is stated: whether a linear
map `λ : ℝ^B → ℝ^A` exists making `λ ∘ f` have an essential value. The second question (a
coordinate projection onto an `n`-element `C ⊂ B`) and the special case with `X ⊆ ℝ^B`,
`dim X ≥ n` are not stated. The question is read in its universal form: for EVERY topological
space `X`, every continuous `f : X → ℝ^B` and every continuous `φ : ℝ^B → ℝ^A` such that
`φ ∘ f` has an essential value, there is a linear `λ : ℝ^B → ℝ^A` such that `λ ∘ f` has an
essential value.

Conventions.
- `A` and `B` are finite types with `|A| = n < m = |B|`, as in the post. The Euclidean space
  `ℝ^A` is `EuclideanSpace ℝ A`, with its ordinary Euclidean distance.
- `X` ranges over types with a topology (`Type`). Maps are continuous functions (`ContinuousMap`).
- Essential value (the post's DEFINITION): `y` is essential for `f` when there is `ε > 0` such
  that every continuous `g : X → ℝ^A` with uniform distance `sup_x dist (g x) (f x) < ε` takes
  the value `y`. The strict bound `sup < ε` is encoded as `∃ δ < ε` with `dist (g x) (f x) ≤ δ`
  for all `x`, which is equivalent.
- Linear maps are `→ₗ[ℝ]` (they are automatically continuous in finite dimension).
-/

namespace OMA.S_mo_129486

/-- `y` is an essential value of `f : X → ℝ^A`: for some `ε > 0`, every continuous
`g : X → ℝ^A` whose uniform distance from `f` is below `ε` takes the value `y`. -/
def IsEssential {X : Type} [TopologicalSpace X] {A : Type} [Fintype A]
    (f : X → EuclideanSpace ℝ A) (y : EuclideanSpace ℝ A) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ g : ContinuousMap X (EuclideanSpace ℝ A),
      (∃ δ : ℝ, δ < ε ∧ ∀ x, dist (g x) (f x) ≤ δ) → ∃ x, g x = y

/-- For finite sets `A`, `B` with `|A| < |B|`, and every topological space `X`, every continuous
`f : X → ℝ^B` and every continuous `φ : ℝ^B → ℝ^A` such that `φ ∘ f` has an essential value,
there is a linear map `λ : ℝ^B → ℝ^A` such that `λ ∘ f` has an essential value. -/
theorem main :
    ∀ (A B : Type) [Fintype A] [Fintype B], Fintype.card A < Fintype.card B →
      ∀ (X : Type) [TopologicalSpace X] (f : ContinuousMap X (EuclideanSpace ℝ B))
        (φ : ContinuousMap (EuclideanSpace ℝ B) (EuclideanSpace ℝ A)),
        (∃ y, IsEssential (fun x => φ (f x)) y) →
          ∃ L : EuclideanSpace ℝ B →ₗ[ℝ] EuclideanSpace ℝ A,
            ∃ y, IsEssential (fun x => L (f x)) y := by
  sorry

end OMA.S_mo_129486
