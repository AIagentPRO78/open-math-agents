import Mathlib

/-!
# Quotients of fibrations by a symmetric group action

Source: https://mathoverflow.net/questions/455566
Listed on the desk as https://lefttosolve.com/p/mo-455566

Quoted question (the problem as posed): let `p : E → B` be a fibration where `E` and `B` are
path-connected, locally path-connected and compact manifolds, let `Σₙ` act on `E` (non-freely),
and let `f : E/Σₙ → B` be the induced map with `p = f ∘ q`, where `q : E → E/Σₙ` is the
quotient map. Can we say that `f` is a Serre fibration?

Which part is stated. The main question of the source is stated, in its affirmative form: for
every `n`, every choice of compact manifolds `E`, `B` (of any dimensions) with the stated
connectivity, every action of `Σₙ` on `E` by continuous maps, every (Hurewicz) fibration
`p : E → B`, and every induced map `f` with `f ∘ q = p`, the map `f` is a Serre fibration.
A proof answers the question yes; a counterexample answers it no. The source's secondary
question (whether cubes in `E/Σₙ` lift to cubes `I^{m_k}` in `E` with `m_k ≤ k`) is a
suggested proof strategy and is not stated.

Conventions.
- "Fibration" in the hypothesis is a Hurewicz fibration (homotopy lifting property for all
  spaces), as opposed to the "Serre fibration" asked for in the conclusion. The source says it
  is a more specific version of https://math.stackexchange.com/questions/4776877, which takes
  `p` to be a Hurewicz fibration. The test spaces range over `Type`; this loses nothing, since
  lifting for the single space `{(e, ω) ∈ E × C(I, B) | p e = ω 0}` (which lies in `Type`)
  already gives a lifting function and hence lifting for all spaces.
- A Serre fibration is defined by the homotopy lifting property for the cubes `I^k`, `k ≥ 0`
  (lifts of `I^k × I` against `I^k × {0}`). Both notions include continuity of the map.
  Mathlib contains neither notion as a definition.
- `I = unitInterval`, `I^k = Fin k → I` with the product topology.
- Manifolds are topological manifolds without boundary: Hausdorff, compact, and charted by
  `ℝ^d` with `d` fixed per space (for a connected manifold the dimension is constant anyway).
  Path-connectedness and local path-connectedness are stated as hypotheses, as in the source,
  although they follow from being a connected manifold. Neither smoothness of the manifolds nor
  of the action is assumed, as the source assumes none.
- `Σₙ` is `Equiv.Perm (Fin n)`, acting by continuous maps. "Non-freely" is read as "not
  necessarily freely" (the linked question says the claim is known for free actions; indeed
  `q` is then a covering map and the claim is immediate), so all actions are allowed.
- The quotient `E/Σₙ` is `Quotient` of the orbit relation, with the quotient topology, and
  `q` is `Quotient.mk`. The induced map `f` is any function with `f (q x) = p x` for all `x`;
  it is unique because `q` is surjective, and its continuity is part of the conclusion.
-/

namespace OMA.S_mo_455566

open scoped unitInterval

/-- `p : E → B` is a Hurewicz fibration: `p` is continuous, and for every space `X`, a homotopy
`F : X × I → B` together with a lift `G : X → E` of its initial stage `F(-, 0)` extends to a
lift `H : X × I → E` of `F` with `H(-, 0) = G`. -/
def IsHurewiczFibration {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] (p : E → B) :
    Prop :=
  Continuous p ∧
    ∀ (X : Type) [TopologicalSpace X] (F : C(X × I, B)) (G : C(X, E)),
      (∀ x : X, p (G x) = F (x, 0)) →
      ∃ H : C(X × I, E), (∀ y : X × I, p (H y) = F y) ∧ (∀ x : X, H (x, 0) = G x)

/-- `p : E → B` is a Serre fibration: `p` is continuous, and for every `k` and every cube
`I^k`, a homotopy `F : I^k × I → B` together with a lift `G : I^k → E` of its initial stage
`F(-, 0)` extends to a lift `H : I^k × I → E` of `F` with `H(-, 0) = G`. -/
def IsSerreFibration {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] (p : E → B) : Prop :=
  Continuous p ∧
    ∀ (k : ℕ) (F : C((Fin k → I) × I, B)) (G : C(Fin k → I, E)),
      (∀ x : Fin k → I, p (G x) = F (x, 0)) →
      ∃ H : C((Fin k → I) × I, E),
        (∀ y : (Fin k → I) × I, p (H y) = F y) ∧ (∀ x : Fin k → I, H (x, 0) = G x)

/-- For every `n`, every pair of compact, Hausdorff, path-connected, locally path-connected
manifolds `E` and `B` (charted by `ℝ^dE` and `ℝ^dB`), every action of `Σₙ` on `E` by continuous
maps, every Hurewicz fibration `p : E → B`, and every induced map `f : E/Σₙ → B` with
`p = f ∘ q`, the map `f` is a Serre fibration. -/
theorem main :
    ∀ (n dE dB : ℕ) (E B : Type)
      [TopologicalSpace E] [T2Space E] [CompactSpace E] [PathConnectedSpace E]
      [LocallyPathConnectedSpace E] [ChartedSpace (EuclideanSpace ℝ (Fin dE)) E]
      [TopologicalSpace B] [T2Space B] [CompactSpace B] [PathConnectedSpace B]
      [LocallyPathConnectedSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin dB)) B]
      [MulAction (Equiv.Perm (Fin n)) E],
      (∀ g : Equiv.Perm (Fin n), Continuous fun x : E => g • x) →
      ∀ p : E → B, IsHurewiczFibration p →
      ∀ f : Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) E) → B,
        (∀ x : E, f (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) E) x) = p x) →
        IsSerreFibration f := by
  sorry

end OMA.S_mo_455566
