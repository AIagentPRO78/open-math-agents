import Mathlib

/-!
# Weaker version of the Borel lemma for vector-valued functions

Source: https://mathoverflow.net/questions/379467
Listed on the desk as https://lefttosolve.com/p/mo-379467

Borel's lemma for a Fréchet space `V` says:
(i) for every `(v_j)_{j ∈ ℕ} ∈ V^ℕ` there is a smooth `f : ℝ → V` with `f^{(j)}(0) = v_j`.
The source's weaker property is:
(ii) for every `(v_j)_{j ∈ ℕ} ∈ V^ℕ` there is an `f : ℝ → V` such that for every `N ∈ ℕ`,
`f(t) = ∑_{j=0}^N (t^j / j!) v_j + o(|t|^N)` (as `t → 0`).
The source asks: "Is there a space `V` such that (ii) holds but (i) doesn't?"

Which part is stated. `main` states this existence question as written: there is a real
Hausdorff locally convex space `V` for which (ii) holds and (i) fails.

Conventions.
- Spaces are real Hausdorff locally convex topological vector spaces (`AddCommGroup`,
  `Module ℝ`, `IsTopologicalAddGroup`, `ContinuousSMul ℝ`, `T2Space`, `LocallyConvexSpace ℝ`).
  The source's "a space `V`" is read in its stated context: Fréchet spaces and "general locally
  convex spaces".
- The derivative is Mathlib's `HasDerivAt`, which is defined for topological vector space
  codomains (the Fréchet-space setting of the source).
- Smoothness of `f` in (i) is expressed as the existence of a tower `F : ℕ → ℝ → V` with
  `F 0 = f` and `HasDerivAt (F n) (F (n+1) x) x` for all `n` and `x`. Then `F j` is the `j`-th
  derivative of `f`, and `f^{(j)}(0) = v_j` is `F j 0 = v j`.
- The remainder `o(|t|^N)` is the topological-vector-space version: the scaled remainder
  `(|t|^N)⁻¹ • R(t)` tends to `0` in `V` as `t → 0` with `t ≠ 0`. In `V` there is no norm, so
  this is the natural replacement.
- `t^j / j!` is taken in `ℝ`, with `j!` cast from `ℕ`.
-/

namespace OMA.S_mo_379467

open Filter Topology

/-- Borel's lemma (i) for `V`: for every sequence `v : ℕ → V` there is a smooth `f : ℝ → V`
with `f^{(j)}(0) = v j` for all `j`. Smoothness is encoded by a tower `F` of successive
derivatives, `F 0 = f` and `HasDerivAt (F n) (F (n+1) x) x`, and `F j 0` is `f^{(j)}(0)`. -/
def BorelLemma (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] : Prop :=
  ∀ v : ℕ → V, ∃ f : ℝ → V, ∃ F : ℕ → ℝ → V, F 0 = f ∧
    (∀ (n : ℕ) (x : ℝ), HasDerivAt (F n) (F (n + 1) x) x) ∧ ∀ j : ℕ, F j 0 = v j

/-- Weak Borel property (ii) for `V`: for every sequence `v : ℕ → V` there is a map
`f : ℝ → V` such that for every `N`, `f(t) - ∑_{j=0}^N (t^j / j!) v_j` is `o(|t|^N)` as
`t → 0`, in the sense that `(|t|^N)⁻¹ • (remainder)` tends to `0` along `t ≠ 0`. -/
def PeanoBorelLemma (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] : Prop :=
  ∀ v : ℕ → V, ∃ f : ℝ → V, ∀ N : ℕ,
    Tendsto
      (fun t : ℝ =>
        (|t| ^ N)⁻¹ • (f t - ∑ j ∈ Finset.range (N + 1), (t ^ j / (j.factorial : ℝ)) • v j))
      (𝓝[≠] (0 : ℝ)) (𝓝 0)

/-- Is there a real Hausdorff locally convex space `V` where the weak property (ii) holds
but Borel's lemma (i) fails? -/
theorem main :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : TopologicalSpace V)
      (_ : IsTopologicalAddGroup V) (_ : ContinuousSMul ℝ V) (_ : T2Space V)
      (_ : LocallyConvexSpace ℝ V),
      PeanoBorelLemma V ∧ ¬ BorelLemma V := by
  sorry

end OMA.S_mo_379467
