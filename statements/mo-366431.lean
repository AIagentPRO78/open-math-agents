import Mathlib

/-!
# Is a homotopy sphere with maximal Morse perfection diffeomorphic to a standard sphere? (MathOverflow 366431)

Source: https://mathoverflow.net/questions/366431
Listed on the desk as https://lefttosolve.com/p/mo-366431

Which part is stated. The source defines the Morse perfection of a closed manifold `Σⁿ` as the
largest `k` for which a smooth `p : Sᵏ × Σⁿ → ℝ` exists with (i) for every `x ∈ Sᵏ` the restriction
`p(x, ·)` is a Morse function with exactly two critical points, and (ii) `p(-x, ·) = -p(x, ·)`.
It notes that the perfection of a homotopy sphere is at most its dimension (Borsuk-Ulam), and asks
whether a homotopy sphere whose perfection equals its dimension is diffeomorphic to the standard
sphere. `main` states exactly this question: for every `n`, every homotopy `n`-sphere `Σ` whose
Morse perfection is `n` is diffeomorphic to the standard sphere `Sⁿ`. The statement is the open
question itself, not an answer; the body of `main` is left as `sorry`.

Conventions.
* A homotopy `n`-sphere is a compact Hausdorff smooth `n`-manifold `Σ` (charted over `ℝⁿ`, smooth
  transition maps) that is homotopy equivalent to the standard sphere `Sⁿ`.
* The standard sphere `Sᵏ` is the unit sphere in `ℝ^(k+1)` with Mathlib's smooth structure.
* A point `c` is a critical point of `f : Σ → ℝ` if the derivative of `f` read in the chart at `c`
  vanishes at `c`; `f` is Morse if at every critical point `c` the Hessian (second derivative read
  in the chart at `c`) is a nondegenerate bilinear form. For smooth `f` both notions are independent
  of the chart used at a critical point. "Two critical points" means there are two distinct
  critical points and no others.
* "Largest integer `k`" is encoded as `IsGreatest {k | …} n`, so no junk value of `sSup` is used.
* Smoothness of `p` is smoothness as a map from the product manifold `Sᵏ × Σ`.
* `Diffeomorph` is a smooth (`∞`) diffeomorphism of manifolds.
-/

namespace OMA.S_mo_366431

open scoped Manifold ContDiff

/-- The standard sphere `Sᵏ` as the unit sphere in `ℝ^(k+1)`. -/
abbrev StdSphere (k : ℕ) : Type :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)

/-- `c` is a critical point of `f`: the derivative of `f` in the chart at `c` vanishes there. -/
def IsCriticalPt (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (f : M → ℝ) (c : M) : Prop :=
  fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) c).symm)
    (chartAt (EuclideanSpace ℝ (Fin n)) c c) = 0

/-- The critical point `c` of `f` is nondegenerate: in the chart at `c`, the Hessian is
nondegenerate, i.e. every `v ≠ 0` pairs nontrivially with some `w`. -/
def IsNondegCritPt (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (f : M → ℝ) (c : M) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin n),
    (∀ w : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) c).symm))
        (chartAt (EuclideanSpace ℝ (Fin n)) c c) v w = 0) → v = 0

/-- `f` is a Morse function on `M` with exactly two critical points: every critical point is
nondegenerate, and there are two distinct critical points, which are all the critical points. -/
def IsMorseTwoCritPts (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (f : M → ℝ) : Prop :=
  (∀ c : M, IsCriticalPt n M f c → IsNondegCritPt n M f c) ∧
    ∃ a b : M, a ≠ b ∧ IsCriticalPt n M f a ∧ IsCriticalPt n M f b ∧
      ∀ c : M, IsCriticalPt n M f c → c = a ∨ c = b

/-- `k` is admissible for the Morse perfection of `M`: there is a smooth `p : Sᵏ × M → ℝ` such
that each `p(x, ·)` is a Morse function with exactly two critical points, and `p(-x, ·) = -p(x, ·)`. -/
def PerfectionAdmissible (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (k : ℕ) : Prop :=
  ∃ p : StdSphere k × M → ℝ,
    ContMDiff ((𝓡 k).prod (𝓡 n)) (𝓘(ℝ, ℝ)) ∞ p ∧
    (∀ x : StdSphere k, IsMorseTwoCritPts n M (fun c => p (x, c))) ∧
    (∀ x y : StdSphere k, (y : EuclideanSpace ℝ (Fin (k + 1))) = -(x : EuclideanSpace ℝ (Fin (k + 1))) →
      ∀ c : M, p (y, c) = -p (x, c))

/-- `Σ` is a homotopy `n`-sphere: compact, Hausdorff, and homotopy equivalent to `Sⁿ`. -/
def IsHomotopySphere (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Prop :=
  CompactSpace M ∧ T2Space M ∧ Nonempty (ContinuousMap.HomotopyEquiv M (StdSphere n))

/-- Is a homotopy `n`-sphere `Σ` whose Morse perfection equals `n` diffeomorphic to `Sⁿ`? -/
theorem main : ∀ (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
    IsHomotopySphere n M → IsGreatest {k : ℕ | PerfectionAdmissible n M k} n →
    Nonempty (Diffeomorph (𝓡 n) (𝓡 n) M (StdSphere n) ∞) := by
  sorry

end OMA.S_mo_366431
