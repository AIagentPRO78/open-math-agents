import Mathlib

/-!
# Brody hyperbolic projective manifolds homeomorphic to `P × S²`

Source: https://mathoverflow.net/questions/372825
Listed on the desk as https://lefttosolve.com/p/mo-372825

Source sentence: "Let `M` be a Brody hyperbolic complex projective manifold with `π₁(M) = {0}`.
Can `M` be homeomorphic to `P × S²` where `P` is a manifold?"

Which part is stated. The question asks whether such an `M` exists, so `main` is the existence
statement: there exist a smooth complex projective manifold `M ⊆ ℙ^N(ℂ)` of some dimension `d`,
which is Brody hyperbolic, simply connected, and homeomorphic to `P × S²` for some topological
manifold `P`. A proof answers "yes"; a proof of the negation of `main` answers "no".

Conventions and encodings (Mathlib has no projective varieties, so they are written out).
- `ℙ^N(ℂ)` is `ProjSpace N`: the quotient of `ℂ^(N+1) \ {0}` by the scalars `ℂ^*`, with the
  quotient topology (this is the usual topology of projective space).
- A smooth complex projective manifold `M` of dimension `d` is the set of projective points
  `projZero F` cut out by finitely many homogeneous polynomials `F i` in `N+1` variables which
  generate a radical ideal, such that the affine cone `cone F` (zero set minus the origin) has
  Jacobian matrix of rank `N - d` at each of its points. For generators of a radical ideal the
  kernel of the Jacobian is the Zariski tangent space, so constant rank `N - d` on the cone is
  the Jacobian criterion: the zero set is smooth of pure dimension `d`. (Without radicality the
  rank condition says nothing: the squares of any generators have zero Jacobian on their zero
  set.) Every smooth connected projective variety has such a presentation (homogeneous
  generators of its homogeneous radical ideal).
- Brody hyperbolicity: there is no non-constant holomorphic map `ℂ → M`. A holomorphic map
  `ℂ → ℙ^N(ℂ)` lifts to a holomorphic map `g : ℂ → ℂ^(N+1) \ {0}` (since `ℂ` is simply
  connected), and it is constant iff `g z` and `g w` are proportional for all `z, w`. So
  `IsBrodyHyperbolic F` says every holomorphic lift `g : ℂ → cone F` is projectively constant.
- `π₁(M) = {0}` is `SimplyConnectedSpace` of `M` as a subspace of `ℙ^N(ℂ)`. This includes that
  `M` is nonempty and path connected, which is the usual convention for a projective manifold.
- A manifold `P` is a Hausdorff, second countable space locally modelled on `ℝ^n` for some `n`
  (no further restriction on `n`). `S²` is the unit sphere in `ℝ³`.
-/

namespace OMA.S_mo_372825

open MvPolynomial

/-- The projective space `ℙ^N(ℂ)`, as the quotient of `ℂ^(N+1) \ {0}` by `ℂ^*`, with the
quotient topology. -/
abbrev ProjSpace (N : ℕ) : Type :=
  Quotient (projectivizationSetoid ℂ (Fin (N + 1) → ℂ))

/-- The affine cone of `F`: the nonzero common zeros of the polynomials `F i` in `ℂ^(N+1)`. -/
def cone {N k : ℕ} (F : Fin k → MvPolynomial (Fin (N + 1)) ℂ) : Set (Fin (N + 1) → ℂ) :=
  {x | x ≠ 0 ∧ ∀ i, eval x (F i) = 0}

/-- The projective zero set of `F` in `ℙ^N(ℂ)`: the image of the common zeros of the `F i`
on `ℂ^(N+1) \ {0}`. -/
def projZero {N k : ℕ} (F : Fin k → MvPolynomial (Fin (N + 1)) ℂ) : Set (ProjSpace N) :=
  (fun x : {x : Fin (N + 1) → ℂ // x ≠ 0} => (Quotient.mk _ x : ProjSpace N)) ''
    {x | ∀ i, eval x.1 (F i) = 0}

/-- `F` presents a smooth complex projective variety of dimension `d` in `ℙ^N(ℂ)`: each `F i` is
homogeneous, the `F i` generate a radical ideal, and at every point of the cone the Jacobian matrix of `(F i)` has rank `N - d`
(written `rank + d = N` to avoid truncated subtraction). -/
def IsSmoothProjectiveVariety {N k : ℕ} (F : Fin k → MvPolynomial (Fin (N + 1)) ℂ) (d : ℕ) :
    Prop :=
  (∀ i, ∃ n, (F i).IsHomogeneous n) ∧ (Ideal.span (Set.range F)).IsRadical ∧
    ∀ x ∈ cone F,
      (Matrix.of fun (i : Fin k) (j : Fin (N + 1)) => eval x (pderiv j (F i))).rank + d = N

/-- Brody hyperbolicity of `cone F` (equivalently of `projZero F`): every holomorphic map
`g : ℂ → ℂ^(N+1)` with values in the cone is projectively constant, i.e. any two values are
proportional. -/
def IsBrodyHyperbolic {N k : ℕ} (F : Fin k → MvPolynomial (Fin (N + 1)) ℂ) : Prop :=
  ∀ g : ℂ → (Fin (N + 1) → ℂ), Differentiable ℂ g → (∀ z, g z ∈ cone F) →
    ∀ z w, ∃ c : ℂ, g z = c • g w

/-- Existence of a Brody hyperbolic, simply connected smooth complex projective manifold
homeomorphic to `P × S²` for some topological manifold `P`. -/
theorem main :
    ∃ (N k d : ℕ) (F : Fin k → MvPolynomial (Fin (N + 1)) ℂ),
      IsSmoothProjectiveVariety F d ∧ IsBrodyHyperbolic F ∧
        SimplyConnectedSpace (projZero F) ∧
        ∃ (P : Type) (_ : TopologicalSpace P) (n : ℕ),
          T2Space P ∧ SecondCountableTopology P ∧
            Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) P) ∧
            Nonempty (projZero F ≃ₜ (P × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  sorry

end OMA.S_mo_372825
