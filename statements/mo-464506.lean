import Mathlib

/-!
# Energy of harmonic maps from $\mathbb R^2$ to $S^2$ is quantized

Source: https://mathoverflow.net/questions/464506
(Question text from the source: "Assume that $U:\mathbb R^2\to S^2=\{y\in\mathbb R^3:|y|=1\}$
is a smooth solution of the equation $\Delta U+|\nabla U|^2U=0$ in $\mathbb R^2$ with
$\int_{\mathbb R^2}|\nabla U|^2\,dx<+\infty$. Prove that $\frac1{4\pi}\int_{\mathbb R^2}|\nabla U|^2\,dx
\in\mathbb N_{\geq0}$." The question cites formula (1.5) of Davila, Del Pino and Wei.)

The claim, in words: every smooth finite-energy solution of the sphere-valued equation
`ΔU + |∇U|² U = 0` on the whole plane has Dirichlet energy `∫ |∇U|²` equal to `4π` times a
natural number (zero included).

Which part is stated. The whole claim, exactly as the source poses it: for every smooth
`U : ℝ² → S²` solving the equation at every point of `ℝ²`, with finite Dirichlet energy, there
is a `N : ℕ` with `(1/(4π)) ∫ |∇U|² = N`. The source notes that the cited paper refers to a
proof using ideas from geometry and asks for an analytic proof; the statement does not fix a
method.

Conventions.
- `ℝ²` is `EuclideanSpace ℝ (Fin 2)` with its Lebesgue measure (`volume`); `dx` is that measure.
- `S²` is the unit sphere `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 3)`.
- `Δ` is Mathlib's `Laplacian.laplacian` for functions on inner product spaces (the instance
  in `Mathlib.Analysis.InnerProductSpace.Laplacian`): the sum of the second partial derivatives
  along an orthonormal basis, i.e. the standard Laplacian `∂₁² + ∂₂²`.
- `|∇U|²` is the squared Hilbert–Schmidt norm of the derivative, computed along the standard
  orthonormal basis `EuclideanSpace.single i 1` of `ℝ²`: `∑ i, ‖DU(x) eᵢ‖²`.
- "Smooth" is `ContDiff ℝ ⊤ U` (C^∞).
- "Finite energy" is `∫⁻ |∇U|² < ∞` (lower Lebesgue integral of the nonnegative density).
- `ℕ_{≥0}` is `ℕ`, so the conclusion is `∃ N : ℕ, ... = (N : ℝ)`.
-/

namespace OMA.S_mo_464506

open MeasureTheory

/-- The squared gradient `|∇U(x)|²` of `U : ℝ² → ℝ³`, the sum `∑ᵢ ‖DU(x) eᵢ‖²` over the
standard orthonormal basis `eᵢ` of `ℝ²`. -/
noncomputable def gradSq (U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, ‖fderiv ℝ U x (EuclideanSpace.single i 1)‖ ^ 2

/-- Sphere-valued smooth solutions of `ΔU + |∇U|² U = 0` on `ℝ²` with finite Dirichlet energy
have `(1/(4π)) ∫ |∇U|²` equal to a natural number. -/
theorem main :
    ∀ U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ (⊤ : ℕ∞) U →
      (∀ x, U x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      (∀ x, Laplacian.laplacian U x + gradSq U x • U x = 0) →
      (∫⁻ x, ENNReal.ofReal (gradSq U x) < ⊤) →
      ∃ N : ℕ, (1 / (4 * Real.pi)) * ∫ x, gradSq U x = (N : ℝ) := by
  sorry

end OMA.S_mo_464506
