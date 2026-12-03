import Mathlib

/-!
# Volume preserving conjugacy in Hartman-Grobman theorem

Source: https://mathoverflow.net/questions/231510 (MathOverflow, posed by Vincent H; question text CC BY-SA)

The source states (the full question text; the question has no answers or comments):

> According to Hartman-Grobman theorem, a $C^1$ germ of diffeomorphism $f$ on $\mathbb{R}^n$ at a fixed
> point $x$ whose differential $Df(x)$ is hyperbolic is always $C^0$-conjugated to its differential, that is
> there exists a germ of homeomorphism $h$ such that $h\circ f\circ h^{-1}=Df(x)$.
> Here is my question: If we assume that $f$ preserves (standard) volume, can one find a conjugating map
> $h$ which preserves volume?

What is stated: for every n, every germ at a fixed point x of a C^1 diffeomorphism f of R^n that preserves
Lebesgue volume, and whose differential Df(x) is hyperbolic, there is a germ of homeomorphism h at x, with
h(x) = 0, that conjugates f to Df(x) (h ∘ f = Df(x) ∘ h near x, equivalently h ∘ f ∘ h⁻¹ = Df(x) as germs
at 0), and that preserves Lebesgue volume. The question "can one find ...?" is read as the universal
existence claim `main` below; the Hartman-Grobman part (existence of a conjugacy that is not required to
preserve volume) is the hypothesis background and is not restated.

Conventions:
* R^n is `Fin n → ℝ` with its standard volume `MeasureTheory.volume` (Lebesgue measure). `n` ranges over
  all naturals, as the source does not restrict it.
* A germ is represented by an open neighbourhood `U` of x on which the map is defined; the statements
  are invariant under shrinking U, so they depend only on the germ.
  "C^1 diffeomorphism germ" means: on an open neighbourhood U of x, f is C^1 and injective, its image
  is open, and it has a C^1 left inverse g on the image (then g is the inverse of f on U).
* "f preserves (standard) volume" means: for every measurable B ⊆ U, the Lebesgue measure of f(B) equals
  that of B (f is a volume-preserving diffeomorphism of U onto f(U)).
* "Df(x) is hyperbolic" means no complex eigenvalue of Df(x) has modulus 1, i.e. every complex root of the
  characteristic polynomial of the matrix of Df(x) has norm different from 1.
* "germ of homeomorphism h" at x: there is a neighbourhood U of x on which h is continuous and injective,
  with h(U) a neighbourhood of 0 and with a continuous inverse on h(U) (a left inverse g of h on U that is
  continuous on h(U)).
  The identity h ∘ f ∘ h⁻¹ = Df(x) as germs (x ↦ 0) is stated as: `∀ᶠ z in 𝓝 x, h (f z) = Df(x) (h z)`,
  and forces h(x) = 0, which is included explicitly.
* "h preserves volume" means: for every measurable B ⊆ U, the Lebesgue measure of h(B) equals that of B.
  Since volume on sets is an outer measure, no measurability of the images is needed.
-/

open Filter Topology MeasureTheory

namespace OMA.S_mo_231510

/-- `f` is a volume-preserving C^1 diffeomorphism germ at `x`: on an open neighbourhood `U` of `x`,
`f` is C^1 and injective with open image, has a C^1 left inverse `g` on `f '' U`, and preserves Lebesgue
measure on measurable subsets of `U`. -/
def IsVolPreservingC1DiffeoGermAt {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Prop :=
  ∃ U : Set (Fin n → ℝ), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 1 f U ∧ Set.InjOn f U ∧ IsOpen (f '' U) ∧
    (∃ g : (Fin n → ℝ) → (Fin n → ℝ), ContDiffOn ℝ 1 g (f '' U) ∧ Set.LeftInvOn g f U) ∧
    ∀ B : Set (Fin n → ℝ), B ⊆ U → MeasurableSet B → volume (f '' B) = volume B

/-- A linear map of `ℝ^n` is hyperbolic if no complex eigenvalue has modulus `1`: every complex root of
the characteristic polynomial of its matrix has norm different from `1`. -/
def IsHyperbolicLinearMap {n : ℕ} (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : Prop :=
  ∀ z ∈ (Matrix.charpoly (LinearMap.toMatrix' (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))).aroots ℂ,
    ‖z‖ ≠ 1

theorem main :
    ∀ (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ),
      IsVolPreservingC1DiffeoGermAt f x → f x = x → IsHyperbolicLinearMap (fderiv ℝ f x) →
        ∃ (U : Set (Fin n → ℝ)) (h : (Fin n → ℝ) → (Fin n → ℝ)),
          U ∈ 𝓝 x ∧ ContinuousOn h U ∧ Set.InjOn h U ∧ h '' U ∈ 𝓝 (0 : Fin n → ℝ) ∧
          h x = 0 ∧
          (∃ g : (Fin n → ℝ) → (Fin n → ℝ), ContinuousOn g (h '' U) ∧ Set.LeftInvOn g h U) ∧
          (∀ᶠ z in 𝓝 x, h (f z) = fderiv ℝ f x (h z)) ∧
          ∀ B : Set (Fin n → ℝ), B ⊆ U → MeasurableSet B → volume (h '' B) = volume B := by
  sorry

end OMA.S_mo_231510
