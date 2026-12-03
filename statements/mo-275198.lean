import Mathlib

/-!
# Diffeomorphisms of `ℝⁿ`: a product of at most two conjugates

Source: https://mathoverflow.net/questions/275198
Listed on the desk as https://lefttosolve.com/p/mo-275198

Let `G = Diff₀ᶜ(ℝⁿ)`, `n ≥ 1`, be the group of compactly supported diffeomorphisms of `ℝⁿ`
that are isotopic to the identity through compactly supported isotopies. The question: is there
an example of two nontrivial `f, g ∈ G` such that `f` cannot be expressed as a product of up to
two conjugates (in `G`) of `g` or `g⁻¹`?

Which part is stated. `main` states the question in its existential form, for each `n ≥ 1`:
there are nontrivial `f, g ∈ G` such that `f` is neither a `G`-conjugate of `g^{±1}`, nor a
product of two such conjugates. A proof answers the question yes. The source's background: for
nontrivial `f, g ∈ G` one is a product of at most six conjugates of the other, and the author
asks for an example where at least three conjugates are needed (two is easy).

Conventions.
- `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`; `∞` in `ContDiff` is the C^∞ class.
- A diffeomorphism of `ℝⁿ` is a bijection `ℝⁿ ≃ ℝⁿ` which is C^∞ together with its inverse.
- A compactly supported diffeomorphism is one that is the identity outside some compact set.
- A compactly supported isotopy from the identity to `f` is a family `F t` (`t ∈ [0,1]`) of
  diffeomorphisms, jointly C^∞ in `(t, x)` on `[0,1] × ℝⁿ`, with `F 0 = id`, `F 1 = f`, and a
  single compact set `K` outside of which every `F t` is the identity.
- The group law of `Equiv.Perm (ℝⁿ)` is composition, `(f * g) x = f (g x)`. A conjugate of
  `g^{±1}` in `G` is `h * g^e * h⁻¹` with `h ∈ G` and `e ∈ {1, -1}`.
- The quantifier over `n` is universal: the question is asked for every `n ≥ 1`.
-/

namespace OMA.S_mo_275198

open scoped ContDiff

/-- Euclidean space `ℝⁿ`. -/
abbrev Rn (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- `f` is a compactly supported diffeomorphism of `ℝⁿ`: `f` and `f⁻¹` are C^∞, and `f` is the
identity outside some compact set. -/
def IsCompactlySupportedDiffeo {n : ℕ} (f : Equiv.Perm (Rn n)) : Prop :=
  ContDiff ℝ ∞ (f : Rn n → Rn n) ∧ ContDiff ℝ ∞ (f.symm : Rn n → Rn n) ∧
    ∃ K : Set (Rn n), IsCompact K ∧ ∀ x, x ∉ K → f x = x

/-- `F` is a compactly supported isotopy from the identity to `f`: a family of diffeomorphisms
`F t`, `t ∈ [0,1]`, jointly C^∞ on `[0,1] × ℝⁿ`, all equal to the identity outside one compact set,
with `F 0 = id` and `F 1 = f`. -/
def IsCompactIsotopyToId {n : ℕ} (f : Equiv.Perm (Rn n)) : Prop :=
  ∃ F : ℝ → Rn n → Rn n,
    ContDiffOn ℝ ∞ (fun p : ℝ × Rn n => F p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ g : Rn n → Rn n,
        Function.LeftInverse g (F t) ∧ Function.RightInverse g (F t) ∧
        ContDiff ℝ ∞ (F t) ∧ ContDiff ℝ ∞ g) ∧
    (∃ K : Set (Rn n), IsCompact K ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∉ K → F t x = x) ∧
    F 0 = id ∧ F 1 = (f : Rn n → Rn n)

/-- The group `G = Diff₀ᶜ(ℝⁿ)` of compactly supported diffeomorphisms of `ℝⁿ` isotopic to the
identity through compactly supported isotopies. -/
def DiffZeroC (n : ℕ) : Set (Equiv.Perm (Rn n)) :=
  {f | IsCompactlySupportedDiffeo f ∧ IsCompactIsotopyToId f}

/-- The conjugates in `G` of `g` or `g⁻¹`: the elements `h * g^e * h⁻¹` with `h ∈ G` and
`e ∈ {1, -1}`. -/
def ConjOfPow {n : ℕ} (g : Equiv.Perm (Rn n)) : Set (Equiv.Perm (Rn n)) :=
  {x | ∃ h ∈ DiffZeroC n, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ x = h * g ^ e * h⁻¹}

/-- For every `n ≥ 1` there are nontrivial `f, g ∈ Diff₀ᶜ(ℝⁿ)` such that `f` is not a product of
up to two conjugates in `G` of `g` or `g⁻¹`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ f g : Equiv.Perm (Rn n),
    f ∈ DiffZeroC n ∧ g ∈ DiffZeroC n ∧ f ≠ 1 ∧ g ≠ 1 ∧
    ¬ (f ∈ ConjOfPow g ∨ ∃ c ∈ ConjOfPow g, ∃ d ∈ ConjOfPow g, f = c * d) := by
  sorry

end OMA.S_mo_275198
