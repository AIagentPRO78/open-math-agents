import Mathlib

/-!
# Do the mod 2 odd-exponent modular forms of level `N` split into residues mod 8?

Source: https://mathoverflow.net/questions/131653/does-this-space-of-mod-2-modular-forms-admit-a-z-8-degree-decomposition
Listed on the desk as https://lefttosolve.com/p/mo-131653

Quote (the problem as posed, MathOverflow question 131653, by Paul Monsky):
"Fix an odd N>0. Let M consist of all odd elements of Z/2[[x]] that are the mod 2 reductions of
elements of Z[[x]] arising as the Fourier expansions of modular forms for (Gamma_0)(N) ...
QUESTION: Do M_1, M_3, M_5 and M_7 span M?"

Which part is stated. The question as posed is universal in the odd level `N`: for EVERY odd
`N > 0`, the subspace `M` is spanned by its residue-class pieces `M_1, M_3, M_5, M_7`. `main`
states exactly this. The source's Remark 1 (the case `N = 1`) and the body's remark that
`M = M_1 + M_3 + M_5 + M_7` for `N = 11` are not part of the statement; the source itself leaves
the general case open.

Conventions.
- Modular forms for `Γ₀(N)` are Mathlib's `ModularForm (Gamma0 N) k` for an arbitrary integer
  weight `k`, holomorphic at all cusps (Mathlib's definition), with trivial character.
- The Fourier expansion is the `q`-expansion at the cusp `∞` in the parameter `x = q =
  exp(2πi τ)`, i.e. period `1`, which is a strict period of `Γ₀(N)`. Mathlib's `qExpansion 1 f`
  is this expansion as a power series over `ℂ`.
- "Arising as the Fourier expansion of a modular form with values in `Z[[x]]`": the expansion
  coefficients are integers, i.e. `qExpansion 1 f` is the image of some `a : PowerSeries ℤ`.
- "Mod 2 reduction" is the coefficientwise map `ℤ → ZMod 2`.
- "Odd" elements of `Z/2[[x]]` are read as power series all of whose exponents that occur are odd.
- `M_i` is the set of elements of `M` all of whose occurring exponents are congruent to `i`
  mod `8`.
- "`M_1, M_3, M_5, M_7` span `M`" is read as: every element of `M` is a finite `ZMod 2`-linear
  combination of elements of the four sets `M_1, M_3, M_5, M_7`.
-/

namespace OMA.S_mo_131653

open CongruenceSubgroup ModularForm UpperHalfPlane

/-- The integer `q`-expansions at infinity of modular forms for `Γ₀(N)` of any integer weight:
the power series `a ∈ ℤ[[x]]` such that some modular form `f` of weight `k` for `Γ₀(N)` has
`q`-expansion (in period `1`) equal to `a`. -/
def IntegralExpansions (N : ℕ) : Set (PowerSeries ℤ) :=
  {a | ∃ (k : ℤ) (f : ModularForm (Gamma0 N) k),
    ∀ n : ℕ, (qExpansion 1 f).coeff n = (a.coeff n : ℂ)}

/-- Coefficientwise reduction modulo `2`, from `ℤ[[x]]` to `(ZMod 2)[[x]]`. -/
noncomputable def mod2 (a : PowerSeries ℤ) : PowerSeries (ZMod 2) :=
  PowerSeries.map (Int.castRingHom (ZMod 2)) a

/-- `M` for the odd level `N`: all odd elements of `(ZMod 2)[[x]]` (only odd exponents occur)
that are mod 2 reductions of integral Fourier expansions of modular forms for `Γ₀(N)`. -/
def M (N : ℕ) : Set (PowerSeries (ZMod 2)) :=
  {g | (∀ n : ℕ, g.coeff n ≠ 0 → Odd n) ∧ ∃ a ∈ IntegralExpansions N, mod2 a = g}

/-- `M_i`, for `i ∈ {1, 3, 5, 7}`: the elements of `M` all of whose occurring exponents are
congruent to `i` modulo `8`. -/
def Mi (N i : ℕ) : Set (PowerSeries (ZMod 2)) :=
  {g | g ∈ M N ∧ ∀ n : ℕ, g.coeff n ≠ 0 → n % 8 = i}

/-- For every odd level `N > 0`, every element of `M` is a finite `ZMod 2`-linear combination of
elements of `M_1`, `M_3`, `M_5`, `M_7`, i.e. these four pieces span `M`. -/
theorem main :
    ∀ N : ℕ, Odd N → 0 < N →
      M N ⊆ (Submodule.span (ZMod 2)
        (Mi N 1 ∪ Mi N 3 ∪ Mi N 5 ∪ Mi N 7) : Set (PowerSeries (ZMod 2))) := by
  sorry

end OMA.S_mo_131653
