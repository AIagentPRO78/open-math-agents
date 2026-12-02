import Mathlib

/-!
# Is there an integral simple fusion ring rank<6, FPdim>60 and Frobenius type?

Source: https://mathoverflow.net/questions/243741 (posed by Sebastien Palcoux, 2016)
Listed on the desk as https://lefttosolve.com/p/mo-243741

The source's question, verbatim in substance: "Is there an integral simple fusion ring of
rank `≤ 5`, FPdim `> 60` and Frobenius type?" The source notes that the only integral simple
fusion ring of Frobenius type with rank `≤ 5` and FPdim `< 1000000` (other than the cyclic
fusion rings `𝒢_p`, which have FPdim `p ≤ 5` here) is the Grothendieck ring of `A_5`, of rank 5
and FPdim 60. So the question asks for a witness beyond `A_5`.

Which part is stated. The question is an existence question with no conjectured answer, so
`main` states the existence claim itself: there is a finite fusion ring of rank at most 5 which
is integral, simple, of Frobenius type, and has FPdim strictly greater than 60. A proof gives a
positive answer; a proof of the negation (every such ring has FPdim at most 60, or is not
simple, integral or of Frobenius type) gives a negative answer.

Conventions and reading.
- A fusion ring with a distinguished basis `B = {h_1, …, h_r}` is encoded by `r : ℕ`, the
  index `u : Fin r` of the unit `h_1`, the structure constants `N i j k = n_{ij}^k ∈ ℕ`
  (so `h_i · h_j = ∑_k N i j k · h_k`), and the involution `dual : Fin r → Fin r`, `i ↦ i*`.
- Fusion ring axioms (`IsFusionRing`): neutrality `n_{1i}^j = n_{i1}^j = δ_{ij}`; `dual` is an
  involution with `n_{i* j}^1 = δ_{ij}`; Frobenius–Perron reciprocity
  `n_{ij}^k = n_{i* k}^j = n_{k j*}^i`; associativity
  `∑_s n_{ij}^s n_{sk}^t = ∑_s n_{jk}^s n_{is}^t`.
- The Frobenius–Perron dimension function `d : B → ℝ` (`IsFPDimension`) is the restriction to
  the basis of the unique `*`-homomorphism `ℂB → ℂ` with `d(B) ⊂ (0, ∞)`. Being a unital
  multiplicative character with positive values (`d(h_i) d(h_j) = ∑_k n_{ij}^k d(h_k)`) and
  `d(h_{i*}) = d(h_i)` (which is the `*`-compatibility, since the values are real) is exactly
  this `*`-homomorphism. The Frobenius–Perron theorem gives its existence and uniqueness, so
  quantifying `∃ d` over this predicate is the source's `d`.
- Integral: every `d(h_i)` is an integer.
- FPdim: `∑_i d(h_i)^2`.
- Frobenius type: for every `i`, `FPdim / d(h_i)` is an algebraic integer over `ℤ`
  (`IsIntegral ℤ`), computed in `ℝ`.
- Fusion subring: `S ⊆ B` with `h_1 ∈ S` (the subring `ℤS` contains the unit), closed under
  multiplication (`n_{ij}^k ≠ 0` with `i, j ∈ S` forces `k ∈ S`) and under duality. Simple:
  `r > 1` and every fusion subring `ℤS` has `S = {h_1}` or `S = B`. Requiring the unit in `S` is
  forced by the intended reading (otherwise `S = ∅` would refute simplicity of every ring).
  For a nonempty `S ⊆ B` closed under multiplication, containing `h_1` and closure under duality
  are automatic (a Frobenius–Perron argument with `d`), so these two conditions do not change
  which subsets count as fusion subrings.
- Rank `r` is the cardinality of `B`; the basis is encoded as `Fin r`, of cardinality `r`, so
  `rank ≤ 5` is `r ≤ 5`.
  (`rank < 6` in the title is the same condition.)
- The cyclic fusion rings `𝒢_p` need no special case: they have FPdim `p`, so they cannot satisfy
  `FPdim > 60` with rank at most 5.
-/

namespace OMA.S_mo_243741

/-- `N` with the unit `u` and involution `dual` is a fusion ring on the basis `Fin r`:
neutrality, the duality axiom, Frobenius–Perron reciprocity and associativity. -/
def IsFusionRing {r : ℕ} (u : Fin r) (N : Fin r → Fin r → Fin r → ℕ) (dual : Fin r → Fin r) :
    Prop :=
  -- neutrality: `n_{1i}^j = n_{i1}^j = δ_{ij}`
  (∀ i j : Fin r, N u i j = if i = j then 1 else 0) ∧
  (∀ i j : Fin r, N i u j = if i = j then 1 else 0) ∧
  -- `i ↦ i*` is an involution
  Function.Involutive dual ∧
  -- dual axiom: `n_{i* j}^1 = δ_{ij}`
  (∀ i j : Fin r, N (dual i) j u = if i = j then 1 else 0) ∧
  -- Frobenius–Perron reciprocity: `n_{ij}^k = n_{i* k}^j = n_{k j*}^i`
  (∀ i j k : Fin r, N i j k = N (dual i) k j ∧ N i j k = N k (dual j) i) ∧
  -- associativity: `∑_s n_{ij}^s n_{sk}^t = ∑_s n_{jk}^s n_{is}^t`
  (∀ i j k t : Fin r, ∑ s, N i j s * N s k t = ∑ s, N j k s * N i s t)

/-- `d : B → ℝ` is the Frobenius–Perron dimension function of the fusion ring `(N, dual)`:
the restriction to the basis of the unique `*`-homomorphism `ℂB → ℂ` with values in `(0, ∞)`,
i.e. `d(h_i) > 0`, `d(h_{i*}) = d(h_i)`, and `d(h_i) d(h_j) = ∑_k n_{ij}^k d(h_k)`. -/
def IsFPDimension {r : ℕ} (N : Fin r → Fin r → Fin r → ℕ) (dual : Fin r → Fin r)
    (d : Fin r → ℝ) : Prop :=
  (∀ i : Fin r, 0 < d i) ∧
  (∀ i : Fin r, d (dual i) = d i) ∧
  (∀ i j : Fin r, d i * d j = ∑ k, (N i j k : ℝ) * d k)

/-- Is there an integral simple fusion ring of rank at most 5, FPdim greater than 60, and of
Frobenius type? A fusion ring is given by `r`, the unit index `u`, the structure constants `N`,
the involution `dual` and the Frobenius–Perron dimension function `d`. Simplicity: `1 < r`, and
every fusion subring (a `S ⊆ Fin r` containing the unit, closed under multiplication and duality)
is `{u}` or everything. -/
theorem main :
    ∃ (r : ℕ) (u : Fin r) (N : Fin r → Fin r → Fin r → ℕ) (dual : Fin r → Fin r)
      (d : Fin r → ℝ),
      r ≤ 5 ∧
      IsFusionRing u N dual ∧
      IsFPDimension N dual d ∧
      1 < r ∧
      (∀ S : Finset (Fin r), u ∈ S →
        (∀ i ∈ S, ∀ j ∈ S, ∀ k : Fin r, N i j k ≠ 0 → k ∈ S) →
        (∀ i ∈ S, dual i ∈ S) →
        S = {u} ∨ S = Finset.univ) ∧
      (∀ i : Fin r, ∃ m : ℤ, d i = m) ∧
      60 < ∑ i : Fin r, d i ^ 2 ∧
      (∀ i : Fin r, IsIntegral ℤ ((∑ j : Fin r, d j ^ 2) / d i)) := by
  sorry

end OMA.S_mo_243741
