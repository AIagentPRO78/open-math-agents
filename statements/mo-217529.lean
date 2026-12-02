import Mathlib

/-!
# Sign uniqueness of reduced braid words in Artin–Tits groups

Source: https://mathoverflow.net/questions/217529
Listed on the desk as https://lefttosolve.com/p/mo-217529

Source text (the question as posed): "Let `β ∈ B(W,S)`. Assume that `β` has two reduced braid
words (i.e., words of minimal length with respect to the set `S ∪ S⁻¹`) of the form
`σ_{i_1}^{ε_1} σ_{i_2}^{ε_2} ⋯ σ_{i_k}^{ε_k}` and `σ_{i_1}^{δ_1} σ_{i_2}^{δ_2} ⋯ σ_{i_k}^{δ_k}`
respectively, where `i_j ∈ {1,…,n}`, `ε_j, δ_j ∈ {±1}`. Then `ε_j = δ_j` for all `j`."

Which part is stated. The question as posed: for every Coxeter group `(W,S)` with `S = {s_1,…,s_n}`
finite, and every element `β` of its Artin–Tits (braid) group `B(W,S)`, two reduced words for `β`
with the same letter sequence `i_1,…,i_k` and arbitrary signs must have identical sign sequences.
`main` states exactly this universal question. Both words have the same index sequence `i` (as in
the source) and the same length `k`; "reduced" means that `k` is the minimal length of any word
(over the letters `σ_i^{±1}`) representing `β`.

Conventions.
- A Coxeter group on `Fin n` is a `CoxeterMatrix (Fin n)` (Mathlib). Its entry `0` encodes the
  value `∞` of the Coxeter matrix (no relation for that pair), entry `2` gives commuting generators,
  and entry `m ≥ 3` gives the braid relation of length `m`.
- The Artin–Tits group `B(W,S)` is the presented group on generators `σ_i`, `i ∈ Fin n`, with, for
  each ordered pair `a ≠ b` with `m_ab ≠ 0`, the relation
  `σ_a σ_b σ_a ⋯` (length `m_ab`) `= σ_b σ_a σ_b ⋯` (length `m_ab`).
- A signed word is given by an index sequence `i : Fin k → Fin n` and signs `ε : Fin k → Bool`,
  where `true` means exponent `+1` and `false` means `-1`; its value is the ordered product
  `∏_j σ_{i_j}^{±1}`.
- Minimal length: `k ≤ m` for every word of length `m` representing `β`.
- `main` has body `sorry`; the statement is the open question, not an answer to it.
-/

namespace OMA.S_mo_217529

/-- The alternating word `a b a b ⋯` of length `m` in the free group on `B`, with every letter
positive. -/
def altWord {B : Type} (a b : B) (m : ℕ) : List (B × Bool) :=
  (List.range m).map fun k => if k % 2 = 0 then (a, true) else (b, true)

/-- The braid relations of a Coxeter matrix `M`: for each ordered pair `a ≠ b` of generators with
finite `m_ab = M a b ≠ 0`, the alternating words of length `m_ab` starting with `a` and with `b`
agree. -/
def braidRels {B : Type} (M : CoxeterMatrix B) : Set (FreeGroup B) :=
  {r | ∃ a b : B, a ≠ b ∧ M.M a b ≠ 0 ∧
    r = FreeGroup.mk (altWord a b (M.M a b)) * (FreeGroup.mk (altWord b a (M.M a b)))⁻¹}

/-- The signed word `∏_j σ_{i_j}^{±1}` (exponent `+1` when `ε j = true`, `-1` otherwise) in the
Artin–Tits group of `M`. -/
def wordProd {B : Type} {M : CoxeterMatrix B} {k : ℕ} (i : Fin k → B) (ε : Fin k → Bool) :
    PresentedGroup (braidRels M) :=
  (List.ofFn fun j =>
    if ε j then (PresentedGroup.of (rels := braidRels M) (i j))
    else (PresentedGroup.of (rels := braidRels M) (i j))⁻¹).prod

/-- Let `(W,S)` be a Coxeter group with `S = {s_0,…,s_{n-1}}` finite, given by its Coxeter matrix
`M`, and let `β` be an element of its Artin–Tits group. If `β` is represented by the signed words
`(i, ε)` and `(i, δ)` of common length `k`, and `k` is minimal among all words representing `β`
(so both words are reduced), then the signs agree: `ε j = δ j` for all `j`. -/
theorem main :
    ∀ (n : ℕ) (M : CoxeterMatrix (Fin n)) (k : ℕ) (i : Fin k → Fin n)
      (ε δ : Fin k → Bool) (β : PresentedGroup (braidRels M)),
      wordProd i ε = β → wordProd i δ = β →
      (∀ m : ℕ, ∀ (j : Fin m → Fin n) (η : Fin m → Bool), wordProd j η = β → k ≤ m) →
      ∀ j : Fin k, ε j = δ j := by
  sorry

end OMA.S_mo_217529
