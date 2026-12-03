import Mathlib

/-!
# Finite generation of kernel of derivations

Source: https://mathoverflow.net/questions/327528 (question by freeRmodule, posed 2019-04-09,
edited 2019-04-18). Listed on the desk as https://lefttosolve.com/p/mo-327528
The page has no answers. Its two comments only fix the hypothesis: a commenter notes that a mere
system of parameters need not trivialize the cotangent bundle, and the author replies that the
condition really wanted is that `dx₁, …, dxₙ` trivialize the cotangent bundle.

Source statement (the question, in substance): let `A` be a finitely generated regular
`k`-algebra, `k` algebraically closed of characteristic zero, and `x₁, …, xₙ ∈ A` elements such that
`dx₁, …, dxₙ` give a trivialization of the cotangent bundle. Then the derivations
`∂_{x₁}, …, ∂_{xₙ}` trivialize the tangent bundle. Take the subalgebra defined to be the kernel of
the first `m` of these, `∂_{x₁}, …, ∂_{xₘ}`. Is this subalgebra finitely generated?

What is stated: the question in its natural universal reading, for every such `A`, every such
system `x`, and every `m ≤ n`, the kernel is a finitely generated `k`-algebra. A proof answers the
question yes; a single example `(k, A, x, m)` with a kernel that is not finitely generated refutes
this reading.

Conventions:
* `k` is a field (`Type`), algebraically closed (`IsAlgClosed k`) and of characteristic zero
  (`CharZero k`).
* "`A` is a finitely generated `k`-algebra" is `Algebra.FiniteType k A`.
* "`A` is regular" is Mathlib's `IsRegularRing A`: `A` is Noetherian and its localization at every
  prime ideal is a regular local ring. This is kept because the source states it, whether or not it
  already follows from the trivialization hypothesis.
* "`dx₁, …, dxₙ` give a trivialization of the cotangent bundle" is read as: the Kähler differentials
  `d x_i = KaehlerDifferential.D k A (x i)` form an `A`-basis of `Ω[A/k]` (`KaehlerDifferential k A`),
  i.e. `Aⁿ → Ω[A/k]`, `e_i ↦ dx_i`, is an isomorphism.
* "The derivations `∂_{x_i}`" are the derivations dual to `dx_i`: `pd i : Derivation k A A` with
  `pd i (x j) = δ_{ij}`. Since `Derivation k A A ≃ (Ω[A/k] →ₗ[A] A)`, such derivations exist and are
  unique under the basis hypothesis, so quantifying over them loses no generality.
* "The kernel of the first `m` derivations" is the set `{a ∈ A | ∀ i < m, pd i a = 0}` (indices
  `0, …, m-1` of `Fin n`), which is a `k`-subalgebra. Finite generation of this subalgebra is stated
  as: there is a finite set `s ⊆ A` whose generated `k`-subalgebra `Algebra.adjoin k s` equals this
  kernel.
* `m` ranges over all natural numbers with `m ≤ n`.

Not formalized: the author's equivalent restatement via completion at a maximal ideal, and the
follow-up request for sufficient conditions guaranteeing finite generation.
-/

namespace OMA.S_mo_327528

/-- For every finitely generated regular algebra `A` over an algebraically closed field `k` of
characteristic zero, every family `x : Fin n → A` whose differentials form a basis of the Kähler
differentials, the dual family `pd` of derivations (`pd i (x j) = δ i j`), and every `m ≤ n`, the
common kernel of `pd 0, …, pd (m-1)` is finitely generated as a `k`-algebra. -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
      (A : Type) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsRegularRing A]
      (n : ℕ) (x : Fin n → A),
        (∃ b : Module.Basis (Fin n) A (KaehlerDifferential k A),
            ∀ i, b i = KaehlerDifferential.D k A (x i)) →
        ∀ pd : Fin n → Derivation k A A,
          (∀ i j, pd i (x j) = if i = j then 1 else 0) →
          ∀ m : ℕ, m ≤ n →
            ∃ s : Finset A,
              ∀ a : A, (∀ i : Fin n, i.val < m → pd i a = 0) ↔ a ∈ Algebra.adjoin k (s : Set A) := by
  sorry

end OMA.S_mo_327528
