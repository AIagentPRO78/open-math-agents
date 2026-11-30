import Mathlib

/-!
# Finitely many orbits vs. open orbit for $\mathrm{GL}_n(\mathbb{R})$-action on $\bigwedge^k(\mathbb{R}^n)$

Source: https://mathoverflow.net/questions/499644 (posed by Tintin, CC BY-SA)

Source sentence (the claim): "Let $n\in \mathbb{N}$ and $1\leqslant k\leqslant n$. Consider the standard
action of $\mathrm{GL}_n(\mathbb{R})$ on $\bigwedge^k(\mathbb{R}^n)$. The folklore claim is that this action
has finitely many orbits iff it has an open orbit."

What is stated: for every natural number `n` and every `k` with `1 ≤ k ≤ n`, the standard action of
`GL n ℝ` on `Λ^k ℝ^n` has finitely many orbits if and only if some orbit is open. The source asks for an
elementary proof of this equivalence; this file states the equivalence only and does not prove it.
(A comment on the source notes that "finitely many orbits ⇒ open orbit" follows from the Baire
category theorem, since every orbit is σ-compact; the converse is the substantive direction.)

Conventions:
* `GL n ℝ` is `Matrix.GeneralLinearGroup (Fin n) ℝ`, and `ℝ^n` is `Fin n → ℝ`.
* The standard action sends `g` to the `k`-th exterior power of the linear map `x ↦ g x`
  (`exteriorPower.map`), which is the action `glExteriorAction` below.
* `Λ^k ℝ^n` is `⋀[ℝ]^k (Fin n → ℝ)`, with its canonical topology `moduleTopology ℝ _`,
  which is the Euclidean topology of a finite-dimensional real vector space.
* "Finitely many orbits" means the quotient of `Λ^k ℝ^n` by the orbit relation is finite.
* "Open orbit" means some orbit is an open subset of `Λ^k ℝ^n`.
-/

namespace OMA.S_mo_499644

/-- The standard action of `GL n ℝ` on the `k`-th exterior power of `ℝ^n`: `g` acts by the
exterior power `Λ^k` of the linear map `x ↦ g x`. -/
noncomputable instance glExteriorAction (n k : ℕ) :
    MulAction (Matrix.GeneralLinearGroup (Fin n) ℝ) (⋀[ℝ]^k (Fin n → ℝ)) where
  smul g x := exteriorPower.map k (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℝ)) x
  one_smul x := by
    show exteriorPower.map k (Matrix.toLin' ((1 : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) x = x
    rw [Units.val_one, Matrix.toLin'_one, exteriorPower.map_id]
    rfl
  mul_smul g h x := by
    show exteriorPower.map k (Matrix.toLin' ((g * h : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) x =
      exteriorPower.map k (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℝ))
        (exteriorPower.map k (Matrix.toLin' (h : Matrix (Fin n) (Fin n) ℝ)) x)
    rw [Units.val_mul, Matrix.toLin'_mul, exteriorPower.map_comp]
    rfl

/-- The action of `GL n ℝ` on `Λ^k ℝ^n` has finitely many orbits if and only if it has an open orbit,
for `1 ≤ k ≤ n`. -/
theorem main : ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    (Finite (MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) ℝ)
        (⋀[ℝ]^k (Fin n → ℝ))) ↔
      ∃ x : ⋀[ℝ]^k (Fin n → ℝ),
        @IsOpen _ (moduleTopology ℝ (⋀[ℝ]^k (Fin n → ℝ)))
          (MulAction.orbit (Matrix.GeneralLinearGroup (Fin n) ℝ) x)) := by
  sorry

end OMA.S_mo_499644
