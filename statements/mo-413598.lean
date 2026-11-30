import Mathlib

/-!
# Viewing an algebraic subset through hyperplane sections

Source: https://mathoverflow.net/questions/413598 (asked 2022-01-11, question text by its author, CC BY-SA)

The sentence that states the problem (from the question):
"Suppose $n \ge 3$ and $X$ is a path-connected subset of $\Bbb{CP}^n$ under the manifold topology.
If for every complex hyperplane $H \subset \Bbb{CP}^n$, $H \cap X$ is a degree $k$ algebraic
hypersurface in $H$ (could be singular or reducible), is it true that $X$ itself is a degree $k$
algebraic hypersurface in $\Bbb{CP}^n$?"

Which part is stated. `main` states the question exactly as posed, for every `n ≥ 3` and every
degree `k : ℕ`: if a path-connected `X ⊆ ℂP^n` meets every complex hyperplane `H` in a degree-`k`
algebraic hypersurface of `H`, then `X` is a degree-`k` algebraic hypersurface of `ℂP^n`.
The question is asked as a yes/no question; this file states the "yes" reading, which is the
claim to be proved or refuted.

Conventions.
- `ℂP^n` is the projectivization of `ℂ^{n+1}` (`Projectivization ℂ (Fin (n+1) → ℂ)`).
- The manifold topology on `ℂP^n` is the quotient topology from `ℂ^{n+1} ∖ {0}`, the standard
  topology of complex projective space (`cpTop`). Path-connectedness uses this topology.
- Complex hyperplanes are the sets `{[v] : ℓ v = 0}` for nonzero linear functionals `ℓ`.
- A degree-`k` algebraic hypersurface of `ℂP^n` is the projective zero set of a nonzero
  homogeneous polynomial of degree `k` in the `n+1` coordinates (singular and reducible allowed).
  Repeated factors are allowed too, as in the asker's comments on the source: a degree-`k`
  hypersurface of `ℂP^1` is "the zero locus of a single degree $k$ polynomial, which is $k$
  points with multiplicity", so as a set it has at most `k` points. Hypersurfaces are taken
  as sets, matching "$H \cap X$ is a degree $k$ algebraic hypersurface".
- A degree-`k` algebraic hypersurface in a hyperplane `H = {ℓ = 0}` is `H ∩ V(F)` for a
  homogeneous polynomial `F` of degree `k` that does not vanish identically on `H`. The
  non-vanishing condition makes it a proper hypersurface of `H`, so `H` itself does not count.
- No further restriction on `k` (including `k = 0`) and on `X` (no closedness assumed).
-/

namespace OMA.S_mo_413598

open MvPolynomial

/-- The complex projective space `ℂP^n`: lines through the origin in `ℂ^{n+1}`. -/
abbrev CP (n : ℕ) : Type := Projectivization ℂ (Fin (n + 1) → ℂ)

/-- The manifold (quotient) topology on `ℂP^n`: the quotient of `ℂ^{n+1} ∖ {0}`. -/
noncomputable def cpTop (n : ℕ) : TopologicalSpace (CP n) :=
  TopologicalSpace.coinduced
    (fun v : {v : Fin (n + 1) → ℂ // v ≠ 0} => Projectivization.mk ℂ v.1 v.2)
    inferInstance

/-- The projective zero set of a polynomial `F`: the points `[v]` with `F(v) = 0`. -/
def zeroSet {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ) : Set (CP n) :=
  {p | ∃ v : Fin (n + 1) → ℂ, ∃ hv : v ≠ 0,
    Projectivization.mk ℂ v hv = p ∧ eval v F = 0}

/-- The complex hyperplane `{ℓ = 0}` in `ℂP^n`, for a linear functional `ℓ`. -/
def hyperplane {n : ℕ} (ℓ : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ) : Set (CP n) :=
  {p | ∃ v : Fin (n + 1) → ℂ, ∃ hv : v ≠ 0,
    Projectivization.mk ℂ v hv = p ∧ ℓ v = 0}

/-- `S ⊆ ℂP^n` is a degree-`k` algebraic hypersurface of `ℂP^n`: the projective zero set of a
nonzero homogeneous polynomial of degree `k`. -/
def IsDegreeKHypersurface (n k : ℕ) (S : Set (CP n)) : Prop :=
  ∃ F : MvPolynomial (Fin (n + 1)) ℂ, F.IsHomogeneous k ∧ F ≠ 0 ∧ S = zeroSet F

/-- `S` is a degree-`k` algebraic hypersurface in the hyperplane `hyperplane ℓ`: there is a
homogeneous polynomial `F` of degree `k` not vanishing identically on the hyperplane, with
`S = hyperplane ℓ ∩ V(F)`. -/
def IsDegreeKHypersurfaceIn (n k : ℕ) (ℓ : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ)
    (S : Set (CP n)) : Prop :=
  ∃ F : MvPolynomial (Fin (n + 1)) ℂ, F.IsHomogeneous k ∧
    (∃ v : Fin (n + 1) → ℂ, v ≠ 0 ∧ ℓ v = 0 ∧ eval v F ≠ 0) ∧
    S = hyperplane ℓ ∩ zeroSet F

/-- Viewing an algebraic subset through hyperplane sections: for `n ≥ 3`, a path-connected
`X ⊆ ℂP^n` whose intersection with every complex hyperplane is a degree-`k` algebraic
hypersurface of that hyperplane is itself a degree-`k` algebraic hypersurface of `ℂP^n`. -/
theorem main : ∀ n k : ℕ, 3 ≤ n → ∀ X : Set (CP n),
    @IsPathConnected (CP n) (cpTop n) X →
    (∀ ℓ : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ, ℓ ≠ 0 →
      IsDegreeKHypersurfaceIn n k ℓ (hyperplane ℓ ∩ X)) →
    IsDegreeKHypersurface n k X := by
  sorry

end OMA.S_mo_413598
