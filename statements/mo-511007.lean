import Mathlib

/-!
# A decomposition of an open bounded set into cubes that intersect the boundary

Source: https://mathoverflow.net/questions/511007
Listed on the desk as https://lefttosolve.com/p/mo-511007

Quote (the problem statement): "Suppose that $\Omega \subseteq \mathbb{R}^n$ is an open, non empty
bounded set. I would like to construct a family of closed cubes $\{ Q_j\}$ with the following
properties."

Which part is stated. The source asks whether an open nonempty bounded `Ω ⊆ ℝⁿ` admits a family of
closed cubes `Q_j` with four properties: `Q_j^∘ ⊆ Ω`, `Ω ⊆ ⋃_j Q_j`, the interiors `Q_j^∘` are
pairwise disjoint, and every `Q_j` meets `∂Ω`. The asker suspects this may be impossible but has no
counterexample. `main` states this existence question exactly as posed, for every dimension `n ≥ 1`
and every nonempty bounded open `Ω`, with no extra hypothesis on `Ω` (the source explicitly does not
want convexity or similar geometric conditions; a smooth-boundary assumption is only offered as an
option, and is not added here). The source's answer is not known, so `main` is stated as an open
question, with no value or answer assumed.

Conventions.
- `ℝⁿ` is `Fin n → ℝ`. Its product topology is the Euclidean topology, so "open", "bounded" and
  "frontier" are the usual notions.
- `∂Ω` is `frontier Ω`, and `Q^∘` is `interior Q`.
- A closed cube is a product of closed intervals of one common length `ℓ`, that is axis-parallel
  (`closedCube a ℓ = ∏ᵢ [aᵢ, aᵢ + ℓ]`). This follows the asker's reply to the comment asking whether
  "cubes" means boxes: they mean cubes, i.e. equal side lengths.
- Each side length `ℓ j` is required to be positive, so every cube is nondegenerate.
- The family is indexed by an arbitrary type `ι`. Cubes with pairwise disjoint nonempty interiors
  form a countable family in `ℝⁿ`, so this does not change the question.
- `n ≥ 1` is assumed; `ℝ⁰` is a point and the question is not meaningful there.
-/

namespace OMA.S_mo_511007

/-- The closed axis-parallel cube in `ℝⁿ` with lower corner `a` and common side length `ℓ`,
that is `∏ᵢ [aᵢ, aᵢ + ℓ]`. -/
def closedCube {n : ℕ} (a : Fin n → ℝ) (ℓ : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i => Set.Icc (a i) (a i + ℓ)

/-- For every `n ≥ 1` and every nonempty bounded open `Ω ⊆ ℝⁿ` there is a family of closed cubes
`Q_j = closedCube (a j) (ℓ j)`, with positive side lengths, such that each interior `Q_j^∘` lies in
`Ω`, the cubes cover `Ω`, distinct cubes have disjoint interiors, and each cube meets `∂Ω`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ Ω : Set (Fin n → ℝ),
      IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω →
      ∃ (ι : Type) (a : ι → Fin n → ℝ) (ℓ : ι → ℝ),
        (∀ j, 0 < ℓ j) ∧
        (∀ j, interior (closedCube (a j) (ℓ j)) ⊆ Ω) ∧
        Ω ⊆ ⋃ j, closedCube (a j) (ℓ j) ∧
        (∀ j k, j ≠ k →
          Disjoint (interior (closedCube (a j) (ℓ j)))
            (interior (closedCube (a k) (ℓ k)))) ∧
        (∀ j, (closedCube (a j) (ℓ j) ∩ frontier Ω).Nonempty) := by
  sorry

end OMA.S_mo_511007
