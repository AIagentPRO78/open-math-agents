import Mathlib

/-!
# Minimal covers of the square by convex polygons: is the number of polygons bounded?

Source: https://mathoverflow.net/questions/248225
Listed on the desk as https://lefttosolve.com/p/mo-248225

The question (Maxwell Allman's tiling problem, with tilings replaced by minimal covers):
a family of convex closed polygons covers the square and no polygon can be removed without
creating a hole. The restriction is that no line meets more than `k` polygons. The question
is whether such families have an upper bound on their size, depending only on `k`
(or whether arbitrarily large minimal covers exist).

Which part is stated. `main` states the existence of such a bound: for every `k` there is
`N` such that every minimal cover of the square by convex polygons, in which no line meets more
than `k` polygons, has at most `N` polygons. A proof answers the question with an upper
bound; a counterexample (for some `k`, arbitrarily large such covers) refutes `main`.

Conventions.
- The square is `[0,1] × [0,1]` in `ℝ × ℝ`. Polygons are not required to lie inside the
  square, as the source does not say so; the cover condition is only that the square is
  contained in the union.
- A convex (closed) polygon is the convex hull of a finite set of points with nonempty
  interior.
- A family of `m` polygons is a function `Fin m → Set (ℝ × ℝ)`; minimality means that for
  each index `i`, the polygons with indices other than `i` do not cover the square.
- A line is `{p | a * p.1 + b * p.2 = c}` with `(a, b) ≠ (0, 0)`. "No line meets more than
  `k` polygons" means: any set `S` of indices whose polygons all meet the line has at most
  `k` elements.
-/

namespace OMA.S_mo_248225

/-- The closed unit square `[0,1] × [0,1]`. -/
def unitSquare : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- A convex closed polygon: the convex hull of finitely many points, with nonempty interior. -/
def IsConvexPolygon (P : Set (ℝ × ℝ)) : Prop :=
  ∃ V : Finset (ℝ × ℝ), P = convexHull ℝ (V : Set (ℝ × ℝ)) ∧ (interior P).Nonempty

/-- `P` is a minimal cover of the square by convex polygons: every member is a convex polygon,
the members cover the square, and removing any single member leaves a point of the square
uncovered (a hole). -/
def IsMinimalPolygonCover {m : ℕ} (P : Fin m → Set (ℝ × ℝ)) : Prop :=
  (∀ i, IsConvexPolygon (P i)) ∧
  unitSquare ⊆ ⋃ i, P i ∧
  ∀ i : Fin m, ¬ (unitSquare ⊆ ⋃ j ∈ {j : Fin m | j ≠ i}, P j)

/-- No line meets more than `k` of the polygons `P i`: for every line `{p | a p.1 + b p.2 = c}`
with `(a, b) ≠ (0, 0)`, any set `S` of indices whose polygons all meet the line has at most
`k` elements. -/
def NoLineMeetsMoreThan (k : ℕ) {m : ℕ} (P : Fin m → Set (ℝ × ℝ)) : Prop :=
  ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    ∀ S : Finset (Fin m),
      (∀ i ∈ S, (P i ∩ {p : ℝ × ℝ | a * p.1 + b * p.2 = c}).Nonempty) → S.card ≤ k

/-- For every `k` there is a bound `N` on the number of polygons in a minimal cover of the
square by convex polygons in which no line meets more than `k` polygons. -/
theorem main :
    ∀ k : ℕ, ∃ N : ℕ, ∀ (m : ℕ) (P : Fin m → Set (ℝ × ℝ)),
      IsMinimalPolygonCover P → NoLineMeetsMoreThan k P → m ≤ N := by
  sorry

end OMA.S_mo_248225
