import Mathlib

/-!
# Isometric immersion of the unit 2-sphere into S⁴ with self-intersections

Source: https://mathoverflow.net/questions/302016
Listed on the desk as https://lefttosolve.com/p/mo-302016

Source statement: "Is there an isometric immersion of the unit sphere `S²` into `S⁴` which is
not an embedding (has self-intersections)?" The source records that Ferus and Pinkall
(Math. Z. 200, 1989) give isometric immersions of `S²(r)` into the unit sphere `S⁴` with
self-intersections for `r < 1` and for some `r > 1`, and that the case `r = 1` is open
("The original question about the case `r = 1` is still not answered").

Which part is stated. The statement is the source's question for the unit sphere `r = 1`,
read as an existence question: there is a map `F` from the unit sphere `S² ⊂ ℝ³` to the unit
sphere `S⁴ ⊂ ℝ⁵` that is an isometric immersion (its differential preserves the round metric
on tangent vectors) and that is not injective, i.e. has a self-intersection. A proof answers
the question yes; a disproof (no such `F`) answers it no.

Formalization.
* Ambient model. The sphere `S²` is `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 3)`, and
  `S⁴` is `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 5)`.
* Maps. A map `F : ℝ³ → ℝ⁵` restricts to a map of the sphere. Its values off `S²` and the
  extension of `F` to `ℝ³` are irrelevant to the question, except that the statement asks
  `F` to be a `C²` map on all of `ℝ³`; every `C²` map on `S²` extends to such a map (for
  example `x ↦ χ(‖x‖) • F (x / ‖x‖)` with a smooth cutoff `χ` equal to `1` near `1` and `0`
  near `0`), so this loses no generality.
* Isometric immersion. `F` maps `S²` into `S⁴`, and for each `x ∈ S²` the derivative `DF(x)`
  preserves inner products on the tangent space `T_x S² = {v : ⟪x, v⟫ = 0}`:
  `⟪DF(x) v, DF(x) w⟫ = ⟪v, w⟫`. This says `F` pulls back the round metric of `S²` to itself.
  The condition forces `DF(x)` to be injective on `T_x S²`, so `F` is an immersion.
* Not an embedding. The source's parenthetical "has self-intersections" is formalized as
  non-injectivity on `S²`: there are distinct `x, y ∈ S²` with `F x = F y`. Since `S²` is
  compact, an injective immersion of `S²` is an embedding, so this is the same as failing to
  be an embedding.
* Regularity. The question itself does not state a regularity class; its author says in a
  comment under the answer: "I am interested in the immersions that are at least `C^2`". The
  statement therefore asks for `F` of class `C²` (`ContDiff ℝ 2`), the weakest class the
  author admits; a smooth example is in particular a `C²` example.

Conventions. Norms and inner products are those of `EuclideanSpace ℝ (Fin n)`. Derivatives
are the Fréchet derivative `fderiv ℝ F x`.
-/

namespace OMA.S_mo_302016

/-- The unit sphere `S² ⊂ ℝ³`. -/
def unitSphere2 : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1

/-- The unit sphere `S⁴ ⊂ ℝ⁵`. -/
def unitSphere4 : Set (EuclideanSpace ℝ (Fin 5)) := Metric.sphere 0 1

/-- `F` is a `C²` isometric immersion of the unit sphere `S²` into the unit sphere `S⁴`:
`F` is `C²` on `ℝ³`, maps `S²` into `S⁴`, and its derivative preserves inner products on
the tangent spaces `T_x S² = {v | ⟪x, v⟫ = 0}` of the round metric. -/
def IsIsometricImmersionOfS2 (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 5)) : Prop :=
  ContDiff ℝ 2 F ∧
    (∀ x ∈ unitSphere2, F x ∈ unitSphere4) ∧
    ∀ x ∈ unitSphere2, ∀ v w : EuclideanSpace ℝ (Fin 3),
      @inner ℝ _ _ x v = 0 → @inner ℝ _ _ x w = 0 →
        @inner ℝ _ _ (fderiv ℝ F x v) (fderiv ℝ F x w) = @inner ℝ _ _ v w

/-- `F` has a self-intersection on `S²`: two distinct points of `S²` have the same image. -/
def HasSelfIntersectionOnS2 (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 5)) : Prop :=
  ∃ x ∈ unitSphere2, ∃ y ∈ unitSphere2, x ≠ y ∧ F x = F y

/-- Is there an isometric immersion of the unit sphere `S²` into `S⁴` which is not an
embedding (has self-intersections)? -/
theorem main : ∃ F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 5),
    IsIsometricImmersionOfS2 F ∧ HasSelfIntersectionOnS2 F := by
  sorry

end OMA.S_mo_302016
