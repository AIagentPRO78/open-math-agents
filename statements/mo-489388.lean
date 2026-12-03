import Mathlib

/-!
# Does the category of light condensed abelian groups have enough projectives?

Source: https://mathoverflow.net/questions/489388
Listed on the desk as https://lefttosolve.com/p/mo-489388

Which part is stated. The question asks whether the category of light condensed abelian groups
has enough projectives, i.e. whether every light condensed abelian group is a quotient (by an
epimorphism) of a projective one. `main` states exactly this positive claim, using Mathlib's
`CategoryTheory.EnoughProjectives`. A proof answers the question yes; a refutation (some light
condensed abelian group admits no epimorphism from a projective object) answers it no.

Conventions.
- Light condensed abelian groups are Mathlib's `LightCondAb`, the sheaves of abelian groups on
  `LightProfinite` for the coherent topology (`LightCondensed.{0} (ModuleCat.{0} ℤ)`).
- Projectivity and epimorphisms are the categorical notions in the category `LightCondAb`.
- The source gives no further hypotheses; the statement is the question as posed.
-/

namespace OMA.S_mo_489388

open CategoryTheory

/-- The category of light condensed abelian groups has enough projectives: every object `M`
admits a projective `P` and an epimorphism `P ⟶ M`. This is the question of the source,
stated in Mathlib's `EnoughProjectives` for `LightCondAb`. -/
theorem main : EnoughProjectives LightCondAb := by
  sorry

end OMA.S_mo_489388
