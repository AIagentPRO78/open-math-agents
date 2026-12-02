import Mathlib

/-!
# Is each semi-stratifiable hereditary `r'`-space stratifiable?

Source: https://mathoverflow.net/questions/320200
Listed on the desk as https://lefttosolve.com/p/mo-320200

Quote from the source: "Is each semi-stratifiable hereditary $r'$-space $X$ stratifiable?"

Which part is stated. The first question of the post, for all topological spaces. The post
asks it in full generality; it then asks the same question under the extra assumption that
`X` is hereditarily paracompact. That second question is not stated here, because it is a
different question. The "Added in Edit" theorem in the post (a characterization for scattered
spaces of finite height) is not used and does not settle the general question.

Conventions.
- A space `X` is a topological space `X` (`TopologicalSpace X`).
- A point `x` is non-isolated if every open set containing `x` contains a point other than `x`.
  The set of non-isolated points of `X` is written `X'`; it is a subset of `X`, with the
  subspace topology.
- `X` is an `r'`-space if `X'` is a retract of `X`: there is a continuous map `X → X'`
  that is the identity on `X'`. When `X'` is empty, `X` counts as an `r'`-space (the empty
  set counts as a retract). The post forces this reading: it says that each stratifiable
  space is a hereditary `r'`-space, and a one-point space is stratifiable with `X'` empty.
  Without it no nonempty space would be a hereditary `r'`-space, since a one-point subspace
  has no map into the empty set.
- "Regular" is Mathlib's `RegularSpace` (no `T₀` or `T₁` axiom is added). This does not
  change the question: each of the three properties passes between `X` and its Kolmogorov
  quotient (hereditary `r'` passes to the quotient, since each subspace of the quotient
  embeds in `X`), and that quotient is a regular `T₁` space.
- `X` is a hereditary `r'`-space if every subspace of `X` is an `r'`-space.
- Semi-stratifiable (the post's definition): `X` is regular and there are open sets
  `G n x` with `x ∈ G n x` such that every closed `F` equals `⋂ₙ ⋃ x ∈ F, G n x`.
  The post says "neighborhoods" `U_n(x)`; this is equivalent to asking for open ones,
  since replacing each neighborhood by its interior keeps the equality.
- Stratifiable: the same, with `⋂ₙ closure (⋃ x ∈ F, G n x)` in place of
  `⋂ₙ ⋃ x ∈ F, G n x`.
- The body of `main` is `sorry`. Nothing else is claimed.
-/

namespace OMA.S_mo_320200

/-- The set `X'` of non-isolated points of `X`: `x` is non-isolated if every open set
containing `x` contains a point different from `x`. -/
def NonIsolatedPoints (X : Type) [TopologicalSpace X] : Set X :=
  {x : X | ∀ U : Set X, IsOpen U → x ∈ U → ∃ y ∈ U, y ≠ x}

/-- `X` is an `r'`-space: its set `X'` of non-isolated points is a retract of `X`,
i.e. there is a continuous map `X → X'` which is the identity on `X'`. If `X'` is empty,
`X` counts as an `r'`-space. -/
def IsRPrimeSpace (X : Type) [TopologicalSpace X] : Prop :=
  NonIsolatedPoints X = ∅ ∨
    ∃ r : X → (NonIsolatedPoints X),
      Continuous r ∧ ∀ x : (NonIsolatedPoints X), r x.1 = x

/-- `X` is a hereditary `r'`-space: every subspace of `X` is an `r'`-space. -/
def IsHereditarilyRPrimeSpace (X : Type) [TopologicalSpace X] : Prop :=
  ∀ Y : Set X, IsRPrimeSpace Y

/-- `X` is semi-stratifiable: `X` is regular, and there are open sets `G n x ∋ x`
such that every closed set `F` equals `⋂ₙ ⋃ x ∈ F, G n x`. -/
def IsSemiStratifiable (X : Type) [TopologicalSpace X] : Prop :=
  RegularSpace X ∧
    ∃ G : ℕ → X → Set X,
      (∀ n x, IsOpen (G n x)) ∧ (∀ n x, x ∈ G n x) ∧
      ∀ F : Set X, IsClosed F → F = ⋂ n : ℕ, ⋃ x ∈ F, G n x

/-- `X` is stratifiable: `X` is regular, and there are open sets `G n x ∋ x`
such that every closed set `F` equals `⋂ₙ closure (⋃ x ∈ F, G n x)`. -/
def IsStratifiable (X : Type) [TopologicalSpace X] : Prop :=
  RegularSpace X ∧
    ∃ G : ℕ → X → Set X,
      (∀ n x, IsOpen (G n x)) ∧ (∀ n x, x ∈ G n x) ∧
      ∀ F : Set X, IsClosed F → F = ⋂ n : ℕ, closure (⋃ x ∈ F, G n x)

/-- Is each semi-stratifiable hereditary `r'`-space stratifiable? -/
theorem main : ∀ (X : Type) [TopologicalSpace X],
    IsSemiStratifiable X → IsHereditarilyRPrimeSpace X → IsStratifiable X := by
  sorry

end OMA.S_mo_320200
