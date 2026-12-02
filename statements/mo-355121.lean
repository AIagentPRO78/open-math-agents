import Mathlib

/-!
# Does the self-homeomorphism group of a finite CW complex have CW homotopy type?

Source: https://mathoverflow.net/questions/355121
Listed on the desk as https://lefttosolve.com/p/mo-355121

Which part is stated. The whole question: for a finite CW complex `X`, let `H(X)` be the group of
self-homeomorphisms of `X` with the compact-open topology. The question asks whether `H(X)` has
CW homotopy type, i.e. is homotopy equivalent to a CW complex. `main` states exactly this, for
every finite CW complex `X` (with `X` itself given as a CW complex on the whole space).

The source says that it is open whether `H(X)` is an ANR even for smooth compact manifolds, and
that the question asked here is much weaker. No answer or comment is present.

Conventions.
- `X` is a Hausdorff topological space of type `Type`, with a CW structure on the whole space,
  given by Mathlib's `CWComplex (Set.univ : Set X)`. Finiteness is Mathlib's `RelCWComplex.Finite`
  (finitely many cells in each dimension and finitely many dimensions, with `D = ∅`).
- Mathlib's `CWComplex` class does not itself require the ambient space to be Hausdorff, and
  without that hypothesis it admits spaces that are not CW complexes in the usual sense (for
  example a two-point indiscrete space). A CW complex is Hausdorff, so `T2Space` is assumed for
  `X` and required of `Y`.
- `H(X)` is `X ≃ₜ X` (homeomorphisms of `X`), topologized as the subspace induced by the map
  `h ↦ h` (as a continuous map) into `C(X, X)` with the compact-open topology.
- "`H(X)` has CW homotopy type" means: there is a CW complex `Y` (a type with a Hausdorff
  topology and a CW structure on the whole space) and a homotopy equivalence `H(X) ≃ₕ Y`.
- The CW complex `Y` lives in `Type`, the same universe as `X`.
-/

namespace OMA.S_mo_355121

open Topology

/-- The self-homeomorphisms of `X`, as a type. -/
def SelfHomeo (X : Type) [TopologicalSpace X] : Type := X ≃ₜ X

/-- The compact-open topology on `SelfHomeo X`: the topology induced from `C(X, X)` by sending a
homeomorphism to its underlying continuous map. -/
instance (X : Type) [TopologicalSpace X] : TopologicalSpace (SelfHomeo X) :=
  TopologicalSpace.induced
    (fun h : SelfHomeo X =>
      (⟨fun x => (show X ≃ₜ X from h) x, (show X ≃ₜ X from h).continuous⟩ : C(X, X)))
    ContinuousMap.compactOpen

/-- For every finite CW complex `X` (a Hausdorff space with a CW structure on the whole space,
with finitely many cells), the homeomorphism group `H(X)` of `X` with the compact-open topology is homotopy
equivalent to some CW complex `Y`. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)],
      RelCWComplex.Finite (Set.univ : Set X) (D := ∅) →
      ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y), ∃ _ : CWComplex (Set.univ : Set Y),
        Nonempty (ContinuousMap.HomotopyEquiv (SelfHomeo X) Y) := by
  sorry

end OMA.S_mo_355121
