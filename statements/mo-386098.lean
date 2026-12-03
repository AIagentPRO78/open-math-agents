import Mathlib

/-!
# Increasing a nowhere dense set in the complete Erdős space

Source: https://mathoverflow.net/questions/386098
Listed on the desk as https://lefttosolve.com/p/mo-386098

Which part is stated. The source asks a yes/no question: whether every closed nowhere dense
subset `X` of the complete Erdős space `𝔈_c` is contained in a closed nowhere dense set `Y ⊆ 𝔈_c`
in which `X` is still nowhere dense and which is itself homeomorphic to `𝔈_c`. `main` states
the question in its natural universal reading ("for every such `X` there exists such a `Y`").
A proof answers the question yes; a counterexample `X` refutes this reading.

Conventions.
- `ℓ²` is `lp (fun _ : ℕ => ℝ) 2` with its norm topology.
- `𝔈_c = {x ∈ ℓ² : xₙ ∉ ℚ for all n}`, carrying the subspace topology.
- "Closed", "nowhere dense" and "homeomorphic" are taken in `𝔈_c` (resp. in `Y`, with its
  subspace topology) as in Mathlib: `IsNowhereDense s` means `interior (closure s) = ∅`.
- "`X` is nowhere dense in `Y`" means the preimage of `X` under the inclusion `Y → 𝔈_c`
  (which is a subset of `Y` because `X ⊆ Y`) is nowhere dense in the subspace `Y`.
-/

namespace OMA.S_mo_386098

/-- The complete Erdős space `𝔈_c`: the points of `ℓ²` all of whose coordinates are irrational. -/
def completeErdosSpace : Set (lp (fun _ : ℕ => ℝ) 2) :=
  {x | ∀ n : ℕ, (x : ℕ → ℝ) n ∉ Set.range (Rat.cast : ℚ → ℝ)}

/-- For every closed nowhere dense `X ⊆ 𝔈_c` there is a closed nowhere dense `Y ⊆ 𝔈_c`
containing `X`, in which `X` is nowhere dense, and which is homeomorphic to `𝔈_c`. -/
theorem main :
    ∀ X : Set completeErdosSpace, IsClosed X → IsNowhereDense X →
      ∃ Y : Set completeErdosSpace, IsClosed Y ∧ IsNowhereDense Y ∧ X ⊆ Y ∧
        IsNowhereDense ((Subtype.val : Y → completeErdosSpace) ⁻¹' X) ∧
        Nonempty (Y ≃ₜ completeErdosSpace) := by
  sorry

end OMA.S_mo_386098
