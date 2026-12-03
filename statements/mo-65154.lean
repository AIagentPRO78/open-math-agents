import Mathlib

/-!
# Norms in Galois extensions

Source: https://mathoverflow.net/questions/65154
Listed on the desk as https://lefttosolve.com/p/mo-65154

Source text: "Let `k` be a field of characteristic 0, and `k̄` be a fixed algebraic closure of `k`.
Let `k ⊂ F ⊂ E` be a tower of finite Galois extensions in `k̄`, where both `Gal(F/k)` and
`Gal(E/F)` are nonabelian simple finite groups. We have a norm map `N : E → F`. Choose
`x ∈ F*` which is not a norm, i.e. is not contained in the image of `N`. Now let `K/k` be a
finite solvable field extension in `k̄`. Then `K ∩ E = k`, and we have a norm map of composites
`N_K : KE → KF`. Does there always exist a finite solvable field extension `K/k` such that `x`
is contained in the image of the map `N_K`?"

Which part is stated. The question is posed as a yes/no question, and the source says it
expects the answer NO in general and gives no answer. `main` states the question in its
natural universal reading: for EVERY field `k` of characteristic 0, every algebraic closure
`Ω` of `k`, every tower `k ⊂ F ⊂ E` of the stated kind and every non-norm `x ∈ F*`, there is
a finite solvable extension `K/k` inside `Ω` such that `x` is a norm from `KE` to `KF`.
A proof answers the question yes; a counterexample tower and `x` (no such `K`) refutes it.

Conventions.
- `Ω` is an algebraic closure of `k` (`IsAlgClosure k Ω`); all fields live inside `Ω`, and
  intermediate fields are `IntermediateField k Ω`.
- `F/k` is finite Galois, and `E/F` is finite Galois (each step of the tower is Galois, as in
  the source's phrase "tower of finite Galois extensions"). `E/k` is not assumed Galois.
- `Gal(F/k)` is `F ≃ₐ[k] F` and `Gal(E/F)` is `E ≃ₐ[F] E`. "Nonabelian simple" means
  `IsSimpleGroup` together with failure of commutativity.
- `E` is an `F`-algebra by the inclusion `F ≤ E`; the hypothesis `hcompat` says the structure map
  is that inclusion. The norm `N : E → F` is `Algebra.norm F`.
- `x ∈ F*` means `x : F` with `x ≠ 0`; "not a norm" means no `y : E` has `N y = x`.
- A finite solvable extension `K/k` (no Galois hypothesis on `K`) means `K` is finite over `k`
  and lies in a finite Galois extension `L/k` inside `Ω` whose Galois group is solvable. This
  is the standard notion (equivalently, the Galois closure has solvable Galois group).
- For `M ≤ L` the algebra structure of `L` over `M` is the inclusion (`algOfLE`), and
  `normTo h y` is the norm `L → M` of that extension. The composite `KE` is `K ⊔ E`, the
  composite `KF` is `K ⊔ F`, and `K ⊔ F ≤ K ⊔ E` since `F ≤ E`. The norm of composites
  `N_K : KE → KF` is `normTo (sup_le_sup_left hFE K)`.
- `x` is viewed in `KF` as `IntermediateField.inclusion le_sup_right x`.
- No natural-number subtraction, division or truncation occurs in the statement.
-/

namespace OMA.S_mo_65154

/-- The `M`-algebra structure on `L` given by the inclusion `M ≤ L` of intermediate fields. -/
noncomputable def algOfLE {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {M L : IntermediateField k Ω} (h : M ≤ L) : Algebra M L :=
  (IntermediateField.inclusion h).toRingHom.toAlgebra

/-- The norm `L → M` of the finite extension `L/M`, for an inclusion `M ≤ L` of intermediate
fields of `Ω` over `k`. -/
noncomputable def normTo {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {M L : IntermediateField k Ω} (h : M ≤ L) (y : L) : M :=
  (@Algebra.norm M L _ _ (algOfLE h)) y

/-- The main question: for every tower `k ⊂ F ⊂ E` of finite Galois extensions inside an
algebraic closure `Ω` of a field `k` of characteristic `0`, with `Gal(F/k)` and `Gal(E/F)`
nonabelian simple, and every nonzero `x ∈ F` that is not a norm from `E` to `F`, there is a
finite solvable extension `K/k` inside `Ω` such that `x` is a norm from `KE` to `KF`. -/
theorem main :
    ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [CharZero k] [IsAlgClosure k Ω]
      (F E : IntermediateField k Ω) (hFE : F ≤ E)
      [FiniteDimensional k F] [IsGalois k F] [IsSimpleGroup (F ≃ₐ[k] F)]
      (hFnonab : ¬ ∀ g h : F ≃ₐ[k] F, g * h = h * g)
      [Algebra F E] (hcompat : ∀ a : F, ((algebraMap F E a : E) : Ω) = (a : Ω))
      [FiniteDimensional F E] [IsGalois F E] [IsSimpleGroup (E ≃ₐ[F] E)]
      (hEnonab : ¬ ∀ g h : E ≃ₐ[F] E, g * h = h * g)
      (x : F) (hx : x ≠ 0) (hnot : ∀ y : E, Algebra.norm F y ≠ x),
      ∃ K : IntermediateField k Ω, FiniteDimensional k K ∧
        (∃ L : IntermediateField k Ω, K ≤ L ∧ FiniteDimensional k L ∧ IsGalois k L ∧
          Group.IsSolvable (L ≃ₐ[k] L)) ∧
        ∃ y : ↥(K ⊔ E),
          normTo (sup_le_sup_left hFE K) y =
            IntermediateField.inclusion (le_sup_right : F ≤ K ⊔ F) x := by
  sorry

end OMA.S_mo_65154
