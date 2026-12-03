import Mathlib

/-!
# Recursive presentability of the outer automorphism group

Source: https://mathoverflow.net/questions/126392
Listed on the desk as https://lefttosolve.com/p/mo-126392

The source asks: "Is it possible for a finitely generated, recursively presented group to have a
non-recursively presented outer automorphism group? Or is the following true, `G` finitely
generated, recursively presented `⇒` `Out(G)` recursively presented."

Which part is stated. The second alternative, the implication, is stated: for every finitely
generated, recursively presented group `G`, the outer automorphism group `Out(G)` is recursively
presented. The first alternative is the negation of this statement, so it is not stated
separately. The source reports no answer to this question.

Conventions.
- A group is recursively presented if it has a presentation on countably many generators, indexed
  by `ℕ`, whose set of relators is recursively enumerable. Relators are elements of the free group
  `FreeGroup ℕ`. A relator is coded by the code of its reduced word (`FreeGroup.toWord`), and
  recursive enumerability means that the set of codes is the domain of a partial recursive
  function `ℕ →. ℕ` (`Nat.Partrec`). For a finitely generated group, a presentation on countably
  many generators with r.e. relators yields one on finitely many generators with r.e. relators
  (the words trivial in the group form an r.e. set), so the notion agrees with the usual one.
  `Out(G)` is countable when `G` is finitely generated but need not be finitely generated, so
  for `Out(G)` the countably generated form of the definition is the one that applies; the
  comments on the source read the question this way.
- `Inn(G)` is the range of the conjugation homomorphism `MulAut.conj G`, and
  `Out(G) = MulAut G ⧸ Inn(G)`.
- `Group.FG G` means that `G` is finitely generated.
-/

namespace OMA.S_mo_126392

/-- `G` is recursively presented: there is a set `R` of relators in the free group on `ℕ`
with `G ≃* F(ℕ) / ⟨⟨R⟩⟩`, and `R` is recursively enumerable (its codes, via the encoding of
reduced words, form the domain of a partial recursive function). -/
def IsRecursivelyPresented (G : Type) [Group G] : Prop :=
  ∃ R : Set (FreeGroup ℕ),
    Nonempty (G ≃* (FreeGroup ℕ ⧸ Subgroup.normalClosure R)) ∧
    ∃ f : ℕ →. ℕ, Nat.Partrec f ∧
      ∀ w : FreeGroup ℕ, w ∈ R ↔ (f (Encodable.encode (FreeGroup.toWord w))).Dom

/-- The inner automorphisms of `G`: the range of conjugation. -/
def innAut (G : Type) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj : G →* MulAut G).range

instance (G : Type) [Group G] : (innAut G).Normal where
  conj_mem n hn g := by
    unfold innAut at hn ⊢
    obtain ⟨x, rfl⟩ := (MonoidHom.mem_range).mp hn
    refine (MonoidHom.mem_range).mpr ⟨g x, ?_⟩
    ext y
    simp [MulAut.conj_apply, map_mul, map_inv]

/-- The outer automorphism group `Out(G) = Aut(G) / Inn(G)`. -/
abbrev OutAut (G : Type) [Group G] : Type := MulAut G ⧸ innAut G

/-- For every finitely generated, recursively presented group `G`, the outer automorphism
group `Out(G)` is recursively presented. -/
theorem main :
    ∀ (G : Type) [Group G], Group.FG G → IsRecursivelyPresented G →
      IsRecursivelyPresented (OutAut G) := by
  sorry

end OMA.S_mo_126392
