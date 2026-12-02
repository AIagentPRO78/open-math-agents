import Mathlib

/-!
# Markov's theorem for semigroups: Zariski versus Hausdorff–Markov topology

Source: https://mathoverflow.net/questions/512457/markovs-theorem-for-semigroups
Listed on the desk as https://lefttosolve.com/p/mo-512457

The source defines, for a group `G`, the Hausdorff–Markov topology (the intersection of all
Hausdorff topologies making `G` a topological group) and the group Zariski topology (the least
topology in which all equation sets `{x | g₀ x^{ε₀} g₁ ⋯ = h₀ x^{δ₀} h₁ ⋯}` are closed). It
then transfers both definitions to semigroups, without inverses, and asks:

"Is there a countable semigroup for which the Zariski and Hausdorff-Markov topologies disagree?"

Which part is stated. The source question is an existence question, so `main` states exactly
that: there is a countable semigroup `S` whose Zariski topology is different from its
Hausdorff–Markov topology. Neither direction is claimed as known.

Conventions.
- A semigroup is a Mathlib `Semigroup` with no identity assumed. Its equation sets are the
  sets `{a | t(a) = u(a)}` where `t`, `u` are terms in one variable `x` over the alphabet
  `{x} ∪ S`, i.e. non-empty words built from `x` and constants of `S` by the product. This is the
  semigroup analogue of the group equation sets (inverses are not allowed, and constants may be
  adjacent or absent, which is the same as allowing `g_i` to be empty in the group formula).
- The Zariski topology is `TopologicalSpace.generateFrom` of the complements of these equation
  sets, i.e. the least topology in which they are all closed.
- A Hausdorff semigroup topology is a T2 topology making multiplication continuous
  (`ContinuousMul`). The Hausdorff–Markov topology is the intersection of all of them: a set is
  open in it exactly when it is open in every Hausdorff semigroup topology. In Mathlib's order on
  `TopologicalSpace` (finer is smaller) this intersection is `sSup`, not `sInf`.
- "Countable" is Mathlib's `Countable`, which includes finite semigroups.
-/

namespace OMA.S_mo_512457

/-- Terms in one variable `x` over the alphabet `{x} ∪ S` for a semigroup-like type `S`:
non-empty words built from `x` and the constants of `S` by the binary product. -/
inductive SgTerm (S : Type) : Type where
  | var : SgTerm S
  | const : S → SgTerm S
  | mul : SgTerm S → SgTerm S → SgTerm S

/-- Value of a term at `a`, substituting `a` for the variable `x`. -/
def SgTerm.eval {S : Type} [Mul S] : SgTerm S → S → S
  | .var, a => a
  | .const b, _ => b
  | .mul t u, a => t.eval a * u.eval a

/-- The Zariski topology on a semigroup `S`: the least topology in which every equation set
`{a | t(a) = u(a)}`, for terms `t` and `u` as above, is closed. -/
def zariskiTop (S : Type) [Mul S] : TopologicalSpace S :=
  TopologicalSpace.generateFrom
    {U | ∃ t u : SgTerm S, U = {a : S | t.eval a = u.eval a}ᶜ}

/-- The Hausdorff–Markov topology on a semigroup `S`: the intersection of all Hausdorff
(T2) topologies on `S` making multiplication continuous (`sSup` in Mathlib's order, where
finer topologies are smaller). -/
def hausdorffMarkovTop (S : Type) [Mul S] : TopologicalSpace S :=
  sSup {T : TopologicalSpace S | @T2Space S T ∧ @ContinuousMul S T _}

/-- There is a countable semigroup whose Zariski topology differs from its Hausdorff–Markov
topology. -/
theorem main :
    ∃ (S : Type) (_ : Semigroup S), Countable S ∧ zariskiTop S ≠ hausdorffMarkovTop S := by
  sorry

end OMA.S_mo_512457
