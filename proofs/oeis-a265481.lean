import OMAStatements.S_oeis_a265481

/-!
# A265481: the conjecture is false

`k = 11071` satisfies `11071 % 7 = 4` (OEIS term a(17), noted there by Robert Price), and
`N = 9^11071 - 3^11071 - 1` is prime. Primality is certified by an `N+1` test: `N + 1 = 3^k (3^k - 1)`
has the fully factored part `3^k > sqrt N`. For `z = 2 + sqrt 3` (a unit of norm 1) the kernel checks
`z^(3^(2k)) = z^(3^k)` and that `z^(3^(2k-1)) - z^(3^(k-1))` is invertible modulo `N`. For every prime
`p` dividing `N` this forces `3^k` to divide `p^2 - 1`, so `p >= 3^k > sqrt N`.
-/

namespace A265481Disproof

open Polynomial

/-- One cube of `a + b * sqrt d` modulo `n`, as a pair of naturals. -/
def cubeP (n d : ℕ) (w : ℕ × ℕ) : ℕ × ℕ :=
  (w.1 * ((w.1 * w.1 % n + 3 * d * (w.2 * w.2 % n)) % n) % n,
   w.2 * ((3 * (w.1 * w.1 % n) + d * (w.2 * w.2 % n)) % n) % n)

/-- Forces evaluation of `x` and `y` (in the kernel) before returning `r`. -/
def force (x y : ℕ) (r : ℕ × ℕ) : ℕ × ℕ := if x + y = 0 then r else r

theorem force_eq (x y : ℕ) (r : ℕ × ℕ) : force x y r = r := by
  unfold force; split <;> rfl

/-- `j` successive cubings. -/
def iterP (n d : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, w => w
  | j + 1, w => force (cubeP n d w).1 (cubeP n d w).2 (iterP n d j (cubeP n d w))

/-- The primality certificate (an `N+1` test with the fully factored part `3^k`). -/
def certB (N d k a0 b0 : ℕ) : Bool :=
  let W1 := iterP N d (k - 1) (a0, b0)
  let W2 := cubeP N d W1
  let W3 := iterP N d (k - 1) W2
  let W4 := cubeP N d W3
  let u := (W3.1 + N - W1.1) % N
  let v := (W3.2 + N - W1.2) % N
  (W4.1 == W2.1) && (W4.2 == W2.2) && Nat.ble W1.1 N && Nat.ble W1.2 N &&
    (Nat.gcd ((u * u % N + d * N - d * (v * v % N)) % N) N == 1) &&
    (N % 2 == 1) && (N % 3 == 2) && (Nat.gcd d N == 1) && (a0 * a0 == d * (b0 * b0) + 1)

section Alg

variable {R : Type*} [CommRing R]

/-- The image of a pair `(a, b)` as `a + b * s`. -/
def phi (s : R) (w : ℕ × ℕ) : R := (w.1 : R) + (w.2 : R) * s

theorem cast_mod {n : ℕ} (hn : (n : R) = 0) (x : ℕ) : ((x % n : ℕ) : R) = x := by
  conv_rhs => rw [← Nat.mod_add_div x n]
  push_cast
  rw [hn]; ring

theorem phi_cube {n d : ℕ} {s : R} (hn : (n : R) = 0) (hs : s ^ 2 = d) (w : ℕ × ℕ) :
    phi s (cubeP n d w) = phi s w ^ 3 := by
  obtain ⟨a, b⟩ := w
  simp only [phi, cubeP, cast_mod hn, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  linear_combination (-(3 * (a : R) * (b : R) ^ 2 + (b : R) ^ 3 * s)) * hs

theorem phi_iter {n d : ℕ} {s : R} (hn : (n : R) = 0) (hs : s ^ 2 = d) :
    ∀ (j : ℕ) (w : ℕ × ℕ), phi s (iterP n d j w) = phi s w ^ (3 ^ j)
  | 0, w => by simp [iterP]
  | j + 1, w => by
    rw [iterP, force_eq, phi_iter hn hs j, phi_cube hn hs, ← pow_mul, pow_succ']

theorem frob_sq (p : ℕ) [hp : Fact p.Prime] [CharP R p] (hp2 : p ≠ 2) (d a b : ℕ) (s : R)
    (hs : s ^ 2 = d) (hd : (d : ZMod p) ≠ 0) : ((a : R) + b * s) ^ (p ^ 2) = a + b * s := by
  have hnat : ∀ c : ℕ, (c : R) ^ p = c := by
    intro c
    calc (c : R) ^ p = (ZMod.castHom (dvd_refl p) R (c : ZMod p)) ^ p := by rw [map_natCast]
      _ = ZMod.castHom (dvd_refl p) R ((c : ZMod p) ^ p) := by rw [map_pow]
      _ = c := by rw [ZMod.pow_card, map_natCast]
  obtain ⟨ε, hεdef⟩ : ∃ ε : R, ε = (d : R) ^ (p / 2) := ⟨_, rfl⟩
  have hε : ε = 1 ∨ ε = -1 := by
    have hcast : ε = ZMod.castHom (dvd_refl p) R ((d : ZMod p) ^ (p / 2)) := by
      rw [map_pow, map_natCast, hεdef]
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hd with h | h
    · left; rw [hcast, h, map_one]
    · right; rw [hcast, h, map_neg, map_one]
  have hodd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  have hsp : s ^ p = ε * s := by
    have hp' : p = 2 * (p / 2) + 1 := by omega
    rw [hp', pow_succ, pow_mul, hs, hεdef]
  have hεp : ε ^ p = ε := by
    rcases hε with h | h
    · rw [h, one_pow]
    · rw [h]; exact Odd.neg_one_pow (Nat.odd_iff.2 hodd)
  have hεε : ε * ε = 1 := by
    rcases hε with h | h <;> rw [h] <;> ring
  rw [sq, pow_mul]
  have h1 : ((a : R) + b * s) ^ p = a + b * (ε * s) := by
    rw [add_pow_char, mul_pow, hnat, hnat, hsp]
  rw [h1, add_pow_char, mul_pow, mul_pow, hnat, hnat, hεp, hsp]
  linear_combination (b : R) * s * hεε

theorem exp_aux (x y : ℕ) (hx : 1 ≤ x) : (x - 1) * y + y = x * y := by
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 1 := ⟨x - 1, by omega⟩
  rw [Nat.add_sub_cancel]; ring

theorem key_alg [Nontrivial R] (p : ℕ) [hp : Fact p.Prime] [CharP R p] (hp2 : p ≠ 2)
    (N d k a0 b0 : ℕ) (hk : 2 ≤ k) (s : R) (hs : s ^ 2 = d) (hN : (N : R) = 0)
    (hd : (d : ZMod p) ≠ 0) (hc : certB N d k a0 b0 = true) : 3 ^ k ∣ p ^ 2 - 1 := by
  simp only [certB, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h4a, h4b⟩, hb1⟩, hb2⟩, hg⟩, hN2⟩, -⟩, -⟩, hnorm⟩ := hc
  have hNpos : 0 < N := by omega
  have hpN : p ∣ N := (CharP.cast_eq_zero_iff R p N).1 hN
  set W1 := iterP N d (k - 1) (a0, b0) with hW1
  set W2 := cubeP N d W1 with hW2
  set W3 := iterP N d (k - 1) W2 with hW3
  set W4 := cubeP N d W3 with hW4
  set e := 3 ^ (k - 1) with he
  set x := 3 ^ k with hxdef
  have hx : x = 3 * e := by rw [hxdef, he, ← pow_succ']; congr 1; omega
  have hx1 : 1 ≤ x := Nat.one_le_pow _ _ (by norm_num)
  set z : R := (a0 : R) + b0 * s with hz
  have hp1 : phi s W1 = z ^ e := by rw [hW1, phi_iter hN hs]; rfl
  have hp2' : phi s W2 = z ^ x := by
    rw [hW2, phi_cube hN hs, hp1, ← pow_mul, hx, mul_comm]
  have hp3 : phi s W3 = z ^ (x * e) := by rw [hW3, phi_iter hN hs, hp2', ← pow_mul]
  have hp4 : phi s W4 = z ^ (x * x) := by
    rw [hW4, phi_cube hN hs, hp3, ← pow_mul]; congr 1; rw [hx]; ring
  have h42 : W4 = W2 := Prod.ext h4a h4b
  have hzz : z ^ (x * x) = z ^ x := by rw [← hp4, ← hp2', h42]
  -- the unit condition
  have hU : IsUnit (z ^ (x * e) - z ^ e) := by
    set u := (W3.1 + N - W1.1) % N with hudef
    set v := (W3.2 + N - W1.2) % N with hvdef
    have hu : (u : R) = W3.1 - W1.1 := by
      rw [hudef, cast_mod hN, Nat.cast_sub (by omega), Nat.cast_add, hN]; ring
    have hv : (v : R) = W3.2 - W1.2 := by
      rw [hvdef, cast_mod hN, Nat.cast_sub (by omega), Nat.cast_add, hN]; ring
    have hUeq : z ^ (x * e) - z ^ e = u + v * s := by
      rw [← hp3, ← hp1, hu, hv]; simp only [phi]; ring
    set m := (u * u % N + d * N - d * (v * v % N)) % N with hm
    have hle : d * (v * v % N) ≤ u * u % N + d * N :=
      le_add_left (Nat.mul_le_mul_left _ (Nat.mod_lt _ hNpos).le)
    have hmR : (m : R) = u * u - d * (v * v) := by
      rw [hm, cast_mod hN, Nat.cast_sub hle]
      push_cast
      simp only [cast_mod hN, hN, Nat.cast_pow, Nat.cast_mul]
      ring
    have hmunit : IsUnit (m : R) := by
      have hm0 : (m : ZMod p) ≠ 0 := by
        intro h0
        rw [ZMod.natCast_eq_zero_iff] at h0
        have h' : p ∣ Nat.gcd m N := Nat.dvd_gcd h0 hpN
        rw [hg] at h'
        exact hp.out.one_lt.ne' (Nat.dvd_one.1 h')
      have h' := (Ne.isUnit hm0).map (ZMod.castHom (dvd_refl p) R)
      rwa [map_natCast] at h'
    have hprod : ((u : R) + v * s) * (u - v * s) = m := by
      rw [hmR]; linear_combination (-((v : R) ^ 2)) * hs
    rw [hUeq]
    exact isUnit_of_mul_isUnit_left (hprod ▸ hmunit)
  -- the unit z
  have hz1 : z * ((a0 : R) - b0 * s) = 1 := by
    have hn' : (a0 : R) * a0 = d * (b0 * b0) + 1 := by
      have h' := congrArg (Nat.cast : ℕ → R) hnorm
      push_cast at h'
      exact h'
    rw [hz]; linear_combination hn' - (b0 : R) ^ 2 * hs
  let Z : Rˣ := Units.mkOfMulEqOne z _ hz1
  have hZpow : ∀ n : ℕ, ((Z ^ n : Rˣ) : R) = z ^ n := fun n => by
    rw [Units.val_pow_eq_pow_val, Units.val_mkOfMulEqOne]
  have hZzz : Z ^ (x * x) = Z ^ x := Units.ext (by rw [hZpow, hZpow, hzz])
  have hβ1 : (Z ^ (x - 1)) ^ x = 1 := by
    have h' : (Z ^ (x - 1)) ^ x * Z ^ x = 1 * Z ^ x := by
      rw [one_mul, ← pow_mul, ← pow_add, exp_aux x x hx1, hZzz]
    exact mul_right_cancel h'
  have hβ2 : ¬ (Z ^ (x - 1)) ^ e = 1 := by
    intro h
    have h' : Z ^ (x * e) = Z ^ e := by
      rw [← exp_aux x e hx1, pow_add, pow_mul, h, one_mul]
    have h0 : z ^ (x * e) - z ^ e = 0 := by rw [← hZpow, ← hZpow, h', sub_self]
    rw [h0] at hU
    exact not_isUnit_zero hU
  have hord : orderOf (Z ^ (x - 1)) = x := by
    have h1 : ¬ (Z ^ (x - 1)) ^ (3 ^ (k - 1)) = 1 := hβ2
    have h2 : (Z ^ (x - 1)) ^ (3 ^ (k - 1 + 1)) = 1 := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; exact hβ1
    rw [orderOf_eq_prime_pow h1 h2, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hfrob : z ^ (p ^ 2) = z := frob_sq p hp2 d a0 b0 s hs hd
  have hZp : Z ^ (p ^ 2) = Z := Units.ext (by rw [hZpow, hfrob, Units.val_mkOfMulEqOne])
  have hβp : (Z ^ (x - 1)) ^ (p ^ 2 - 1) = 1 := by
    have h' : (Z ^ (x - 1)) ^ (p ^ 2 - 1) * Z ^ (x - 1) = 1 * Z ^ (x - 1) := by
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos), ← pow_mul,
        mul_comm (x - 1) (p ^ 2), pow_mul, hZp]
    exact mul_right_cancel h'
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hβp

end Alg

theorem nt_bound (k p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h : 3 ^ k ∣ p ^ 2 - 1) :
    3 ^ k ≤ p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [show (q + 1) ^ 2 = q * (q + 2) + 1 by ring, Nat.add_sub_cancel, Nat.add_sub_cancel]
  rw [hfac] at h
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have h0 : p % 3 ≠ 0 := by
      intro h0
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3p).symm
    omega
  rcases hmod with h1 | h1
  · have hcop : Nat.Coprime (3 ^ k) (p + 1) := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      omega
    have hd := hcop.dvd_of_dvd_mul_right h
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have hcop : Nat.Coprime (3 ^ k) (p - 1) := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      omega
    have hd := hcop.dvd_of_dvd_mul_left h
    obtain ⟨j, hj⟩ := hd
    have h3odd : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    rcases j with _ | _ | j
    · omega
    · simp only [zero_add, mul_one] at hj; omega
    · have : 3 ^ k * 2 ≤ 3 ^ k * (j + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega

open Polynomial in
theorem prime_of_cert (N d k a0 b0 : ℕ) (hk : 2 ≤ k) (hlt : N < 3 ^ k * 3 ^ k)
    (hc : certB N d k a0 b0 = true) : N.Prime := by
  have hc' := hc
  simp only [certB, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, h2⟩, h3⟩, hdN⟩, -⟩ := hc'
  by_contra hnp
  have hN1 : N ≠ 1 := by omega
  have hN0 : 0 < N := by omega
  have hp : N.minFac.Prime := Nat.minFac_prime hN1
  haveI := Fact.mk hp
  have hpN : N.minFac ∣ N := Nat.minFac_dvd N
  have hp2 : N.minFac ≠ 2 := by intro h; rw [h] at hpN; omega
  have hp3 : N.minFac ≠ 3 := by intro h; rw [h] at hpN; omega
  have hd : (d : ZMod N.minFac) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h' := Nat.dvd_gcd h0 hpN
    rw [hdN] at h'
    exact hp.one_lt.ne' (Nat.dvd_one.1 h')
  have hf : (X ^ 2 - C (d : ZMod N.minFac)).degree ≠ 0 := by
    rw [degree_X_pow_sub_C (by norm_num)]; norm_num
  haveI : Nontrivial (AdjoinRoot (X ^ 2 - C (d : ZMod N.minFac))) := AdjoinRoot.nontrivial _ hf
  haveI : CharP (AdjoinRoot (X ^ 2 - C (d : ZMod N.minFac))) N.minFac :=
    charP_of_injective_algebraMap (by
      rw [AdjoinRoot.algebraMap_eq]; exact AdjoinRoot.of.injective_of_degree_ne_zero hf) _
  have hs : (AdjoinRoot.root (X ^ 2 - C (d : ZMod N.minFac))) ^ 2 =
      ((d : ℕ) : AdjoinRoot (X ^ 2 - C (d : ZMod N.minFac))) := by
    have h' := AdjoinRoot.eval₂_root (X ^ 2 - C (d : ZMod N.minFac))
    simp only [eval₂_sub, eval₂_X_pow, eval₂_natCast, map_natCast] at h'
    exact sub_eq_zero.1 h'
  have hNR : ((N : ℕ) : AdjoinRoot (X ^ 2 - C (d : ZMod N.minFac))) = 0 :=
    (CharP.cast_eq_zero_iff _ N.minFac N).2 hpN
  have hdiv := key_alg N.minFac hp2 N d k a0 b0 hk _ hs hNR hd hc
  have hle := nt_bound k N.minFac hp hp2 hp3 hdiv
  have hsq : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self hN0 hnp
  have hmul : 3 ^ k * 3 ^ k ≤ N.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul hle hle
  exact absurd (lt_of_lt_of_le hlt (hmul.trans hsq)) (lt_irrefl N)

theorem hlt_gen (k : ℕ) : 9 ^ k - 3 ^ k - 1 < 3 ^ k * 3 ^ k := by
  have h9 : 9 ^ k = 3 ^ k * 3 ^ k := by rw [show (9 : ℕ) = 3 * 3 by norm_num, mul_pow]
  have hpos : 0 < 9 ^ k := by positivity
  calc 9 ^ k - 3 ^ k - 1 < 9 ^ k :=
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpos (by positivity))
    _ = 3 ^ k * 3 ^ k := h9

/-- The certificate for `k = 11071`, checked by the kernel (GMP-accelerated `Nat` arithmetic). -/
theorem cert11071 : certB (9 ^ 11071 - 3 ^ 11071 - 1) 3 11071 2 1 = true := by decide +kernel

theorem prime11071 : (9 ^ 11071 - 3 ^ 11071 - 1).Prime :=
  prime_of_cert _ 3 11071 2 1 (by norm_num) (hlt_gen 11071) cert11071

end A265481Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a265481.main) := by
  intro h
  exact (h 11071 (by norm_num) A265481Disproof.prime11071).1 (by norm_num)
