import Mathlib
import AbcConjecture.Foundations.Statement.AbcConjecture

/-!
# Silverman (1988): the ABC conjecture gives infinitely many non-Wieferich primes

For every base `a ≥ 2`, the ABC conjecture implies that infinitely many primes `p` satisfy
`¬ p ^ 2 ∣ a ^ (p - 1) - 1`. The ABC conjecture is an explicit hypothesis of each theorem.

Reference: J. H. Silverman, *Wieferich's criterion and the abc-conjecture*,
J. Number Theory 30 (1988), 226-237.
-/

namespace NonWieferichPrimes

open UniqueFactorizationMonoid

/-- If `p` divides `a ^ n - 1` exactly once, then `p` is not a Wieferich prime to base `a`.
Modulo `p ^ 2`, both `a ^ (n * p)` and `a ^ (n * (p - 1))` would be `1`, hence so would `a ^ n`. -/
theorem not_sq_dvd_of_exact_dvd {a n p : ℕ} (ha : 0 < a) (hp : p.Prime)
    (h1 : p ∣ a ^ n - 1) (h2 : ¬ p ^ 2 ∣ a ^ n - 1) :
    ¬ p ^ 2 ∣ a ^ (p - 1) - 1 := by
  intro hw
  apply h2
  have hpos : ∀ k, 1 ≤ a ^ k := fun k => Nat.one_le_pow _ _ ha
  have hn : ((p : ℤ)) ∣ (a : ℤ) ^ n - 1 := by
    have := Int.natCast_dvd_natCast.mpr h1
    rwa [Nat.cast_sub (hpos n), Nat.cast_pow, Nat.cast_one] at this
  have hw' : ((p : ℤ)) ^ 2 ∣ (a : ℤ) ^ (p - 1) - 1 := by
    have := Int.natCast_dvd_natCast.mpr hw
    rwa [Nat.cast_sub (hpos _), Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at this
  have e1 : ((p : ℤ)) ^ 2 ∣ ((a : ℤ) ^ n) ^ p - 1 := by
    simpa using dvd_sub_pow_of_dvd_sub hn 1
  have e2 : ((p : ℤ)) ^ 2 ∣ ((a : ℤ) ^ (p - 1)) ^ n - 1 :=
    hw'.trans (by simpa using sub_dvd_pow_sub_pow ((a : ℤ) ^ (p - 1)) 1 n)
  have key : ((a : ℤ) ^ n) ^ p = ((a : ℤ) ^ (p - 1)) ^ n * (a : ℤ) ^ n := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
    rw [Nat.add_sub_cancel]
    ring
  have e3 : ((p : ℤ)) ^ 2 ∣ (a : ℤ) ^ n - 1 := by
    have h := dvd_sub e1 (e2.mul_right ((a : ℤ) ^ n))
    have e : ((a : ℤ) ^ n) ^ p - 1 - (((a : ℤ) ^ (p - 1)) ^ n - 1) * (a : ℤ) ^ n
        = (a : ℤ) ^ n - 1 := by
      rw [key]
      ring
    rwa [e] at h
  apply Int.natCast_dvd_natCast.mp
  rwa [Nat.cast_sub (hpos n), Nat.cast_pow, Nat.cast_pow, Nat.cast_one]

/-- The product of the primes dividing `m` exactly once. -/
def exactPart (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors with ¬ p ^ 2 ∣ m, p

/-- The square of the radical of `m` divides `exactPart m * m`. -/
theorem radical_sq_dvd (m : ℕ) : radical m ^ 2 ∣ exactPart m * m := by
  have h : ∏ p ∈ m.primeFactors, (if ¬ p ^ 2 ∣ m then p else p ^ 2) ∣ m := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hpq
      have hc : Nat.Coprime p q :=
        (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hpq
      apply Nat.coprime_iff_isRelPrime.mp
      dsimp only
      split_ifs
      · exact hc.pow 2 2
      · exact hc.pow_left 2
      · exact hc.pow_right 2
      · exact hc
    · intro p hp
      split_ifs with hs
      · exact hs
      · exact Nat.dvd_of_mem_primeFactors hp
  have e : radical m ^ 2
      = exactPart m * ∏ p ∈ m.primeFactors, (if ¬ p ^ 2 ∣ m then p else p ^ 2) := by
    rw [Nat.radical_eq_prod_primeFactors, exactPart, Finset.prod_filter,
      ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    split_ifs <;> ring
  rw [e]
  exact Nat.mul_dvd_mul_left _ h

/-- The radical attached to the triple `1 + (a ^ n - 1) = a ^ n`. -/
theorem radical_triple_sq_le {a n : ℕ} (ha : 2 ≤ a) (hn : n ≠ 0) :
    radical (1 * (a ^ n - 1) * a ^ n) ^ 2 ≤ a ^ 2 * exactPart (a ^ n - 1) * a ^ n := by
  have hlt : 1 < a ^ n := Nat.one_lt_pow hn ha
  have hm : 0 < a ^ n - 1 := Nat.sub_pos_of_lt hlt
  have hu : 0 < exactPart (a ^ n - 1) :=
    Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have h1 : radical (1 * (a ^ n - 1) * a ^ n) ∣ radical (a ^ n - 1) * a := by
    rw [one_mul]
    refine radical_mul_dvd.trans (Nat.mul_dvd_mul_left _ ?_)
    rw [radical_pow _ hn]
    exact radical_dvd_self
  have h2 : radical (1 * (a ^ n - 1) * a ^ n) ^ 2
      ∣ exactPart (a ^ n - 1) * (a ^ n - 1) * a ^ 2 := by
    refine (pow_dvd_pow_of_dvd h1 2).trans ?_
    rw [mul_pow]
    exact Nat.mul_dvd_mul_right (radical_sq_dvd _) _
  calc radical (1 * (a ^ n - 1) * a ^ n) ^ 2
      ≤ exactPart (a ^ n - 1) * (a ^ n - 1) * a ^ 2 := Nat.le_of_dvd (by positivity) h2
    _ ≤ exactPart (a ^ n - 1) * a ^ n * a ^ 2 := by gcongr; exact Nat.sub_le _ _
    _ = a ^ 2 * exactPart (a ^ n - 1) * a ^ n := by ring

/-- Under ABC, the product of the primes dividing `a ^ n - 1` exactly once is unbounded in `n`. -/
theorem exactPart_unbounded_of_abc (habc : AbcFoundations.AbcConjecture)
    {a : ℕ} (ha : 2 ≤ a) (B : ℕ) : ∃ n, n ≠ 0 ∧ B < exactPart (a ^ n - 1) := by
  by_contra! hB
  obtain ⟨K, hK⟩ := habc (1 / 4) (by norm_num)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (K ^ 8 * ((a : ℝ) ^ 2 * B) ^ 5)
    (show (1 : ℝ) < a by exact_mod_cast ha)
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have hn' := hn.trans_le (pow_le_pow_right₀ ha1 (Nat.le_succ n))
  have hlt : 1 < a ^ (n + 1) := Nat.one_lt_pow n.succ_ne_zero ha
  have h := hK 1 (a ^ (n + 1) - 1) (a ^ (n + 1)) one_pos (Nat.sub_pos_of_lt hlt)
    (by omega) (Nat.coprime_one_left _)
  have hR := (radical_triple_sq_le ha n.succ_ne_zero).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hB (n + 1) n.succ_ne_zero)))
  generalize radical (1 * (a ^ (n + 1) - 1) * a ^ (n + 1)) = R at h hR
  have hR' : (R : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 * B * (a : ℝ) ^ (n + 1) := by exact_mod_cast hR
  rw [Nat.cast_pow] at h
  have hN : (1 : ℝ) ≤ (a : ℝ) ^ (n + 1) := one_le_pow₀ ha1
  rw [Nat.succ_eq_add_one] at hn'
  generalize (a : ℝ) ^ (n + 1) = N at h hR' hN hn'
  have hx : ((R : ℝ) ^ (1 + 1 / 4 : ℝ)) ^ 8 = ((R : ℝ) ^ 2) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg R), ← pow_mul,
      ← Real.rpow_natCast]
    norm_num
  have h8 : N ^ 3 * N ^ 5 ≤ K ^ 8 * ((a : ℝ) ^ 2 * B) ^ 5 * N ^ 5 := by
    calc N ^ 3 * N ^ 5 = N ^ 8 := by ring
      _ ≤ (K * (R : ℝ) ^ (1 + 1 / 4 : ℝ)) ^ 8 := pow_le_pow_left₀ (by linarith) h 8
      _ = K ^ 8 * ((R : ℝ) ^ 2) ^ 5 := by rw [mul_pow, hx]
      _ ≤ K ^ 8 * ((a : ℝ) ^ 2 * B * N) ^ 5 := by gcongr
      _ = K ^ 8 * ((a : ℝ) ^ 2 * B) ^ 5 * N ^ 5 := by ring
  have h3 := le_of_mul_le_mul_right h8 (by positivity)
  have h1 : N ≤ N ^ 3 := le_self_pow₀ hN (by norm_num)
  linarith

/-- **Silverman's theorem.** ABC implies that for every base `a ≥ 2` there are infinitely many
primes `p` with `p ^ 2` not dividing `a ^ (p - 1) - 1`. -/
theorem infinitely_many_non_wieferich_primes_of_abc (habc : AbcFoundations.AbcConjecture)
    (a : ℕ) (ha : 2 ≤ a) :
    Set.Infinite {p : ℕ | Nat.Prime p ∧ ¬ p ^ 2 ∣ (a ^ (p - 1) - 1)} := by
  intro hfin
  obtain ⟨n, -, hn⟩ := exactPart_unbounded_of_abc habc ha (∏ p ∈ hfin.toFinset, p)
  refine absurd hn (not_lt.mpr ?_)
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp1
    exact hfin.mem_toFinset.mpr
      ⟨hpp, not_sq_dvd_of_exact_dvd (by omega) hpp (Nat.dvd_of_mem_primeFactors hp1) hp2⟩
  · intro p hp _
    exact (hfin.mem_toFinset.mp hp).1.one_le

/-- ABC implies that there are infinitely many non-Wieferich primes in the classical base 2. -/
theorem infinitely_many_non_wieferich_base2_of_abc (habc : AbcFoundations.AbcConjecture) :
    Set.Infinite {p : ℕ | Nat.Prime p ∧ ¬ p ^ 2 ∣ (2 ^ (p - 1) - 1)} :=
  infinitely_many_non_wieferich_primes_of_abc habc 2 le_rfl

end NonWieferichPrimes

#print axioms NonWieferichPrimes.infinitely_many_non_wieferich_primes_of_abc
#print axioms NonWieferichPrimes.infinitely_many_non_wieferich_base2_of_abc
