import Mathlib
import AbcConjecture.Foundations.Statement.AbcConjecture

/-!
# Consecutive powerful numbers, conditional on the abc conjecture

Everything here takes `habc : AbcFoundations.AbcConjecture` as an explicit hypothesis.
The engine is the abc triple `1 + (n - 1) * (n + 1) = n ^ 2`.

* `radical_consecutive_lower_bound_of_abc`: `rad ((n-1) n (n+1)) ≥ C n ^ (2 - ε)`.
* `powerful_cofactor_growth_of_abc`: if `(n-1) n (n+1) = u * v` with `v` powerful, then
  `u ≥ C n ^ (1 - ε)`.
* `powerful_consecutive_product_finite_of_abc`: only finitely many such products are powerful.
* `consecutive_powerful_triples_finite_of_abc`: the finiteness form of Erdos-Mollin-Walsh.
-/

namespace ConsecutivePowerful

open UniqueFactorizationMonoid

/-- A positive natural number is powerful if every prime dividing it divides it twice. -/
def IsPowerful (m : ℕ) : Prop := 0 < m ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m → p ^ 2 ∣ m

/-- The square of the radical of a powerful number divides the number. -/
theorem IsPowerful.radical_sq_dvd {m : ℕ} (hm : IsPowerful m) : radical m ^ 2 ∣ m := by
  have hm0 : m ≠ 0 := hm.1.ne'
  rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  exact (hpp.pow_dvd_iff_le_factorization hm0).1
    (hm.2 p hpp (Nat.dvd_of_mem_primeFactors hp))

theorem IsPowerful.mul {a b : ℕ} (ha : IsPowerful a) (hb : IsPowerful b) :
    IsPowerful (a * b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp h => ?_⟩
  rcases hp.dvd_mul.1 h with h | h
  · exact (ha.2 p hp h).mul_right b
  · exact (hb.2 p hp h).mul_left a

theorem isPowerful_pow {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) : IsPowerful (m ^ k) :=
  ⟨pow_pos hm k, fun _ hp h =>
    (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2).trans (pow_dvd_pow m hk)⟩

/-- The radical of the abc triple `(1, (n-1)(n+1), n^2)`. -/
theorem radical_triple (n : ℕ) (hn : 2 ≤ n) :
    radical (1 * ((n - 1) * (n + 1)) * n ^ 2) = radical ((n - 1) * n * (n + 1)) := by
  have h1 : n - 1 ≠ 0 := by omega
  have h2 : n ≠ 0 := by omega
  have h3 : n + 1 ≠ 0 := by omega
  have h : (1 * ((n - 1) * (n + 1)) * n ^ 2).primeFactors
      = ((n - 1) * n * (n + 1)).primeFactors := by
    rw [one_mul, Nat.primeFactors_mul (mul_ne_zero h1 h3) (pow_ne_zero 2 h2),
      Nat.primeFactors_mul h1 h3, Nat.primeFactors_pow n two_ne_zero,
      Nat.primeFactors_mul (mul_ne_zero h1 h2) h3, Nat.primeFactors_mul h1 h2,
      Finset.union_right_comm]
  rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors, h]

theorem one_add_pred_mul_succ (n : ℕ) (hn : 2 ≤ n) : 1 + (n - 1) * (n + 1) = n ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

/-- **Radical lower bound for three consecutive integers.** Under abc, for every `ε > 0` there is
`C > 0` with `C * n ^ (2 - ε) ≤ rad ((n - 1) * n * (n + 1))` for all `n ≥ 2`. -/
theorem radical_consecutive_lower_bound_of_abc (habc : AbcFoundations.AbcConjecture)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      C * (n : ℝ) ^ (2 - ε) ≤ ((radical ((n - 1) * n * (n + 1)) : ℕ) : ℝ) := by
  obtain ⟨K, hK⟩ := habc (ε / 2) (by positivity)
  have hs : 0 < 1 + ε / 2 := by positivity
  have hM : 0 < max K 1 := lt_max_of_lt_right one_pos
  refine ⟨((max K 1)⁻¹) ^ (1 + ε / 2)⁻¹, by positivity, fun n hn => ?_⟩
  have h := hK 1 ((n - 1) * (n + 1)) (n ^ 2) one_pos
    (Nat.mul_pos (by omega) (by omega)) (one_add_pred_mul_succ n hn) (Nat.coprime_one_left _)
  rw [radical_triple n hn] at h
  generalize radical ((n - 1) * n * (n + 1)) = R at h ⊢
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hs,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    inv_mul_cancel₀ hs.ne', Real.rpow_one, ← Real.rpow_mul hn0, inv_mul_le_iff₀ hM]
  calc (n : ℝ) ^ ((2 - ε) * (1 + ε / 2)) ≤ (n : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by nlinarith [sq_nonneg ε])
    _ = ((n ^ 2 : ℕ) : ℝ) := by rw [Real.rpow_two]; push_cast; rfl
    _ ≤ K * (R : ℝ) ^ (1 + ε / 2) := h
    _ ≤ max K 1 * (R : ℝ) ^ (1 + ε / 2) := by gcongr; exact le_max_left _ _

theorem consecutive_product_eq (n : ℕ) (hn : 2 ≤ n) :
    (n - 1) * n * (n + 1) = n * (n ^ 2 - 1) := by
  rw [← one_add_pred_mul_succ n hn, Nat.add_sub_cancel_left]
  ring

/-- The same bound in the form `rad (n * (n ^ 2 - 1))`. -/
theorem radical_mul_sq_sub_one_lower_bound_of_abc (habc : AbcFoundations.AbcConjecture)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      C * (n : ℝ) ^ (2 - ε) ≤ ((radical (n * (n ^ 2 - 1)) : ℕ) : ℝ) := by
  obtain ⟨C, hC, h⟩ := radical_consecutive_lower_bound_of_abc habc ε hε
  exact ⟨C, hC, fun n hn => consecutive_product_eq n hn ▸ h n hn⟩

/-- **Radical lower bound for `n ^ 2 - 1`**, in product form. -/
theorem radical_sq_sub_one_mul_radical_lower_bound_of_abc
    (habc : AbcFoundations.AbcConjecture) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      C * (n : ℝ) ^ (2 - ε) ≤ ((radical (n ^ 2 - 1) : ℕ) : ℝ) * ((radical n : ℕ) : ℝ) := by
  obtain ⟨C, hC, h⟩ := radical_mul_sq_sub_one_lower_bound_of_abc habc ε hε
  refine ⟨C, hC, fun n hn => (h n hn).trans ?_⟩
  have hle : radical (n * (n ^ 2 - 1)) ≤ radical (n ^ 2 - 1) * radical n := by
    rw [mul_comm (radical (n ^ 2 - 1))]
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd
  exact_mod_cast hle

/-- If `v` is powerful then `rad (u * v) ^ 2 ≤ u * (u * v)`. -/
theorem radical_mul_sq_le {u v : ℕ} (hu : 0 < u) (hv : IsPowerful v) :
    radical (u * v) ^ 2 ≤ u * (u * v) := by
  have h : radical (u * v) ^ 2 ∣ u ^ 2 * v :=
    (pow_dvd_pow_of_dvd radical_mul_dvd 2).trans (by
      rw [mul_pow]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd radical_dvd_self 2) hv.radical_sq_dvd)
  calc radical (u * v) ^ 2 ≤ u ^ 2 * v := Nat.le_of_dvd (Nat.mul_pos (pow_pos hu 2) hv.1) h
    _ = u * (u * v) := by ring

/-- **Growth of the non-powerful part.** Under abc, if `(n - 1) * n * (n + 1) = u * v` with `v`
powerful, then `u ≥ C * n ^ (1 - ε)`. Taking `v` to be the largest square divisor, this bounds
the squarefree part of `n ^ 3 - n` from below. -/
theorem powerful_cofactor_growth_of_abc (habc : AbcFoundations.AbcConjecture)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n u v : ℕ, 2 ≤ n → (n - 1) * n * (n + 1) = u * v → IsPowerful v →
      C * (n : ℝ) ^ (1 - ε) ≤ (u : ℝ) := by
  obtain ⟨C, hC, h⟩ := radical_consecutive_lower_bound_of_abc habc (ε / 2) (by positivity)
  refine ⟨C ^ 2, by positivity, fun n u v hn huv hv => ?_⟩
  have hprod : 0 < u * v := huv ▸ Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hu : 0 < u := Nat.pos_of_mul_pos_right hprod
  have hcube : u * v ≤ n ^ 3 := by
    rw [← huv, consecutive_product_eq n hn, pow_succ' n 2]
    exact Nat.mul_le_mul_left n (Nat.sub_le _ _)
  have hR : ((radical (u * v) : ℕ) : ℝ) ^ 2 ≤ (u : ℝ) * (n : ℝ) ^ 3 := by
    exact_mod_cast (radical_mul_sq_le hu hv).trans (Nat.mul_le_mul_left u hcube)
  have h1 := h n hn
  rw [huv] at h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 : (C * (n : ℝ) ^ (2 - ε / 2)) ^ 2 ≤ (u : ℝ) * (n : ℝ) ^ 3 :=
    (pow_le_pow_left₀ (by positivity) h1 2).trans hR
  have h3 : (C * (n : ℝ) ^ (2 - ε / 2)) ^ 2 = C ^ 2 * (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ 3 := by
    rw [mul_pow, mul_assoc, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add_natCast hn0.ne']
    congr 2
    push_cast
    ring
  rw [h3] at h2
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- Under abc, `(n - 1) * n * (n + 1)` is powerful for only finitely many `n ≥ 2`. -/
theorem powerful_consecutive_product_finite_of_abc (habc : AbcFoundations.AbcConjecture) :
    Set.Finite {n : ℕ | 2 ≤ n ∧ IsPowerful ((n - 1) * n * (n + 1))} := by
  obtain ⟨C, hC, h⟩ := powerful_cofactor_growth_of_abc habc (1 / 2) (by norm_num)
  refine (Set.finite_Iic ⌊(1 / C) ^ 2⌋₊).subset ?_
  rintro n ⟨hn, hp⟩
  have h1 := h n 1 _ hn (one_mul _).symm hp
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Nat.cast_one,
    ← le_div_iff₀' hC] at h1
  exact Nat.le_floor ((Real.sqrt_le_left (by positivity)).1 h1)

/-- **Erdos-Mollin-Walsh, finiteness form, from abc.** There are only finitely many triples of
consecutive powerful numbers. -/
theorem consecutive_powerful_triples_finite_of_abc (habc : AbcFoundations.AbcConjecture) :
    Set.Finite {n : ℕ | 2 ≤ n ∧ IsPowerful (n - 1) ∧ IsPowerful n ∧ IsPowerful (n + 1)} :=
  (powerful_consecutive_product_finite_of_abc habc).subset
    fun _ ⟨hn, h1, h2, h3⟩ => ⟨hn, (h1.mul h2).mul h3⟩

/-- Under abc, `(n - 1) * n * (n + 1)` is a perfect power (any exponent `k ≥ 2`, uniformly in `k`)
for only finitely many `n ≥ 2`. -/
theorem consecutive_product_perfect_power_finite_of_abc (habc : AbcFoundations.AbcConjecture) :
    Set.Finite {n : ℕ | 2 ≤ n ∧ ∃ k m : ℕ, 2 ≤ k ∧ (n - 1) * n * (n + 1) = m ^ k} := by
  refine (powerful_consecutive_product_finite_of_abc habc).subset ?_
  rintro n ⟨hn, k, m, hk, h⟩
  have hpos : 0 < m ^ k := h ▸ Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_pow (by omega)] at hpos
    exact hpos.false
  exact ⟨hn, h ▸ isPowerful_pow hm hk⟩

end ConsecutivePowerful

#print axioms ConsecutivePowerful.IsPowerful.radical_sq_dvd
#print axioms ConsecutivePowerful.IsPowerful.mul
#print axioms ConsecutivePowerful.isPowerful_pow
#print axioms ConsecutivePowerful.radical_triple
#print axioms ConsecutivePowerful.one_add_pred_mul_succ
#print axioms ConsecutivePowerful.radical_consecutive_lower_bound_of_abc
#print axioms ConsecutivePowerful.consecutive_product_eq
#print axioms ConsecutivePowerful.radical_mul_sq_sub_one_lower_bound_of_abc
#print axioms ConsecutivePowerful.radical_sq_sub_one_mul_radical_lower_bound_of_abc
#print axioms ConsecutivePowerful.radical_mul_sq_le
#print axioms ConsecutivePowerful.powerful_cofactor_growth_of_abc
#print axioms ConsecutivePowerful.powerful_consecutive_product_finite_of_abc
#print axioms ConsecutivePowerful.consecutive_powerful_triples_finite_of_abc
#print axioms ConsecutivePowerful.consecutive_product_perfect_power_finite_of_abc
