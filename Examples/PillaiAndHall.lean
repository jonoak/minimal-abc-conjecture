import Mathlib
import AbcConjecture.Foundations.Statement.AbcConjecture

/-!
# Pillai's conjecture (1931) and Hall's conjecture (1971) from the abc conjecture

Both theorems are conditional: they take `AbcFoundations.AbcConjecture` as a hypothesis.

* `pillai_finite_of_abc`: for `k ≠ 0`, only finitely many pairs of perfect powers differ by `k`.
  The exponents range over all `x, y ≥ 2`, including `x = y = 2`.
* `hall_conjecture_of_abc`: `|x ^ 3 - y ^ 2| ≥ C * x ^ (1 / 2 - ε)` whenever `x ^ 3 ≠ y ^ 2`.

The shared step is `abc_gcd_bound`, a form of abc for sums `A + n = B` that need not be coprime.
-/

open UniqueFactorizationMonoid

namespace PillaiAndHall

/-- abc for a sum `A + n = B` with no coprimality assumption. The common factor is absorbed by
the full factor `n` on the right. -/
theorem abc_gcd_bound (habc : AbcFoundations.AbcConjecture) (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ A B n u v : ℕ, 0 < A → 0 < n → A + n = B →
      radical A ≤ u → radical B ≤ v → (B : ℝ) ^ θ ≤ K * (u * v * n) := by
  obtain ⟨K, hK⟩ := habc (θ⁻¹ - 1) (sub_pos.2 ((one_lt_inv₀ h0).2 h1))
  have hL : (1 : ℝ) ≤ max K 1 := le_max_right _ _
  refine ⟨(max K 1) ^ θ, Real.one_le_rpow hL h0.le, ?_⟩
  intro A B n u v hA hn hAB hu hv
  have hgpos : 0 < Nat.gcd A n := Nat.gcd_pos_of_pos_left _ hA
  obtain ⟨a, c, hcop, hAa, hnc⟩ := Nat.exists_coprime A n
  generalize Nat.gcd A n = g at hgpos hAa hnc
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hAa; omega)
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hnc; omega)
  have hB : B = (a + c) * g := by rw [← hAB, hAa, hnc]; ring
  have hB0 : B ≠ 0 := by omega
  have hrad : radical (a * c * (a + c)) ≤ u * v * c := by
    have h2 : radical (a * c * (a + c)) ∣ radical A * c * radical B :=
      radical_mul_dvd.trans (mul_dvd_mul
        (radical_mul_dvd.trans (mul_dvd_mul
          (radical_dvd_radical ⟨g, hAa⟩ hA.ne') radical_dvd_self))
        (radical_dvd_radical ⟨g, hB⟩ hB0))
    have hpos : 0 < radical A * c * radical B :=
      Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero radical_ne_zero hc.ne') radical_ne_zero)
    calc radical (a * c * (a + c)) ≤ radical A * c * radical B := Nat.le_of_dvd hpos h2
      _ ≤ u * c * v := by gcongr
      _ = u * v * c := by ring
  have key := hK a c (a + c) ha hc rfl hcop
  have hexp : 1 + (θ⁻¹ - 1) = θ⁻¹ := by ring
  rw [hexp] at key
  have hradR : ((radical (a * c * (a + c)) : ℕ) : ℝ) ≤ (u * v * c : ℝ) := by exact_mod_cast hrad
  have hinv : 0 < θ⁻¹ := inv_pos.2 h0
  have key2 : ((a + c : ℕ) : ℝ) ≤ max K 1 * (u * v * c : ℝ) ^ θ⁻¹ :=
    key.trans (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (by positivity) hradR hinv.le)
      (by positivity) (by positivity))
  have hpow : ((a + c : ℕ) : ℝ) ^ θ ≤ (max K 1) ^ θ * (u * v * c) := by
    have := Real.rpow_le_rpow (by positivity) key2 h0.le
    rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      inv_mul_cancel₀ h0.ne', Real.rpow_one] at this
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hgpos
  have hgθ : (g : ℝ) ^ θ ≤ g := by
    simpa using Real.rpow_le_rpow_of_exponent_le hg1 h1.le
  calc (B : ℝ) ^ θ = ((a + c : ℕ) : ℝ) ^ θ * (g : ℝ) ^ θ := by
        rw [hB, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ ((max K 1) ^ θ * (u * v * c)) * g := by gcongr
    _ = (max K 1) ^ θ * (u * v * n) := by rw [hnc]; push_cast; ring

/-- The radical of a perfect power is at most its base. -/
theorem radical_pow_le {a : ℕ} (ha : 0 < a) (x : ℕ) : radical (a ^ x) ≤ a :=
  Nat.le_of_dvd ha (radical_pow_dvd.trans radical_dvd_self)

/-- If exponents are at least 2 and not both 2, then `(a * b) ^ 6 ≤ M ^ 5`. -/
theorem base_mul_pow_le {a b x y M : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hxy : 4 < x + y) (hA : a ^ x ≤ M) (hB : b ^ y ≤ M) : (a * b) ^ 6 ≤ M ^ 5 := by
  have aux : ∀ {c d : ℕ}, c ^ 2 ≤ M → d ^ 3 ≤ M → (c * d) ^ 6 ≤ M ^ 5 := by
    intro c d hc hd
    calc (c * d) ^ 6 = (c ^ 2) ^ 3 * (d ^ 3) ^ 2 := by ring
      _ ≤ M ^ 3 * M ^ 2 := by gcongr
      _ = M ^ 5 := by ring
  have pa : ∀ {i : ℕ}, i ≤ x → a ^ i ≤ M := fun h =>
    (Nat.pow_le_pow_right (by omega) h).trans hA
  have pb : ∀ {i : ℕ}, i ≤ y → b ^ i ≤ M := fun h =>
    (Nat.pow_le_pow_right (by omega) h).trans hB
  rcases Nat.lt_or_ge 2 x with h | h
  · rw [mul_comm]
    exact aux (pb hy) (pa h)
  · exact aux (pa hx) (pb (by omega))

/-- Perfect powers `A < B` with `B - A = n` fixed are bounded. -/
theorem perfect_power_bound (habc : AbcFoundations.AbcConjecture) (n : ℕ) (hn : 0 < n) :
    ∃ N : ℕ, ∀ a b x y : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ x → 2 ≤ y → a ^ x + n = b ^ y → b ^ y ≤ N := by
  obtain ⟨K, hK1, hK⟩ := abc_gcd_bound habc (11 / 12) (by norm_num) (by norm_num)
  refine ⟨max (n ^ 2) ⌈(K * n) ^ 12⌉₊, ?_⟩
  intro a b x y ha hb hx hy hab
  rcases Nat.lt_or_ge 4 (x + y) with hxy | hxy
  · refine le_trans ?_ (le_max_right _ _)
    have hA0 : 0 < a ^ x := Nat.pow_pos (by omega)
    have hB0 : 0 < b ^ y := Nat.pow_pos (by omega)
    have h6 := base_mul_pow_le ha hb hx hy hxy (by omega : a ^ x ≤ b ^ y) le_rfl
    have hk := hK _ _ n a b hA0 hn hab (radical_pow_le (by omega) x) (radical_pow_le (by omega) y)
    generalize b ^ y = M at *
    have hM : (0 : ℝ) < M := by exact_mod_cast hB0
    have h6' : ((a : ℝ) * b) ^ 6 ≤ (M : ℝ) ^ 5 := by exact_mod_cast h6
    have h12 : (M : ℝ) ^ 11 ≤ (K * (a * b * n)) ^ 12 := by
      have h := pow_le_pow_left₀ (by positivity) hk 12
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le] at h
      norm_num at h
      exact_mod_cast h
    have h11 : (M : ℝ) * (M : ℝ) ^ 10 ≤ (K * n) ^ 12 * (M : ℝ) ^ 10 := by
      calc (M : ℝ) * (M : ℝ) ^ 10 = (M : ℝ) ^ 11 := by ring
        _ ≤ (K * (a * b * n)) ^ 12 := h12
        _ = (K * n) ^ 12 * (((a : ℝ) * b) ^ 6) ^ 2 := by ring
        _ ≤ (K * n) ^ 12 * ((M : ℝ) ^ 5) ^ 2 := by gcongr
        _ = (K * n) ^ 12 * (M : ℝ) ^ 10 := by ring
    have hfin : (M : ℝ) ≤ (K * n) ^ 12 := le_of_mul_le_mul_right h11 (by positivity)
    exact_mod_cast hfin.trans (Nat.le_ceil _)
  · refine le_trans ?_ (le_max_left _ _)
    obtain rfl : x = 2 := by omega
    obtain rfl : y = 2 := by omega
    have hlt : a < b := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le b) (by omega)
    have : b ≤ n := by nlinarith
    exact Nat.pow_le_pow_left this 2

/-- **Pillai's conjecture from abc.** For `k ≠ 0` only finitely many pairs of perfect powers
have difference `k`. -/
theorem pillai_finite_of_abc (habc : AbcFoundations.AbcConjecture) (k : ℤ) (hk : k ≠ 0) :
    Set.Finite {p : ℕ × ℕ | (p.1 : ℤ) - (p.2 : ℤ) = k ∧
      ∃ a b x y : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ x ∧ 2 ≤ y ∧ p.1 = a ^ x ∧ p.2 = b ^ y} := by
  obtain ⟨N, hN⟩ := perfect_power_bound habc k.natAbs (Int.natAbs_pos.2 hk)
  refine (Set.finite_Iic (N, N)).subset ?_
  rintro ⟨A, B⟩ ⟨hd, a, b, x, y, ha, hb, hx, hy, hA, hB⟩
  simp only at hd hA hB
  rw [Set.mem_Iic, Prod.mk_le_mk]
  rcases lt_or_gt_of_ne hk with h | h
  · have := hN a b x y ha hb hx hy (by rw [← hA, ← hB]; omega)
    omega
  · have := hN b a y x hb ha hy hx (by rw [← hA, ← hB]; omega)
    omega

/-- **Hall's conjecture from abc** (the form with an `ε` loss in the exponent). -/
theorem hall_conjecture_of_abc (habc : AbcFoundations.AbcConjecture) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ, 0 < x → (x ^ 3 : ℤ) ≠ (y ^ 2 : ℤ) →
      C * (x : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ |(x ^ 3 : ℤ) - (y ^ 2 : ℤ)| := by
  obtain ⟨θ, h0, h1, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ 1 / 2 - ε ≤ 3 * θ - 5 / 2 :=
    ⟨max (1 - ε / 3) (1 / 2), lt_max_of_lt_right (by norm_num),
      max_lt (by linarith) (by norm_num), by linarith [le_max_left (1 - ε / 3) (1 / 2 : ℝ)]⟩
  obtain ⟨K, hK1, hK⟩ := abc_gcd_bound habc θ h0 h1
  have hK0 : 0 < K := by linarith
  refine ⟨(2 * K)⁻¹, by positivity, ?_⟩
  intro x y hx hne
  obtain ⟨n, hn⟩ : ∃ n : ℕ, |(x ^ 3 : ℤ) - (y ^ 2 : ℤ)| = n :=
    ⟨_, Int.abs_eq_natAbs _⟩
  have hn0 : 0 < n := by
    have : 0 < |(x ^ 3 : ℤ) - (y ^ 2 : ℤ)| := abs_pos.2 (sub_ne_zero.2 hne)
    omega
  rw [hn, Int.cast_natCast, inv_mul_le_iff₀ (by positivity)]
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hcases : x ^ 3 + n = y ^ 2 ∨ y ^ 2 + n = x ^ 3 := by
    rcases abs_choice ((x ^ 3 : ℤ) - (y ^ 2 : ℤ)) with h | h
    · right; zify; linarith
    · left; zify; linarith
  by_cases htriv : x ^ 3 ≤ n
  · have hxn : (x : ℝ) ≤ n := by
      exact_mod_cast (Nat.le_self_pow (by norm_num) x).trans htriv
    calc (x : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (x : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one _
      _ ≤ n := hxn
      _ ≤ 2 * K * n := by nlinarith
  · have hy0 : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hcases; omega)
    have hy2 : y ^ 2 ≤ 4 * x ^ 3 := by omega
    have hx3 : 0 < x ^ 3 := Nat.pow_pos hx
    have hy3 : 0 < y ^ 2 := Nat.pow_pos hy0
    have hmain : ((x : ℝ) ^ 3) ^ θ ≤ K * (x * y * n) := by
      rcases hcases with h | h
      · have h3 := hK _ _ n x y hx3 hn0 h (radical_pow_le hx 3) (radical_pow_le hy0 2)
        refine le_trans (Real.rpow_le_rpow (by positivity) ?_ h0.le) h3
        exact_mod_cast (by omega : x ^ 3 ≤ y ^ 2)
      · have h3 := hK _ _ n y x hy3 hn0 h (radical_pow_le hy0 2) (radical_pow_le hx 3)
        push_cast at h3
        linarith [mul_comm (x : ℝ) y]
    have hyR : (y : ℝ) ≤ 2 * (x : ℝ) ^ (3 / 2 : ℝ) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have e : ((x : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (x : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, ← Real.rpow_natCast]
        norm_num
      rw [mul_pow, e]
      have : (y : ℝ) ^ 2 ≤ 4 * (x : ℝ) ^ 3 := by exact_mod_cast hy2
      linarith
    have e52 : (x : ℝ) ^ (5 / 2 : ℝ) = x * (x : ℝ) ^ (3 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hxpos, Real.rpow_one]
    have e3 : ((x : ℝ) ^ 3) ^ θ = (x : ℝ) ^ (3 * θ - 5 / 2) * (x : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_add hxpos, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      norm_num
    have hfin : (x : ℝ) ^ (3 * θ - 5 / 2) * (x : ℝ) ^ (5 / 2 : ℝ) ≤
        2 * K * n * (x : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← e3, e52]
      calc ((x : ℝ) ^ 3) ^ θ ≤ K * (x * y * n) := hmain
        _ ≤ K * (x * (2 * (x : ℝ) ^ (3 / 2 : ℝ)) * n) := by gcongr
        _ = 2 * K * n * (x * (x : ℝ) ^ (3 / 2 : ℝ)) := by ring
    exact (Real.rpow_le_rpow_of_exponent_le hx1 hθ).trans
      (le_of_mul_le_mul_right hfin (by positivity))

end PillaiAndHall

#print axioms PillaiAndHall.pillai_finite_of_abc
#print axioms PillaiAndHall.hall_conjecture_of_abc
