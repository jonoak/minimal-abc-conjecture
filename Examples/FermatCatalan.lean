import Mathlib
import AbcConjecture.Foundations.Statement.AbcConjecture

/-!
# Asymptotic Fermat and Fermat-Catalan from the abc conjecture

Every theorem here takes `habc : AbcFoundations.AbcConjecture` as an explicit hypothesis.

* `asymptotic_flt_of_abc`: Fermat's Last Theorem for all sufficiently large exponents.
* `fermat_catalan_of_abc`: only finitely many coprime triples `(A, B, C)` of perfect powers
  satisfy `A + B = C` with `1/p + 1/q + 1/r < 1`.
* `beal_finiteness_of_abc`: the case of exponents at least `3`, not all equal to `3`.
-/

namespace FermatCatalan

open UniqueFactorizationMonoid

/-- The radical of a product of three positive powers is at most the product of the bases. -/
lemma radical_pow_mul_le {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (p q r : ℕ) :
    radical (a ^ p * b ^ q * c ^ r) ≤ a * b * c := by
  have hpos : 0 < a * b * c := by positivity
  rw [Nat.radical_eq_prod_primeFactors]
  have hsub : (a ^ p * b ^ q * c ^ r).primeFactors ⊆ (a * b * c).primeFactors := by
    intro l hl
    have hlp := Nat.prime_of_mem_primeFactors hl
    have hld := Nat.dvd_of_mem_primeFactors hl
    refine Nat.mem_primeFactors.mpr ⟨hlp, ?_, hpos.ne'⟩
    rcases hlp.dvd_mul.mp hld with h | h
    · rcases hlp.dvd_mul.mp h with h | h
      · exact ((hlp.dvd_of_dvd_pow h).mul_right b).mul_right c
      · exact ((hlp.dvd_of_dvd_pow h).mul_left a).mul_right c
    · exact (hlp.dvd_of_dvd_pow h).mul_left (a * b)
  calc ∏ l ∈ (a ^ p * b ^ q * c ^ r).primeFactors, l
      ≤ ∏ l ∈ (a * b * c).primeFactors, l :=
        Finset.prod_le_prod_of_subset_of_one_le hsub
          (fun l hl _ => (Nat.prime_of_mem_primeFactors hl).one_le)
    _ ≤ a * b * c := Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd _)

/-- **Asymptotic Fermat's Last Theorem** from abc. -/
theorem asymptotic_flt_of_abc (habc : AbcFoundations.AbcConjecture) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → Nat.Coprime a b →
      a ^ n + b ^ n ≠ c ^ n := by
  obtain ⟨K, hK⟩ := habc (1 / 6) (by norm_num)
  refine ⟨⌈K⌉₊ + 4, fun n hn a b c ha hb hc hab h => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have han : 0 < a ^ n := by positivity
  have hbn : 0 < b ^ n := by positivity
  have hac : a ≤ c := (Nat.pow_le_pow_iff_left hn0).mp (by omega)
  have hbc : b ≤ c := (Nat.pow_le_pow_iff_left hn0).mp (by omega)
  have hc2 : 2 ≤ c := by
    by_contra hlt
    have : c = 1 := by omega
    subst this
    rw [one_pow] at h
    omega
  have hc1R : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0R : (0 : ℝ) < c := by linarith
  have key := hK (a ^ n) (b ^ n) (c ^ n) han hbn h (Nat.Coprime.pow n n hab)
  have hrad : radical (a ^ n * b ^ n * c ^ n) ≤ c ^ 3 :=
    (radical_pow_mul_le ha hb hc n n n).trans <| by
      calc a * b * c ≤ c * c * c := by gcongr
        _ = c ^ 3 := by ring
  have hradR : ((radical (a ^ n * b ^ n * c ^ n) : ℕ) : ℝ) ≤ (c : ℝ) ^ (3 : ℝ) := by
    have h3 : (c : ℝ) ^ (3 : ℝ) = (c : ℝ) ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast (c : ℝ) 3
    rw [h3]
    exact_mod_cast hrad
  have hpow : ((radical (a ^ n * b ^ n * c ^ n) : ℕ) : ℝ) ^ (1 + 1 / 6 : ℝ) ≤ (c : ℝ) ^ (4 : ℕ) := by
    calc ((radical (a ^ n * b ^ n * c ^ n) : ℕ) : ℝ) ^ (1 + 1 / 6 : ℝ)
        ≤ ((c : ℝ) ^ (3 : ℝ)) ^ (1 + 1 / 6 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hradR (by norm_num)
      _ = (c : ℝ) ^ (3 * (1 + 1 / 6) : ℝ) := (Real.rpow_mul hc0R.le _ _).symm
      _ ≤ (c : ℝ) ^ ((4 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hc1R (by norm_num)
      _ = (c : ℝ) ^ (4 : ℕ) := Real.rpow_natCast _ _
  have hKceil : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  have hbound : (c : ℝ) ^ n ≤ (⌈K⌉₊ : ℝ) * (c : ℝ) ^ 4 := by
    have key' : (c : ℝ) ^ n ≤
        K * ((radical (a ^ n * b ^ n * c ^ n) : ℕ) : ℝ) ^ (1 + 1 / 6 : ℝ) := by
      exact_mod_cast key
    exact key'.trans (mul_le_mul hKceil hpow (by positivity) (by positivity))
  have hboundN : c ^ n ≤ ⌈K⌉₊ * c ^ 4 := by exact_mod_cast hbound
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [pow_add] at hboundN
  have h1 : c ^ m ≤ ⌈K⌉₊ := Nat.le_of_mul_le_mul_right hboundN (by positivity)
  have h2 : 2 ^ m ≤ c ^ m := Nat.pow_le_pow_left hc2 m
  have h3 : m < 2 ^ m := Nat.lt_two_pow_self
  omega

/-- The `41/42` gap for sorted exponents, with denominators cleared. -/
lemma gap_sorted {p q r : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (h : q * r + p * r + p * q < p * q * r) :
    42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
  rcases Nat.lt_or_ge p 4 with hp4 | hp4
  · interval_cases p
    · nlinarith
    · rcases Nat.lt_or_ge q 5 with hq | hq
      · interval_cases q <;> omega
      · nlinarith [Nat.mul_le_mul_right r hq]
    · rcases Nat.lt_or_ge q 4 with hq | hq
      · interval_cases q
        omega
      · nlinarith [Nat.mul_le_mul_right r hq]
  · have h1 : p * r ≤ q * r := Nat.mul_le_mul_right r hpq
    have h2 : p * q ≤ q * r := by
      calc p * q ≤ r * q := Nat.mul_le_mul_right q (hpq.trans hqr)
        _ = q * r := Nat.mul_comm _ _
    have h3 : 4 * (q * r) ≤ p * q * r := by
      calc 4 * (q * r) ≤ p * (q * r) := Nat.mul_le_mul_right _ hp4
        _ = p * q * r := (Nat.mul_assoc _ _ _).symm
    omega

/-- The `41/42` gap for arbitrary positive exponents, with denominators cleared. -/
lemma gap_nat {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : q * r + p * r + p * q < p * q * r) :
    42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
  rcases le_total p q with h1 | h1 <;> rcases le_total q r with h2 | h2 <;>
    rcases le_total p r with h3 | h3
  · exact gap_sorted hp h1 h2 h
  · exact gap_sorted hp h1 h2 h
  · have := gap_sorted hp h3 h2 (by linarith [mul_comm q r, mul_right_comm p q r])
    linarith [mul_comm q r, mul_right_comm p q r]
  · have e : r * p * q = p * q * r := by ring
    have := gap_sorted hr h3 h1 (by rw [e]; linarith [mul_comm q r, mul_comm p r])
    rw [e] at this
    linarith [mul_comm q r, mul_comm p r]
  · have e : q * p * r = p * q * r := by ring
    have := gap_sorted hq h1 h3 (by rw [e]; linarith [mul_comm p q])
    rw [e] at this
    linarith [mul_comm p q]
  · have e : q * r * p = p * q * r := by ring
    have := gap_sorted hq h2 h3 (by rw [e]; linarith [mul_comm p q, mul_comm p r])
    rw [e] at this
    linarith [mul_comm p q, mul_comm p r]
  · have e : r * q * p = p * q * r := by ring
    have := gap_sorted hr h2 h1
      (by rw [e]; linarith [mul_comm p q, mul_comm p r, mul_comm q r])
    rw [e] at this
    linarith [mul_comm p q, mul_comm p r, mul_comm q r]
  · have e : r * q * p = p * q * r := by ring
    have := gap_sorted hr h2 h1
      (by rw [e]; linarith [mul_comm p q, mul_comm p r, mul_comm q r])
    rw [e] at this
    linarith [mul_comm p q, mul_comm p r, mul_comm q r]

/-- If `1/p + 1/q + 1/r < 1` for positive integers, then the sum is at most `41/42`. -/
lemma inv_sum_le {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : q * r + p * r + p * q < p * q * r) :
    1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ) ≤ 41 / 42 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hg : 42 * ((q : ℝ) * r + p * r + p * q) ≤ 41 * ((p : ℝ) * q * r) := by
    exact_mod_cast gap_nat hp hq hr h
  have e : 1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ) =
      ((q : ℝ) * r + p * r + p * q) / ((p : ℝ) * q * r) := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- If `x ^ p ≤ C` then `x ≤ C ^ (1/p)`. -/
lemma base_le_rpow {x p C : ℕ} (hp : 0 < p) (h : x ^ p ≤ C) :
    (x : ℝ) ≤ (C : ℝ) ^ (1 / (p : ℝ)) := by
  have hR : (x : ℝ) ^ p ≤ C := by exact_mod_cast h
  calc (x : ℝ) = ((x : ℝ) ^ p) ^ (1 / (p : ℝ)) := by
        rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg x) hp.ne']
    _ ≤ (C : ℝ) ^ (1 / (p : ℝ)) := Real.rpow_le_rpow (by positivity) hR (by positivity)

/-- **Fermat-Catalan** from abc: only finitely many coprime perfect power triples satisfy
`A + B = C` with exponents obeying `1/p + 1/q + 1/r < 1`. -/
theorem fermat_catalan_of_abc (habc : AbcFoundations.AbcConjecture) :
    Set.Finite {T : ℕ × ℕ × ℕ | 0 < T.1 ∧ 0 < T.2.1 ∧ T.1 + T.2.1 = T.2.2 ∧
      Nat.Coprime T.1 T.2.1 ∧
      ∃ a b c p q r : ℕ, 0 < p ∧ 0 < q ∧ 0 < r ∧
        q * r + p * r + p * q < p * q * r ∧
        T.1 = a ^ p ∧ T.2.1 = b ^ q ∧ T.2.2 = c ^ r} := by
  obtain ⟨K, hK⟩ := habc (1 / 84) (by norm_num)
  set M : ℕ := ⌈K ^ (3528 / 43 : ℝ)⌉₊ with hM
  refine (Set.finite_Iic ((M, M, M) : ℕ × ℕ × ℕ)).subset ?_
  rintro ⟨A, B, C⟩ ⟨hA, hB, hABC, hcop, a, b, c, p, q, r, hp, hq, hr, hpqr, hAa, hBb, hCc⟩
  dsimp only at hA hB hABC hcop hAa hBb hCc
  have hC : 0 < C := by omega
  have ha : 0 < a := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_pow hp.ne'] at hAa; omega
  have hb : 0 < b := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_pow hq.ne'] at hBb; omega
  have hc : 0 < c := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_pow hr.ne'] at hCc; omega
  have hC1R : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hC0R : (0 : ℝ) < C := by linarith
  have hrad : ((radical (A * B * C) : ℕ) : ℝ) ≤ (C : ℝ) ^ (41 / 42 : ℝ) := by
    have h1 : radical (A * B * C) ≤ a * b * c := by
      rw [hAa, hBb, hCc]
      exact radical_pow_mul_le ha hb hc p q r
    have h1R : ((radical (A * B * C) : ℕ) : ℝ) ≤ (a : ℝ) * b * c := by exact_mod_cast h1
    have h2 := base_le_rpow (C := C) hp (x := a) (by omega)
    have h3 := base_le_rpow (C := C) hq (x := b) (by omega)
    have h4 := base_le_rpow (C := C) hr (x := c) (by omega)
    calc ((radical (A * B * C) : ℕ) : ℝ) ≤ (a : ℝ) * b * c := h1R
      _ ≤ (C : ℝ) ^ (1 / (p : ℝ)) * (C : ℝ) ^ (1 / (q : ℝ)) * (C : ℝ) ^ (1 / (r : ℝ)) := by
          gcongr
      _ = (C : ℝ) ^ (1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ)) := by
          rw [Real.rpow_add hC0R, Real.rpow_add hC0R]
      _ ≤ (C : ℝ) ^ (41 / 42 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hC1R (inv_sum_le hp hq hr hpqr)
  have key := hK A B C hA hB hABC hcop
  have hradpow : ((radical (A * B * C) : ℕ) : ℝ) ^ (1 + 1 / 84 : ℝ) ≤
      (C : ℝ) ^ (3485 / 3528 : ℝ) := by
    calc ((radical (A * B * C) : ℕ) : ℝ) ^ (1 + 1 / 84 : ℝ)
        ≤ ((C : ℝ) ^ (41 / 42 : ℝ)) ^ (1 + 1 / 84 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hrad (by norm_num)
      _ = (C : ℝ) ^ (3485 / 3528 : ℝ) := by
          rw [← Real.rpow_mul hC0R.le]
          norm_num
  have hKpos : 0 < K := by
    by_contra hneg
    have : K * ((radical (A * B * C) : ℕ) : ℝ) ^ (1 + 1 / 84 : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) (by positivity)
    linarith
  have hmain : (C : ℝ) ^ (43 / 3528 : ℝ) ≤ K := by
    have hD : (0 : ℝ) < (C : ℝ) ^ (3485 / 3528 : ℝ) := Real.rpow_pos_of_pos hC0R _
    refine le_of_mul_le_mul_right ?_ hD
    calc (C : ℝ) ^ (43 / 3528 : ℝ) * (C : ℝ) ^ (3485 / 3528 : ℝ) = C := by
          rw [← Real.rpow_add hC0R]
          norm_num
      _ ≤ K * ((radical (A * B * C) : ℕ) : ℝ) ^ (1 + 1 / 84 : ℝ) := key
      _ ≤ K * (C : ℝ) ^ (3485 / 3528 : ℝ) := by gcongr
  have hCle : (C : ℝ) ≤ K ^ (3528 / 43 : ℝ) := by
    calc (C : ℝ) = ((C : ℝ) ^ (43 / 3528 : ℝ)) ^ (3528 / 43 : ℝ) := by
          rw [← Real.rpow_mul hC0R.le]
          norm_num
      _ ≤ K ^ (3528 / 43 : ℝ) := Real.rpow_le_rpow (by positivity) hmain (by norm_num)
  have hCM : C ≤ M := by exact_mod_cast hCle.trans (Nat.le_ceil _)
  exact Set.mem_Iic.mpr ⟨by change A ≤ M; omega, by change B ≤ M; omega, hCM⟩

/-- **Beal-type finiteness** from abc: only finitely many coprime perfect power triples satisfy
`A + B = C` with all exponents at least `3` and at least one exponent at least `4`. -/
theorem beal_finiteness_of_abc (habc : AbcFoundations.AbcConjecture) :
    Set.Finite {T : ℕ × ℕ × ℕ | 0 < T.1 ∧ 0 < T.2.1 ∧ T.1 + T.2.1 = T.2.2 ∧
      Nat.Coprime T.1 T.2.1 ∧
      ∃ a b c p q r : ℕ, 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 4 ≤ max p (max q r) ∧
        T.1 = a ^ p ∧ T.2.1 = b ^ q ∧ T.2.2 = c ^ r} := by
  refine (fermat_catalan_of_abc habc).subset ?_
  rintro T ⟨hA, hB, hABC, hcop, a, b, c, p, q, r, hp, hq, hr, hmax, h1, h2, h3⟩
  refine ⟨hA, hB, hABC, hcop, a, b, c, p, q, r, by omega, by omega, by omega, ?_, h1, h2, h3⟩
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hxyz : 1 ≤ x + y + z := by omega
  have e : (3 + x) * (3 + y) * (3 + z) =
      (3 + y) * (3 + z) + (3 + x) * (3 + z) + (3 + x) * (3 + y) +
        (3 * (x + y + z) + 2 * (x * y + y * z + x * z) + x * y * z) := by ring
  rw [e]
  exact Nat.lt_add_of_pos_right (by omega)

end FermatCatalan

#print axioms FermatCatalan.asymptotic_flt_of_abc
#print axioms FermatCatalan.fermat_catalan_of_abc
#print axioms FermatCatalan.beal_finiteness_of_abc
