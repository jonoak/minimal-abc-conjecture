import Mathlib
import AbcConjecture.Foundations.Statement.AbcConjecture
import Examples.PillaiAndHall
import Examples.ConsecutivePowerful

/-!
# Szpiro's conjecture and radical bounds for `x ^ 3 + k`, from the abc conjecture

Everything here takes `habc : AbcFoundations.AbcConjecture` as an explicit hypothesis.

* `szpiro_of_abc`: for an integral Weierstrass curve `W` with `W.Δ ≠ 0` that is nearly minimal,
  `|Δ|`, `|c₄| ^ 3` and `c₆ ^ 2` are all at most `C * N ^ (6 + ε)`.
  Here `N = rad Δ * rad (gcd (c₄, Δ))`, the product of `p` over primes dividing `Δ` but not `c₄`
  and of `p ^ 2` over primes dividing both.
* `szpiro_semistable_of_abc`: if `c₄` and `Δ` are coprime, then `N = rad Δ`.
* `szpiro_coprime_of_abc`: the version for bare integers with `c₄ ^ 3 - c₆ ^ 2 = 1728 * Δ` and
  `c₄, c₆` coprime.
* `radical_cubic_lower_bound_of_abc`: `rad (x ^ 3 + k) ≥ C * |x| ^ (2 - ε)` for fixed `k ≠ 0`.
* `powerful_cubic_values_finite_of_abc`, `mordell_finite_of_abc`: finiteness corollaries.

Relation to the usual statement (standard facts, not formalized here). For a globally minimal model,
a prime dividing `Δ` but not `c₄` is multiplicative (conductor exponent 1), and a prime dividing
both is additive (conductor exponent at least 2), so `N` divides the conductor. A globally minimal
model satisfies `NearlyMinimal`; the weaker exponents at 2 and 3 allow for Kraus's conditions.
-/

open UniqueFactorizationMonoid

namespace SzpiroAndGranville

/-! ### Valuations of radicals -/

theorem factorization_radical_le_one (n p : ℕ) : (radical n).factorization p ≤ 1 :=
  (squarefree_radical (a := n)).natFactorization_le_one p

theorem one_le_factorization_radical {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h : p ∣ n) :
    1 ≤ (radical n).factorization p := by
  refine (hp.dvd_iff_one_le_factorization radical_ne_zero).1 ?_
  rw [Nat.radical_eq_prod_primeFactors]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨hp, h, hn⟩)

theorem dvd_of_one_le_factorization_radical {n p : ℕ}
    (h : 1 ≤ (radical n).factorization p) : p ∣ n :=
  (Nat.dvd_of_factorization_pos (by omega)).trans radical_dvd_self

/-! ### Szpiro's conjecture -/

/-- The product of `p` over primes `p ∣ d`, `p ∤ x`, and of `p ^ 2` over primes `p ∣ d`, `p ∣ x`.
With `x = |c₄|` and `d = |Δ|` of a minimal model this divides the conductor. -/
noncomputable def tameConductor (x d : ℕ) : ℕ := radical d * radical (Nat.gcd x d)

/-- Minimality at every prime `p ≥ 5`, and a weak form of it at 2 and 3. -/
def NearlyMinimal (c₄ c₆ : ℤ) : Prop :=
  (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ c₄ ∧ (p : ℤ) ^ 6 ∣ c₆)) ∧
    ¬ ((2 : ℤ) ^ 8 ∣ c₄ ∧ (2 : ℤ) ^ 12 ∣ c₆) ∧ ¬ ((3 : ℤ) ^ 8 ∣ c₄ ∧ (3 : ℤ) ^ 12 ∣ c₆)

/-- The same condition on absolute values. -/
def NatMinimal (x y : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ (p ^ 4 ∣ x ∧ p ^ 6 ∣ y)) ∧
    ¬ (2 ^ 8 ∣ x ∧ 2 ^ 12 ∣ y) ∧ ¬ (3 ^ 8 ∣ x ∧ 3 ^ 12 ∣ y)

theorem NearlyMinimal.natMinimal {a b : ℤ} (h : NearlyMinimal a b) :
    NatMinimal a.natAbs b.natAbs := by
  have key : ∀ (p k : ℕ) (z : ℤ), p ^ k ∣ z.natAbs → (p : ℤ) ^ k ∣ z := fun p k z hz => by
    have := Int.natCast_dvd.2 hz
    exact_mod_cast this
  exact ⟨fun p hp h5 hh => h.1 p hp h5 ⟨key _ _ _ hh.1, key _ _ _ hh.2⟩,
    fun hh => h.2.1 ⟨key 2 _ _ hh.1, key 2 _ _ hh.2⟩,
    fun hh => h.2.2 ⟨key 3 _ _ hh.1, key 3 _ _ hh.2⟩⟩

theorem tameConductor_pos (x d : ℕ) : 0 < tameConductor x d :=
  Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)

theorem tameConductor_factorization (x d p : ℕ) : (tameConductor x d).factorization p =
    (radical d).factorization p + (radical (Nat.gcd x d)).factorization p := by
  rw [tameConductor, Nat.factorization_mul radical_ne_zero radical_ne_zero, Finsupp.add_apply]

theorem two_le_tameConductor {x d p : ℕ} (hp : p.Prime) (hd : d ≠ 0) (h1 : p ∣ x) (h2 : p ∣ d) :
    2 ≤ (tameConductor x d).factorization p := by
  have := one_le_factorization_radical hp hd h2
  have := one_le_factorization_radical hp (Nat.gcd_ne_zero_right hd) (Nat.dvd_gcd h1 h2)
  rw [tameConductor_factorization]
  omega

theorem one_le_tameConductor {x d p : ℕ} (hp : p.Prime) (hd : d ≠ 0) (h2 : p ∣ d) :
    1 ≤ (tameConductor x d).factorization p := by
  have := one_le_factorization_radical hp hd h2
  rw [tameConductor_factorization]
  omega

theorem dvd_of_dvd_1728_mul {p d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h : p ∣ 1728 * d) : p ∣ d := by
  rcases hp.dvd_mul.1 h with h | h
  · exfalso
    rw [show 1728 = 2 ^ 6 * 3 ^ 3 by norm_num] at h
    rcases hp.dvd_mul.1 h with h | h
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
  · exact h

theorem prime_cases {p : ℕ} (hp : p.Prime) : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
  by_contra h
  have h2 := hp.two_le
  obtain rfl : p = 4 := by omega
  exact absurd hp (by norm_num)

theorem factorization_six_pow {p : ℕ} (hp : p.Prime) (h : p = 2 ∨ p = 3) (k : ℕ) :
    k ≤ (6 ^ k).factorization p :=
  (hp.pow_dvd_iff_le_factorization (by positivity)).1
    (pow_dvd_pow_of_dvd (by rcases h with rfl | rfl <;> norm_num) k)

/-- The prime-by-prime heart of the proof: cancelling the common factor `D` of `x ^ 3` and `y ^ 2`
costs no more than the additive part of the conductor. -/
theorem common_factor_mul_radical_dvd {x y d D a b c : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hd : d ≠ 0)
    (hmin : NatMinimal x y) (ha : x ^ 3 = D * a) (hb : y ^ 2 = D * b) (hc : 1728 * d = D * c) :
    D * radical (a * b * c) ∣ 6 ^ 30 * (x * y * tameConductor x d) := by
  have hN := (tameConductor_pos x d).ne'
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have hD : D ≠ 0 := by rintro rfl; simp at ha; exact hx ha
  refine (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hD radical_ne_zero)
    (mul_ne_zero (by positivity) (mul_ne_zero (mul_ne_zero hx hy) hN))).1 fun p hp => ?_
  rw [Nat.factorization_mul hD radical_ne_zero, Nat.factorization_mul (by positivity)
    (mul_ne_zero (mul_ne_zero hx hy) hN), Nat.factorization_mul (mul_ne_zero hx hy) hN,
    Nat.factorization_mul hx hy]
  simp only [Finsupp.add_apply]
  have hDx : D.factorization p ≤ 3 * x.factorization p := by
    have := (Nat.factorization_le_iff_dvd hD hx3).2 ⟨a, ha⟩ p
    simpa [Nat.factorization_pow] using this
  have hDy : D.factorization p ≤ 2 * y.factorization p := by
    have := (Nat.factorization_le_iff_dvd hD hy2).2 ⟨b, hb⟩ p
    simpa [Nat.factorization_pow] using this
  have hr := factorization_radical_le_one (a * b * c) p
  have vx : ∀ k, p ^ k ∣ x ↔ k ≤ x.factorization p := fun k => hp.pow_dvd_iff_le_factorization hx
  have vy : ∀ k, p ^ k ∣ y ↔ k ≤ y.factorization p := fun k => hp.pow_dvd_iff_le_factorization hy
  have small : p = 2 ∨ p = 3 → ¬ (p ^ 8 ∣ x ∧ p ^ 12 ∣ y) := by
    rintro (rfl | rfl)
    exacts [hmin.2.1, hmin.2.2]
  have big : p = 2 ∨ p = 3 → D.factorization p + (radical (a * b * c)).factorization p ≤
      (6 ^ 30).factorization p + (x.factorization p + y.factorization p +
        (tameConductor x d).factorization p) := by
    intro h
    have h6 := factorization_six_pow hp h 30
    have hm := small h
    rw [vx, vy] at hm
    omega
  rcases prime_cases hp with h | h | h5
  · exact big (Or.inl h)
  · exact big (Or.inr h)
  have hm := hmin.1 p hp h5
  rw [vx, vy] at hm
  by_cases hpx : p ∣ x
  · by_cases hpy : p ∣ y
    · have h1 : 1 ≤ x.factorization p := (hp.dvd_iff_one_le_factorization hx).1 hpx
      have h2 : 1 ≤ y.factorization p := (hp.dvd_iff_one_le_factorization hy).1 hpy
      by_cases hpd : p ∣ d
      · have := two_le_tameConductor hp hd hpx hpd
        omega
      · have hpD : D.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h =>
          hpd (dvd_of_dvd_1728_mul hp h5 (h.trans ⟨c, hc⟩))
        omega
    · have h1 : 1 ≤ x.factorization p := (hp.dvd_iff_one_le_factorization hx).1 hpx
      have h2 : y.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpy
      omega
  · have h1 : x.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpx
    by_cases hpy : p ∣ y
    · have h2 : 1 ≤ y.factorization p := (hp.dvd_iff_one_le_factorization hy).1 hpy
      omega
    · by_cases hpd : p ∣ d
      · have := one_le_tameConductor (x := x) hp hd hpd
        omega
      · have hr0 : (radical (a * b * c)).factorization p = 0 := by
          by_contra hne
          have hdvd := dvd_of_one_le_factorization_radical (Nat.one_le_iff_ne_zero.2 hne)
          rcases hp.dvd_mul.1 hdvd with h | h
          · rcases hp.dvd_mul.1 h with h | h
            · exact hpx (hp.dvd_of_dvd_pow (ha ▸ h.mul_left D))
            · exact hpy (hp.dvd_of_dvd_pow (hb ▸ h.mul_left D))
          · exact hpd (dvd_of_dvd_1728_mul hp h5 (hc ▸ h.mul_left D))
        omega

/-- The abc step for a sum `A + B = H` with common factor `D`. -/
theorem abc_with_common_factor {K e : ℝ} (he : 0 < e) (hK1 : 1 ≤ K)
    (hK : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + e))
    {a b c D T : ℕ} (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) (habc : a + b = c)
    (hco : Nat.Coprime a b) (hT : D * radical (a * b * c) ≤ T) :
    ((D * c : ℕ) : ℝ) ≤ K * (T : ℝ) ^ (1 + e) := by
  have h := hK a b c ha hb habc hco
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDe : (D : ℝ) ≤ (D : ℝ) ^ (1 + e) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hD1 (by linarith : (1 : ℝ) ≤ 1 + e)
  have hT' : (D : ℝ) * ((radical (a * b * c) : ℕ) : ℝ) ≤ T := by exact_mod_cast hT
  push_cast
  calc (D : ℝ) * c ≤ (D : ℝ) ^ (1 + e) * (K * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + e)) := by
        gcongr
    _ = K * ((D : ℝ) * ((radical (a * b * c) : ℕ) : ℝ)) ^ (1 + e) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]; ring
    _ ≤ K * (T : ℝ) ^ (1 + e) := by gcongr

/-- Solving `H ≤ K * (M * z * N) ^ (1 + e)` for `H`, given `z ^ 6 ≤ H ^ 5`. -/
theorem solve_for_height {ε K M H z N : ℝ} (hε : 0 < ε) (hK : 1 ≤ K) (hM : 1 ≤ M) (hH : 0 < H)
    (hz : 0 ≤ z) (hN : 1 ≤ N) (hzH : z ^ 6 ≤ H ^ 5)
    (h : H ≤ K * (M * (z * N)) ^ (1 + ε / (36 + 5 * ε))) :
    H ≤ (K * M ^ (1 + ε / (36 + 5 * ε))) ^ (5 * ε / 6 + 6) * N ^ (6 + ε) := by
  have hq : 0 < 36 + 5 * ε := by positivity
  set e := ε / (36 + 5 * ε) with he
  have he0 : 0 < e := by positivity
  have hzz : z ≤ H ^ (5 / 6 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast (H ^ (5 / 6 : ℝ)), ← Real.rpow_mul hH.le]
    norm_num
    exact_mod_cast hzH
  have h1 : H ≤ (K * M ^ (1 + e) * N ^ (1 + e)) * H ^ (5 / 6 * (1 + e)) := by
    calc H ≤ K * (M * (z * N)) ^ (1 + e) := h
      _ ≤ K * (M * (H ^ (5 / 6 : ℝ) * N)) ^ (1 + e) := by gcongr
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hH.le]
        ring
  have h2 : H ^ (1 - 5 / 6 * (1 + e)) ≤ K * M ^ (1 + e) * N ^ (1 + e) := by
    rw [Real.rpow_sub hH, Real.rpow_one, div_le_iff₀ (by positivity)]
    exact h1
  have hs : (1 - 5 / 6 * (1 + e)) * (5 * ε / 6 + 6) = 1 := by rw [he]; field_simp; ring
  have ht : (1 + e) * (5 * ε / 6 + 6) = 6 + ε := by rw [he]; field_simp; ring
  have h3 := Real.rpow_le_rpow (by positivity) h2 (by positivity : 0 ≤ 5 * ε / 6 + 6)
  rwa [← Real.rpow_mul hH.le, hs, Real.rpow_one, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ht] at h3

/-- The degenerate case `c₄ = 0`. -/
theorem sq_dvd_of_left_zero {y d : ℕ} (hy : y ≠ 0) (hd : d ≠ 0) (hmin : NatMinimal 0 y)
    (h : y ^ 2 = 1728 * d) : y ^ 2 ∣ 6 ^ 30 * tameConductor 0 d ^ 6 := by
  have hN := (tameConductor_pos 0 d).ne'
  refine (Nat.factorization_prime_le_iff_dvd (pow_ne_zero 2 hy)
    (mul_ne_zero (by positivity) (pow_ne_zero 6 hN))).1 fun p hp => ?_
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero 6 hN), Nat.factorization_pow y 2,
    Nat.factorization_pow (tameConductor 0 d) 6]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have vy : ∀ k, p ^ k ∣ y ↔ k ≤ y.factorization p := fun k => hp.pow_dvd_iff_le_factorization hy
  have small : p = 2 ∨ p = 3 → ¬ p ^ 12 ∣ y := by
    rintro (rfl | rfl) hh
    exacts [hmin.2.1 ⟨dvd_zero _, hh⟩, hmin.2.2 ⟨dvd_zero _, hh⟩]
  have big (h : p = 2 ∨ p = 3) : 2 * y.factorization p ≤
      (6 ^ 30).factorization p + 6 * (tameConductor 0 d).factorization p := by
    have h6 := factorization_six_pow hp h 30
    have hm := small h
    rw [vy] at hm
    omega
  rcases prime_cases hp with h2 | h3 | h5
  · exact big (Or.inl h2)
  · exact big (Or.inr h3)
  have hm : ¬ p ^ 6 ∣ y := fun hh => hmin.1 p hp h5 ⟨dvd_zero _, hh⟩
  rw [vy] at hm
  by_cases hpy : p ∣ y
  · have hpd : p ∣ d := dvd_of_dvd_1728_mul hp h5 (h ▸ dvd_pow hpy two_ne_zero)
    have := two_le_tameConductor hp hd (dvd_zero p) hpd
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hpy]; omega

/-- The degenerate case `c₆ = 0`. -/
theorem cube_dvd_of_right_zero {x d : ℕ} (hx : x ≠ 0) (hd : d ≠ 0) (hmin : NatMinimal x 0)
    (h : x ^ 3 = 1728 * d) : x ^ 3 ∣ 6 ^ 30 * tameConductor x d ^ 6 := by
  have hN := (tameConductor_pos x d).ne'
  refine (Nat.factorization_prime_le_iff_dvd (pow_ne_zero 3 hx)
    (mul_ne_zero (by positivity) (pow_ne_zero 6 hN))).1 fun p hp => ?_
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero 6 hN), Nat.factorization_pow x 3,
    Nat.factorization_pow (tameConductor x d) 6]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have vx : ∀ k, p ^ k ∣ x ↔ k ≤ x.factorization p := fun k => hp.pow_dvd_iff_le_factorization hx
  have small : p = 2 ∨ p = 3 → ¬ p ^ 8 ∣ x := by
    rintro (rfl | rfl) hh
    exacts [hmin.2.1 ⟨hh, dvd_zero _⟩, hmin.2.2 ⟨hh, dvd_zero _⟩]
  have big (h : p = 2 ∨ p = 3) : 3 * x.factorization p ≤
      (6 ^ 30).factorization p + 6 * (tameConductor x d).factorization p := by
    have h6 := factorization_six_pow hp h 30
    have hm := small h
    rw [vx] at hm
    omega
  rcases prime_cases hp with h2 | h3 | h5
  · exact big (Or.inl h2)
  · exact big (Or.inr h3)
  have hm : ¬ p ^ 4 ∣ x := fun hh => hmin.1 p hp h5 ⟨hh, dvd_zero _⟩
  rw [vx] at hm
  by_cases hpx : p ∣ x
  · have hpd : p ∣ d := dvd_of_dvd_1728_mul hp h5 (h ▸ dvd_pow hpx three_ne_zero)
    have := two_le_tameConductor hp hd hpx hpd
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hpx]; omega

/-- Szpiro's bound on absolute values, with `H` the largest of the three terms. -/
theorem szpiro_nat (habc : AbcFoundations.AbcConjecture) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y d : ℕ, d ≠ 0 → NatMinimal x y →
      (x ^ 3 + y ^ 2 = 1728 * d ∨ y ^ 2 + 1728 * d = x ^ 3 ∨ x ^ 3 + 1728 * d = y ^ 2) →
      ((max (x ^ 3) (max (y ^ 2) (1728 * d)) : ℕ) : ℝ) ≤
        C * (tameConductor x d : ℝ) ^ (6 + ε) := by
  obtain ⟨K₀, hK₀⟩ := habc (ε / (36 + 5 * ε)) (by positivity)
  set e := ε / (36 + 5 * ε) with he
  have he0 : 0 < e := by positivity
  obtain ⟨K, hK1, hK⟩ : ∃ K : ℝ, 1 ≤ K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c →
      Nat.Coprime a b → (c : ℝ) ≤ K * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + e) :=
    ⟨max K₀ 1, le_max_right _ _, fun a b c ha hb h hco => (hK₀ a b c ha hb h hco).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  refine ⟨max ((6 : ℝ) ^ 30) ((K * ((6 : ℝ) ^ 30) ^ (1 + e)) ^ (5 * ε / 6 + 6)),
    lt_max_of_lt_left (by positivity), fun x y d hd hmin hsum => ?_⟩
  have hNpos := tameConductor_pos x d
  have hN1 : (1 : ℝ) ≤ tameConductor x d := by exact_mod_cast hNpos
  have degenerate : ∀ H : ℕ, H ∣ 6 ^ 30 * tameConductor x d ^ 6 →
      (H : ℝ) ≤ max ((6 : ℝ) ^ 30) ((K * ((6 : ℝ) ^ 30) ^ (1 + e)) ^ (5 * ε / 6 + 6)) *
        (tameConductor x d : ℝ) ^ (6 + ε) := by
    intro H hH
    have h1 : (H : ℝ) ≤ (6 : ℝ) ^ 30 * (tameConductor x d : ℝ) ^ 6 := by
      exact_mod_cast Nat.le_of_dvd (by positivity) hH
    have h2 : (tameConductor x d : ℝ) ^ 6 ≤ (tameConductor x d : ℝ) ^ (6 + ε) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
    exact h1.trans (mul_le_mul (le_max_left _ _) h2 (by positivity)
      (le_max_of_le_left (by positivity)))
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have h : y ^ 2 = 1728 * d := by
      rcases hsum with h | h | h <;> simp at h ⊢ <;> omega
    have hy : y ≠ 0 := by rintro rfl; simp at h; omega
    rw [show max (0 ^ 3) (max (y ^ 2) (1728 * d)) = y ^ 2 by rw [← h]; simp]
    exact degenerate _ (sq_dvd_of_left_zero hy hd hmin h)
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · have h : x ^ 3 = 1728 * d := by
      rcases hsum with h | h | h <;> simp at h ⊢ <;> omega
    rw [show max (x ^ 3) (max (0 ^ 2) (1728 * d)) = x ^ 3 by rw [← h]; simp]
    exact degenerate _ (cube_dvd_of_right_zero hx.ne' hd hmin h)
  have hx3 : 0 < x ^ 3 := pow_pos hx 3
  have hy2 : 0 < y ^ 2 := pow_pos hy 2
  set H := max (x ^ 3) (max (y ^ 2) (1728 * d)) with hHdef
  have hHx : x ^ 3 ≤ H := le_max_left _ _
  have hHy : y ^ 2 ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hH0 : 0 < H := hx3.trans_le hHx
  have hz : (x * y) ^ 6 ≤ H ^ 5 := by
    calc (x * y) ^ 6 = (x ^ 3) ^ 2 * (y ^ 2) ^ 3 := by ring
      _ ≤ H ^ 2 * H ^ 3 := by gcongr
      _ = H ^ 5 := by ring
  have main : (H : ℝ) ≤ K * ((6 ^ 30 * (x * y * tameConductor x d) : ℕ) : ℝ) ^ (1 + e) := by
    have hDpos : 0 < Nat.gcd (x ^ 3) (y ^ 2) := Nat.gcd_pos_of_pos_left _ hx3
    obtain ⟨a, b, hco, ha, hb⟩ := Nat.exists_coprime (x ^ 3) (y ^ 2)
    generalize Nat.gcd (x ^ 3) (y ^ 2) = D at hDpos ha hb
    rw [mul_comm] at ha hb
    have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
    have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
    obtain ⟨c, hc⟩ : D ∣ 1728 * d := by
      have h1 : D ∣ x ^ 3 := ⟨a, ha⟩
      have h2 : D ∣ y ^ 2 := ⟨b, hb⟩
      rcases hsum with h | h | h
      · exact h ▸ dvd_add h1 h2
      · exact (Nat.dvd_add_right h2).1 (h ▸ h1)
      · exact (Nat.dvd_add_right h1).1 (h ▸ h2)
    have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hc; exact hd hc)
    have hT := Nat.le_of_dvd (by positivity)
      (common_factor_mul_radical_dvd hx.ne' hy.ne' hd hmin ha hb hc)
    rcases hsum with h | h | h
    · have hs : a + b = c := Nat.eq_of_mul_eq_mul_left hDpos (by rw [mul_add, ← ha, ← hb, ← hc, h])
      rw [show H = D * c by rw [hHdef, ← hc]; omega]
      exact abc_with_common_factor he0 hK1 hK ha0 hb0 hDpos hs hco hT
    · have hs : b + c = a := Nat.eq_of_mul_eq_mul_left hDpos (by rw [mul_add, ← ha, ← hb, ← hc, h])
      rw [show H = D * a by rw [hHdef, ← ha]; omega]
      refine abc_with_common_factor he0 hK1 hK hb0 hc0 hDpos hs ?_ ?_
      · rw [← hs] at hco
        simpa [Nat.coprime_comm] using hco
      · rwa [show b * c * a = a * b * c by ring]
    · have hs : a + c = b := Nat.eq_of_mul_eq_mul_left hDpos (by rw [mul_add, ← ha, ← hb, ← hc, h])
      rw [show H = D * b by rw [hHdef, ← hb]; omega]
      refine abc_with_common_factor he0 hK1 hK ha0 hc0 hDpos hs ?_ ?_
      · rw [← hs] at hco
        simpa using hco
      · rwa [show a * c * b = a * b * c by ring]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at main
  have := solve_for_height (M := (6 : ℝ) ^ 30) (H := (H : ℝ)) (z := (x : ℝ) * y) hε hK1 (one_le_pow₀ (by norm_num))
    (by exact_mod_cast hH0) (by positivity) hN1 (by exact_mod_cast hz) main
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem natAbs_sum_cases {A B T : ℤ} (hA : 0 ≤ B) (h : A - B = T) :
    A.natAbs + B.natAbs = T.natAbs ∨ B.natAbs + T.natAbs = A.natAbs ∨
      A.natAbs + T.natAbs = B.natAbs := by omega

/-- Szpiro's bound for integers satisfying the Weierstrass identity. -/
theorem szpiro_invariants_of_abc (habc : AbcFoundations.AbcConjecture) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ c₄ c₆ Δ : ℤ, c₄ ^ 3 - c₆ ^ 2 = 1728 * Δ → Δ ≠ 0 → NearlyMinimal c₄ c₆ →
      (|Δ| : ℝ) ≤ C * (tameConductor c₄.natAbs Δ.natAbs : ℝ) ^ (6 + ε) ∧
      |(c₄ : ℝ)| ^ 3 ≤ C * (tameConductor c₄.natAbs Δ.natAbs : ℝ) ^ (6 + ε) ∧
      (c₆ : ℝ) ^ 2 ≤ C * (tameConductor c₄.natAbs Δ.natAbs : ℝ) ^ (6 + ε) := by
  obtain ⟨C, hC, h⟩ := szpiro_nat habc ε hε
  refine ⟨C, hC, fun c₄ c₆ Δ hrel hΔ hmin => ?_⟩
  have hsum := natAbs_sum_cases (sq_nonneg c₆) hrel
  simp only [Int.natAbs_pow, Int.natAbs_mul] at hsum
  have hb := h c₄.natAbs c₆.natAbs Δ.natAbs (Int.natAbs_ne_zero.2 hΔ) hmin.natMinimal hsum
  have e1 : (Δ.natAbs : ℝ) = |(Δ : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have e2 : (c₄.natAbs : ℝ) = |(c₄ : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have e3 : (c₆.natAbs : ℝ) = |(c₆ : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  refine ⟨?_, ?_, ?_⟩
  · rw [← e1]
    refine le_trans ?_ hb
    exact_mod_cast (by omega : Δ.natAbs ≤
      max (c₄.natAbs ^ 3) (max (c₆.natAbs ^ 2) (1728 * Δ.natAbs)))
  · rw [← e2]
    refine le_trans ?_ hb
    exact_mod_cast le_max_left _ _
  · rw [← sq_abs, ← e3]
    refine le_trans ?_ hb
    exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)

/-- **Szpiro's conjecture from abc**, for integral Weierstrass curves, together with the matching
bounds on `c₄` and `c₆`. -/
theorem szpiro_of_abc (habc : AbcFoundations.AbcConjecture) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → NearlyMinimal W.c₄ W.c₆ →
      (|W.Δ| : ℝ) ≤ C * (tameConductor W.c₄.natAbs W.Δ.natAbs : ℝ) ^ (6 + ε) ∧
      |(W.c₄ : ℝ)| ^ 3 ≤ C * (tameConductor W.c₄.natAbs W.Δ.natAbs : ℝ) ^ (6 + ε) ∧
      (W.c₆ : ℝ) ^ 2 ≤ C * (tameConductor W.c₄.natAbs W.Δ.natAbs : ℝ) ^ (6 + ε) := by
  obtain ⟨C, hC, h⟩ := szpiro_invariants_of_abc habc ε hε
  exact ⟨C, hC, fun W hΔ hmin => h _ _ _ W.c_relation.symm hΔ hmin⟩

theorem tameConductor_of_coprime {a d : ℤ} (h : IsCoprime a d) :
    tameConductor a.natAbs d.natAbs = radical d.natAbs := by
  have : Nat.gcd a.natAbs d.natAbs = 1 := Int.isCoprime_iff_gcd_eq_one.1 h
  rw [tameConductor, this, radical_one, mul_one]

/-- If `c₄` and `Δ` are coprime, the model is nearly minimal. -/
theorem nearlyMinimal_of_isCoprime {a b d : ℤ} (hrel : a ^ 3 - b ^ 2 = 1728 * d)
    (h : IsCoprime a d) : NearlyMinimal a b := by
  have key : ∀ (p : ℕ) (i j m : ℕ), p.Prime → i ≠ 0 → m ≤ 3 * i → m ≤ 2 * j →
      ¬ (p : ℤ) ^ m ∣ 1728 → ¬ ((p : ℤ) ^ i ∣ a ∧ (p : ℤ) ^ j ∣ b) := by
    rintro p i j m hp hi h3 h2 hm ⟨ha, hb⟩
    have hdiv : (p : ℤ) ^ m ∣ 1728 * d := by
      rw [← hrel]
      refine dvd_sub ?_ ?_
      · refine (pow_dvd_pow _ h3).trans ?_
        rw [mul_comm, pow_mul]
        exact pow_dvd_pow_of_dvd ha 3
      · refine (pow_dvd_pow _ h2).trans ?_
        rw [mul_comm, pow_mul]
        exact pow_dvd_pow_of_dvd hb 2
    have hcop : IsCoprime ((p : ℤ) ^ m) d :=
      (h.of_isCoprime_of_dvd_left ((dvd_pow_self _ hi).trans ha)).pow_left
    exact hm (hcop.dvd_of_dvd_mul_right hdiv)
  refine ⟨fun p hp h5 => key p 4 6 1 hp (by norm_num) (by norm_num) (by norm_num) ?_,
    key 2 8 12 7 Nat.prime_two (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    key 3 8 12 4 Nat.prime_three (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  intro hd
  have h1 : p ∣ 1728 * 1 := by
    rw [pow_one] at hd
    exact_mod_cast hd
  exact hp.one_lt.ne' (Nat.dvd_one.1 (dvd_of_dvd_1728_mul hp h5 h1))

/-- **Szpiro's conjecture from abc, semistable case.** If `c₄` and `Δ` are coprime then
`|Δ| ≤ C * rad Δ ^ (6 + ε)`; here `rad Δ` is the conductor. -/
theorem szpiro_semistable_of_abc (habc : AbcFoundations.AbcConjecture) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
      (|W.Δ| : ℝ) ≤ C * ((radical W.Δ.natAbs : ℕ) : ℝ) ^ (6 + ε) := by
  obtain ⟨C, hC, h⟩ := szpiro_of_abc habc ε hε
  refine ⟨C, hC, fun W hΔ hco => ?_⟩
  rw [← tameConductor_of_coprime hco]
  exact (h W hΔ (nearlyMinimal_of_isCoprime W.c_relation.symm hco)).1

/-- **Szpiro's conjecture from abc, coprime invariants.** -/
theorem szpiro_coprime_of_abc (habc : AbcFoundations.AbcConjecture) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ c₄ c₆ Δ : ℤ, c₄ ^ 3 - c₆ ^ 2 = 1728 * Δ → Δ ≠ 0 → IsCoprime c₄ c₆ →
      (|Δ| : ℝ) ≤ C * ((radical Δ.natAbs : ℕ) : ℝ) ^ (6 + ε) := by
  obtain ⟨C, hC, h⟩ := szpiro_invariants_of_abc habc ε hε
  refine ⟨C, hC, fun c₄ c₆ Δ hrel hΔ hco => ?_⟩
  have hco' : IsCoprime c₄ Δ := by
    have h1 : IsCoprime c₄ (1728 * Δ) := by
      rw [← hrel, show c₄ ^ 3 - c₆ ^ 2 = -c₆ ^ 2 + c₄ * c₄ ^ 2 by ring]
      exact (hco.pow_right (n := 2)).neg_right.add_mul_left_right _
    exact h1.of_mul_right_right
  rw [← tameConductor_of_coprime hco']
  exact (h _ _ _ hrel hΔ (nearlyMinimal_of_isCoprime hrel hco')).1

/-- The hypotheses are met by a real curve: `y ^ 2 + y = x ^ 3 - x ^ 2`, of conductor 11. Its `c₄`
and `c₆` are 16 and -152, so the semistable statement covers it and the coprime one does not. -/
example : let W : WeierstrassCurve ℤ := ⟨0, -1, 1, 0, 0⟩
    W.Δ = -11 ∧ W.c₄ = 16 ∧ W.c₆ = -152 ∧ IsCoprime W.c₄ W.Δ ∧ NearlyMinimal W.c₄ W.c₆ := by
  intro W
  have h1 : W.Δ = -11 := by decide
  have h2 : W.c₄ = 16 := by decide
  have h3 : W.c₆ = -152 := by decide
  have h4 : IsCoprime W.c₄ W.Δ := by rw [h1, h2]; exact ⟨-2, -3, by norm_num⟩
  exact ⟨h1, h2, h3, h4, nearlyMinimal_of_isCoprime W.c_relation.symm h4⟩

/-! ### Radicals of `x ^ 3 + k` -/

/-- **Cubic radical bound from abc.** For fixed `k ≠ 0`, `rad (x ^ 3 + k) ≥ C * |x| ^ (2 - ε)`. -/
theorem radical_cubic_lower_bound_of_abc (habc : AbcFoundations.AbcConjecture) (k : ℤ)
    (hk : k ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℤ, x ≠ 0 → x ^ 3 + k ≠ 0 →
      C * |(x : ℝ)| ^ (2 - ε) ≤ ((radical (x ^ 3 + k).natAbs : ℕ) : ℝ) := by
  obtain ⟨θ, h0, h1, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ 2 - ε ≤ 3 * θ - 1 :=
    ⟨max (1 - ε / 3) (1 / 2), lt_max_of_lt_right (by norm_num),
      max_lt (by linarith) (by norm_num), by linarith [le_max_left (1 - ε / 3) (1 / 2 : ℝ)]⟩
  obtain ⟨K, hK1, hK⟩ := PillaiAndHall.abc_gcd_bound habc θ h0 h1
  obtain ⟨n, hn⟩ : ∃ n, k.natAbs = n := ⟨_, rfl⟩
  have hn0 : 0 < n := hn ▸ Int.natAbs_pos.2 hk
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  refine ⟨(K * n ^ 2)⁻¹, by positivity, fun x hx hz => ?_⟩
  have e : |(x : ℝ)| = (x.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hcases : x.natAbs ^ 3 + n = (x ^ 3 + k).natAbs ∨ (x ^ 3 + k).natAbs + n = x.natAbs ^ 3 ∨
      x.natAbs ^ 3 ≤ n := by
    rw [← Int.natAbs_pow, ← hn]; omega
  have hz0 : 0 < (x ^ 3 + k).natAbs := Int.natAbs_pos.2 hz
  have hX0 : 0 < x.natAbs := Int.natAbs_pos.2 hx
  rw [e, inv_mul_le_iff₀ (by positivity)]
  generalize (x ^ 3 + k).natAbs = z at *
  generalize x.natAbs = X at *
  have hR1 : (1 : ℝ) ≤ ((radical z : ℕ) : ℝ) := by exact_mod_cast Nat.radical_pos z
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX0
  have hXpos : (0 : ℝ) < X := by linarith
  have hX3 : 0 < X ^ 3 := pow_pos hX0 3
  by_cases hsmall : X ^ 3 ≤ n
  · have hXn : (X : ℝ) ≤ n := by
      exact_mod_cast (Nat.le_self_pow (by norm_num) X).trans hsmall
    calc (X : ℝ) ^ (2 - ε) ≤ (X : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = (X : ℝ) ^ 2 := Real.rpow_two _
      _ ≤ 1 * (n : ℝ) ^ 2 * 1 := by rw [one_mul, mul_one]; gcongr
      _ ≤ K * (n : ℝ) ^ 2 * ((radical z : ℕ) : ℝ) := by gcongr
  · have hmain : ((X : ℝ) ^ 3) ^ θ ≤ K * (X * ((radical z : ℕ) : ℝ) * n) := by
      rcases hcases with h | h | h
      · have h3 := hK _ _ n X (radical z) hX3 hn0 h (PillaiAndHall.radical_pow_le hX0 3) le_rfl
        refine le_trans (Real.rpow_le_rpow (by positivity) ?_ h0.le) h3
        exact_mod_cast (by omega : X ^ 3 ≤ z)
      · have h3 := hK _ _ n (radical z) X hz0 hn0 h le_rfl (PillaiAndHall.radical_pow_le hX0 3)
        push_cast at h3
        rwa [mul_comm ((radical z : ℕ) : ℝ)] at h3
      · exact absurd h hsmall
    have e3 : ((X : ℝ) ^ 3) ^ θ = (X : ℝ) ^ (3 * θ - 1) * X := by
      rw [← Real.rpow_add_one hXpos.ne', ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      norm_num
    rw [e3, show K * (X * ((radical z : ℕ) : ℝ) * n) = K * n * ((radical z : ℕ) : ℝ) * X by ring]
      at hmain
    calc (X : ℝ) ^ (2 - ε) ≤ (X : ℝ) ^ (3 * θ - 1) := Real.rpow_le_rpow_of_exponent_le hX1 hθ
      _ ≤ K * n * ((radical z : ℕ) : ℝ) := le_of_mul_le_mul_right hmain hXpos
      _ ≤ K * (n : ℝ) ^ 2 * ((radical z : ℕ) : ℝ) := by
        gcongr
        exact le_self_pow₀ hn1 two_ne_zero

/-- **Powerful values of `x ^ 3 + k`.** For fixed `k ≠ 0` there are only finitely many. -/
theorem powerful_cubic_values_finite_of_abc (habc : AbcFoundations.AbcConjecture) (k : ℤ)
    (hk : k ≠ 0) : Set.Finite {x : ℤ | ConsecutivePowerful.IsPowerful (x ^ 3 + k).natAbs} := by
  obtain ⟨C, hC, h⟩ := radical_cubic_lower_bound_of_abc habc k hk (1 / 4) (by norm_num)
  obtain ⟨B, hB⟩ := exists_nat_ge ((((1 : ℝ) + k.natAbs) / C ^ 2) ^ 2)
  refine (Set.finite_Icc (-(B : ℤ)) B).subset fun x hx => ?_
  rw [Set.mem_Icc, ← abs_le]
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hz : x ^ 3 + k ≠ 0 := Int.natAbs_ne_zero.1 hx.1.ne'
  have h1 := h x hx0 hz
  have hsq : radical (x ^ 3 + k).natAbs ^ 2 ≤ x.natAbs ^ 3 + k.natAbs :=
    (Nat.le_of_dvd hx.1 hx.radical_sq_dvd).trans
      (by rw [← Int.natAbs_pow]; exact Int.natAbs_add_le _ _)
  have e : |(x : ℝ)| = (x.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e] at h1
  have hX0 : 0 < x.natAbs := Int.natAbs_pos.2 hx0
  suffices hs : (x.natAbs : ℝ) ≤ B by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hs
  refine le_trans ?_ hB
  generalize x.natAbs = X at *
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX0
  have hXpos : (0 : ℝ) < X := by linarith
  have h2 : (C * (X : ℝ) ^ (2 - 1 / 4 : ℝ)) ^ 2 ≤ (1 + k.natAbs) * (X : ℝ) ^ 3 := by
    have h3 : ((radical (x ^ 3 + k).natAbs : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) ^ 3 + k.natAbs := by
      exact_mod_cast hsq
    have h4 : (1 : ℝ) ≤ (X : ℝ) ^ 3 := one_le_pow₀ hX1
    have h5 : (0 : ℝ) ≤ k.natAbs := by positivity
    calc _ ≤ ((radical (x ^ 3 + k).natAbs : ℕ) : ℝ) ^ 2 := by gcongr
      _ ≤ _ := h3
      _ ≤ _ := by nlinarith
  have h6 : (C * (X : ℝ) ^ (2 - 1 / 4 : ℝ)) ^ 2 = C ^ 2 * (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ 3 := by
    rw [mul_pow, mul_assoc, ← Real.rpow_mul_natCast hXpos.le, ← Real.rpow_add_natCast hXpos.ne']
    norm_num
  rw [h6] at h2
  have h7 := le_of_mul_le_mul_right h2 (by positivity)
  rw [← le_div_iff₀' (by positivity), ← Real.sqrt_eq_rpow] at h7
  exact (Real.sqrt_le_left (by positivity)).1 h7

/-- For fixed `k ≠ 0`, `x ^ 3 + k` is a nonzero perfect power (any exponent at least 2, uniformly)
for only finitely many `x`. -/
theorem perfect_power_cubic_values_finite_of_abc (habc : AbcFoundations.AbcConjecture) (k : ℤ)
    (hk : k ≠ 0) : Set.Finite {x : ℤ | ∃ (y : ℤ) (m : ℕ), y ≠ 0 ∧ 2 ≤ m ∧ y ^ m = x ^ 3 + k} := by
  refine (powerful_cubic_values_finite_of_abc habc k hk).subset ?_
  rintro x ⟨y, m, hy, hm, h⟩
  rw [Set.mem_ofPred_eq, ← h, Int.natAbs_pow]
  exact ConsecutivePowerful.isPowerful_pow (Int.natAbs_pos.2 hy) hm

/-- **Mordell's theorem from abc.** For `k ≠ 0`, `y ^ 2 = x ^ 3 + k` has finitely many integer
solutions. -/
theorem mordell_finite_of_abc (habc : AbcFoundations.AbcConjecture) (k : ℤ) (hk : k ≠ 0) :
    Set.Finite {p : ℤ × ℤ | p.2 ^ 2 = p.1 ^ 3 + k} := by
  have hzero : Set.Finite {x : ℤ | x ^ 3 + k = 0} :=
    Set.Finite.subset (Set.finite_singleton 0 |>.union (Set.finite_Icc (-|k|) |k|)) fun x hx => by
      right
      have h1 : x ^ 3 = -k := by rw [Set.mem_ofPred_eq] at hx; linarith
      have h2 : x.natAbs ≤ k.natAbs := by
        calc x.natAbs ≤ x.natAbs ^ 3 := Nat.le_self_pow (by norm_num) _
          _ = k.natAbs := by rw [← Int.natAbs_pow, h1, Int.natAbs_neg]
      rw [Set.mem_Icc, ← abs_le, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact_mod_cast h2
  have hX := (perfect_power_cubic_values_finite_of_abc habc k hk).union hzero
  refine (hX.biUnion fun x _ => ((Set.finite_Icc (-|x ^ 3 + k|) |x ^ 3 + k|).image
    fun y => (x, y))).subset ?_
  rintro ⟨x, y⟩ h
  simp only [Set.mem_ofPred_eq] at h
  simp only [Set.mem_iUnion, Set.mem_image]
  refine ⟨x, ?_, y, ?_, rfl⟩
  · by_cases hy : y = 0
    · right; simp [← h, hy]
    · left; exact ⟨y, 2, hy, le_rfl, h⟩
  · rw [← h, Set.mem_Icc, ← abs_le, abs_pow, ← Int.natCast_natAbs]
    exact_mod_cast Nat.le_self_pow two_ne_zero _

end SzpiroAndGranville

#print axioms SzpiroAndGranville.szpiro_of_abc
#print axioms SzpiroAndGranville.szpiro_semistable_of_abc
#print axioms SzpiroAndGranville.szpiro_coprime_of_abc
#print axioms SzpiroAndGranville.radical_cubic_lower_bound_of_abc
#print axioms SzpiroAndGranville.powerful_cubic_values_finite_of_abc
#print axioms SzpiroAndGranville.perfect_power_cubic_values_finite_of_abc
#print axioms SzpiroAndGranville.mordell_finite_of_abc
