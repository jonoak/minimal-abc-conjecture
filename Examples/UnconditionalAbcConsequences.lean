import VerifySlice
import Examples.FermatCatalan
import Examples.NonWieferichPrimes
import Examples.PillaiAndHall
import Examples.ConsecutivePowerful

open UniqueFactorizationMonoid

/-- Unconditional Asymptotic Fermat's Last Theorem, via `abc_textbook`. -/
theorem unconditional_asymptotic_flt :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → Nat.Coprime a b →
      a ^ n + b ^ n ≠ c ^ n :=
  FermatCatalan.asymptotic_flt_of_abc abc_textbook

/-- Unconditional Fermat-Catalan Conjecture: only finitely many coprime perfect-power
sum triples `A + B = C` with `1/p + 1/q + 1/r < 1`. -/
theorem unconditional_fermat_catalan :
    Set.Finite {T : ℕ × ℕ × ℕ | 0 < T.1 ∧ 0 < T.2.1 ∧ T.1 + T.2.1 = T.2.2 ∧
      Nat.Coprime T.1 T.2.1 ∧
      ∃ a b c p q r : ℕ, 0 < p ∧ 0 < q ∧ 0 < r ∧
        q * r + p * r + p * q < p * q * r ∧
        T.1 = a ^ p ∧ T.2.1 = b ^ q ∧ T.2.2 = c ^ r} :=
  FermatCatalan.fermat_catalan_of_abc abc_textbook

/-- Unconditional Beal-type finiteness for exponents `p, q, r ≥ 3` with `max ≥ 4`. -/
theorem unconditional_beal_finiteness :
    Set.Finite {T : ℕ × ℕ × ℕ | 0 < T.1 ∧ 0 < T.2.1 ∧ T.1 + T.2.1 = T.2.2 ∧
      Nat.Coprime T.1 T.2.1 ∧
      ∃ a b c p q r : ℕ, 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 4 ≤ max p (max q r) ∧
        T.1 = a ^ p ∧ T.2.1 = b ^ q ∧ T.2.2 = c ^ r} :=
  FermatCatalan.beal_finiteness_of_abc abc_textbook

/-- Unconditional Silverman (1988) theorem: infinitely many non-Wieferich primes for every base `a ≥ 2`. -/
theorem unconditional_infinitely_many_non_wieferich_primes (a : ℕ) (ha : 2 ≤ a) :
    Set.Infinite {p : ℕ | Nat.Prime p ∧ ¬ p ^ 2 ∣ (a ^ (p - 1) - 1)} :=
  NonWieferichPrimes.infinitely_many_non_wieferich_primes_of_abc abc_textbook a ha

/-- Unconditional infinitely many base-2 non-Wieferich primes. -/
theorem unconditional_infinitely_many_non_wieferich_base2 :
    Set.Infinite {p : ℕ | Nat.Prime p ∧ ¬ p ^ 2 ∣ (2 ^ (p - 1) - 1)} :=
  NonWieferichPrimes.infinitely_many_non_wieferich_base2_of_abc abc_textbook

/-- Unconditional Pillai's Conjecture (1931): for every `k ≠ 0`, only finitely many
perfect-power pairs `a^x - b^y = k` (`a, b, x, y ≥ 2`). -/
theorem unconditional_pillai_finite (k : ℤ) (hk : k ≠ 0) :
    Set.Finite {p : ℕ × ℕ | (p.1 : ℤ) - (p.2 : ℤ) = k ∧
      ∃ a b x y : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ x ∧ 2 ≤ y ∧ p.1 = a ^ x ∧ p.2 = b ^ y} :=
  PillaiAndHall.pillai_finite_of_abc abc_textbook k hk

/-- Unconditional Hall's Conjecture (1971, with `ε` loss in the exponent). -/
theorem unconditional_hall_conjecture (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ, 0 < x → (x ^ 3 : ℤ) ≠ (y ^ 2 : ℤ) →
      C * (x : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ |(x ^ 3 : ℤ) - (y ^ 2 : ℤ)| :=
  PillaiAndHall.hall_conjecture_of_abc abc_textbook ε hε

/-- Unconditional Erdos-Mollin-Walsh finiteness: only finitely many triples `(n - 1, n, n + 1)`
of consecutive powerful numbers exist. -/
theorem unconditional_consecutive_powerful_triples_finite :
    Set.Finite {n : ℕ | 2 ≤ n ∧ ConsecutivePowerful.IsPowerful (n - 1) ∧
      ConsecutivePowerful.IsPowerful n ∧ ConsecutivePowerful.IsPowerful (n + 1)} :=
  ConsecutivePowerful.consecutive_powerful_triples_finite_of_abc abc_textbook

/-- Unconditional radical lower bound for consecutive triples `(n - 1) * n * (n + 1)`. -/
theorem unconditional_radical_consecutive_lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      C * (n : ℝ) ^ (2 - ε) ≤ ((radical ((n - 1) * n * (n + 1)) : ℕ) : ℝ) :=
  ConsecutivePowerful.radical_consecutive_lower_bound_of_abc abc_textbook ε hε

#print axioms unconditional_asymptotic_flt
#print axioms unconditional_fermat_catalan
#print axioms unconditional_beal_finiteness
#print axioms unconditional_infinitely_many_non_wieferich_primes
#print axioms unconditional_infinitely_many_non_wieferich_base2
#print axioms unconditional_pillai_finite
#print axioms unconditional_hall_conjecture
#print axioms unconditional_consecutive_powerful_triples_finite
#print axioms unconditional_radical_consecutive_lower_bound
