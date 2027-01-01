import VerifySlice
import Examples.SzpiroAndGranville

/-!
# Szpiro's conjecture and cubic radical bounds, with the abc hypothesis discharged

Each theorem applies a result of `Examples.SzpiroAndGranville` to `abc_textbook`.
-/

open UniqueFactorizationMonoid SzpiroAndGranville

/-- Szpiro's conjecture for nearly minimal integral Weierstrass curves. -/
theorem unconditional_szpiro (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → NearlyMinimal W.c₄ W.c₆ →
      (|W.Δ| : ℝ) ≤ C * (tameConductor W.c₄.natAbs W.Δ.natAbs : ℝ) ^ (6 + ε) ∧
      |(W.c₄ : ℝ)| ^ 3 ≤ C * (tameConductor W.c₄.natAbs W.Δ.natAbs : ℝ) ^ (6 + ε) ∧
      (W.c₆ : ℝ) ^ 2 ≤ C * (tameConductor W.c₄.natAbs W.Δ.natAbs : ℝ) ^ (6 + ε) :=
  szpiro_of_abc abc_textbook ε hε

/-- Szpiro's conjecture when `c₄` and `Δ` are coprime (semistable curves). -/
theorem unconditional_szpiro_semistable (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
      (|W.Δ| : ℝ) ≤ C * ((radical W.Δ.natAbs : ℕ) : ℝ) ^ (6 + ε) :=
  szpiro_semistable_of_abc abc_textbook ε hε

/-- Szpiro's conjecture for coprime integers with `c₄ ^ 3 - c₆ ^ 2 = 1728 * Δ`. -/
theorem unconditional_szpiro_coprime (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ c₄ c₆ Δ : ℤ, c₄ ^ 3 - c₆ ^ 2 = 1728 * Δ → Δ ≠ 0 → IsCoprime c₄ c₆ →
      (|Δ| : ℝ) ≤ C * ((radical Δ.natAbs : ℕ) : ℝ) ^ (6 + ε) :=
  szpiro_coprime_of_abc abc_textbook ε hε

/-- `rad (x ^ 3 + k) ≥ C * |x| ^ (2 - ε)` for fixed `k ≠ 0`. -/
theorem unconditional_radical_cubic_lower_bound (k : ℤ) (hk : k ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℤ, x ≠ 0 → x ^ 3 + k ≠ 0 →
      C * |(x : ℝ)| ^ (2 - ε) ≤ ((radical (x ^ 3 + k).natAbs : ℕ) : ℝ) :=
  radical_cubic_lower_bound_of_abc abc_textbook k hk ε hε

/-- Only finitely many values `x ^ 3 + k` are powerful. -/
theorem unconditional_powerful_cubic_values_finite (k : ℤ) (hk : k ≠ 0) :
    Set.Finite {x : ℤ | ConsecutivePowerful.IsPowerful (x ^ 3 + k).natAbs} :=
  powerful_cubic_values_finite_of_abc abc_textbook k hk

/-- Only finitely many values `x ^ 3 + k` are nonzero perfect powers, uniformly in the exponent. -/
theorem unconditional_perfect_power_cubic_values_finite (k : ℤ) (hk : k ≠ 0) :
    Set.Finite {x : ℤ | ∃ (y : ℤ) (m : ℕ), y ≠ 0 ∧ 2 ≤ m ∧ y ^ m = x ^ 3 + k} :=
  perfect_power_cubic_values_finite_of_abc abc_textbook k hk

/-- Mordell's theorem: `y ^ 2 = x ^ 3 + k` has finitely many integer solutions for `k ≠ 0`. -/
theorem unconditional_mordell_finite (k : ℤ) (hk : k ≠ 0) :
    Set.Finite {p : ℤ × ℤ | p.2 ^ 2 = p.1 ^ 3 + k} :=
  mordell_finite_of_abc abc_textbook k hk

#print axioms unconditional_szpiro
#print axioms unconditional_szpiro_semistable
#print axioms unconditional_szpiro_coprime
#print axioms unconditional_radical_cubic_lower_bound
#print axioms unconditional_powerful_cubic_values_finite
#print axioms unconditional_perfect_power_cubic_values_finite
#print axioms unconditional_mordell_finite
