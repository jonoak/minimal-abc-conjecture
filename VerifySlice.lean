import AbcConjecture.NumberFields.Effective.Main
import Mathlib.RingTheory.Radical.NatInt

/-- Bridge: the effective theorem gives the textbook statement `AbcFoundations.AbcConjecture`. -/
theorem abc_textbook : AbcFoundations.AbcConjecture := by
  intro ε hε
  obtain ⟨K, _, h⟩ := AbcNumberFields.abcQEff
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨(K n : ℝ), fun a b c ha hb habc hco => ?_⟩
  have hrad : UniqueFactorizationMonoid.radical (a * b * c) = AbcVojtaHyperbolicity.natRadical (a * b * c) := by
    simp [Nat.radical_eq_prod_primeFactors, AbcVojtaHyperbolicity.natRadical]
  have h1 : (1 : ℝ) ≤ (AbcVojtaHyperbolicity.natRadical (a * b * c) : ℝ) := by
    have : 0 < AbcVojtaHyperbolicity.natRadical (a * b * c) :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact_mod_cast this
  rw [hrad]
  refine (h n a b c ha hb hco habc).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (Nat.cast_nonneg _)

#check AbcNumberFields.abcQEff
#print AbcVojtaHyperbolicity.AbcQEff
#print AbcVojtaHyperbolicity.NatAt
#print AbcVojtaHyperbolicity.natRadical
#print AbcFoundations.AbcConjecture
#print axioms abc_textbook
#print axioms AbcNumberFields.abcQEff
#print axioms AbcNumberFields.uniformEff
#print axioms AbcNumberFields.natAt_K0
