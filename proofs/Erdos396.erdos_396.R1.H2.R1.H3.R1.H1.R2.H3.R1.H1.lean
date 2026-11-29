import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R2.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R2.H3.R1
-- Credit: @diesimones
-- H1 := ∀ p m : ℕ, p.Prime →     ((Finset.Ico 1 (2 * m + 1)).filter fun r => p ^ r ≤ 2 * (m % p ^ r)).card ≤       m.centralBinom.factorization p

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R1.H1 := by
  intro p m hp
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' (b := 2 * m + 1) hp
      (by have := Nat.log_le_self p (m + m); omega)]
  apply le_of_eq
  congr 1
  ext r
  simp only [Finset.mem_filter, two_mul]

