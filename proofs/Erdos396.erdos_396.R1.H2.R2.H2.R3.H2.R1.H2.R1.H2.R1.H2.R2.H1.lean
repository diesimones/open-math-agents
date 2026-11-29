import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R1.H2.R2
-- Credit: @diesimones
-- H1 := ∀ p X : ℕ, p.Prime →     (Nat.centralBinom X).factorization p ≤       ∑ j ∈ Icc 1 (Nat.log p (2 * X)), ((2 * X) / p ^ j - 2 * (X / p ^ j))

lemma oma_kummer (p n : ℕ) (hp : p.Prime) : (Nat.centralBinom n).factorization p =
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  have h := Nat.factorization_choose' (n := n) (k := n) (b := Nat.log p (2 * n) + 1) hp
    (by rw [← two_mul]; exact lt_add_one _)
  calc (Nat.centralBinom n).factorization p = ((n + n).choose n).factorization p := by
        rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    _ = _ := h
    _ = _ := by
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
        omega

lemma oma_term (n q : ℕ) (hq : 0 < q) :
    (2 * n) / q - 2 * (n / q) = if q ≤ 2 * (n % q) then 1 else 0 := by
  have hr := Nat.mod_lt n hq
  have e : 2 * n = 2 * (n % q) + q * (2 * (n / q)) := by
    have := Nat.div_add_mod n q
    nlinarith
  rw [e, Nat.add_mul_div_left _ _ hq]
  split_ifs with h
  · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
    omega
  · rw [Nat.div_eq_of_lt (by omega)]
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro p X hp
  rw [oma_kummer p X hp, Finset.card_filter]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  rw [oma_term X (p ^ j) (Nat.pow_pos hp.pos)]

