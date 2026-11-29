import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1

/-!
# Separate four counts from 99 on whose position search is small

For r = 115, 133, 161 and 187, three does not divide r, so 2^r + 1 has a single
factor three, and at most two of its prime factors are 2 modulo 3.  The cycle of
primes modulo three then pins those factors to positions zero and one, which
leaves a very small position search.  H1 covers these four counts; H2 is the
parent hypothesis for the other counts from 99 on.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-- No squarefree fixed point with 115, 133, 161 or 187 prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n →
    (n.primeFactors.card = 115 ∨ n.primeFactors.card = 133 ∨
      n.primeFactors.card = 161 ∨ n.primeFactors.card = 187) →
    OeisA245211.a n ≠ n

/-- The remaining counts from 99 on. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → 99 ≤ n.primeFactors.card →
    Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
    (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) →
    n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 →
    n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 187 →
    OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 n hs h99 hodd hnp hex
  by_cases hc : n.primeFactors.card = 115 ∨ n.primeFactors.card = 133 ∨
      n.primeFactors.card = 161 ∨ n.primeFactors.card = 187
  · exact h1 n hs hc
  · push_neg at hc
    exact h2 n hs h99 hodd hnp hex hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
