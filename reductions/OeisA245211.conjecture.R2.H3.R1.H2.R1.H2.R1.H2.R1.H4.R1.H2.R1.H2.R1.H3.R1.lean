import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-!
# Separate the counts 207, 253, 267 and 319 from the remaining counts

For each of these counts the number 2^r + 1 has eight prime factors counted
with multiplicity, so some block of 17 consecutive positions of the prime cycle
carries only unit multipliers. Modulo 3, 5, 11, 13 and 19 that block must start
at minus one, and a finite closed table of products and residues then excludes
the cycle, as in the merged proofs `.H4.R3.H2` and `.H4.R1.H2.R1.H1`. The tables
here are larger (about 15000 to 38000 states), so the counts are split over
three hypotheses: H1 covers 207 and 319, H2 covers 253, H3 covers 267, and H4
is the parent hypothesis for the other counts.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-- No squarefree fixed point with 207 or 319 prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n →
    (n.primeFactors.card = 207 ∨ n.primeFactors.card = 319) →
    OeisA245211.a n ≠ n

/-- No squarefree fixed point with 253 prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → n.primeFactors.card = 253 → OeisA245211.a n ≠ n

/-- No squarefree fixed point with 267 prime factors. -/
def H3 : Prop :=
  ∀ n : ℕ, Squarefree n → n.primeFactors.card = 267 → OeisA245211.a n ≠ n

/-- The remaining counts from 99 on. -/
def H4 : Prop :=
  ∀ n : ℕ, Squarefree n → 99 ≤ n.primeFactors.card →
    Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
    (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) →
    n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 →
    n.primeFactors.card ≠ 145 → n.primeFactors.card ≠ 159 →
    n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 →
    n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 →
    n.primeFactors.card ≠ 207 → n.primeFactors.card ≠ 209 →
    n.primeFactors.card ≠ 215 → n.primeFactors.card ≠ 221 →
    n.primeFactors.card ≠ 253 → n.primeFactors.card ≠ 265 →
    n.primeFactors.card ≠ 267 → n.primeFactors.card ≠ 295 →
    n.primeFactors.card ≠ 299 → n.primeFactors.card ≠ 305 →
    n.primeFactors.card ≠ 319 → n.primeFactors.card ≠ 329 →
    n.primeFactors.card ≠ 335 → n.primeFactors.card ≠ 355 →
    OeisA245211.a n ≠ n

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n hs h99 hodd hnp hex h115 h133 h145 h159 h161 h185 h187 h205 h209 h215
    h221 h265 h295 h299 h305 h329 h335 h355
  by_cases h207 : n.primeFactors.card = 207
  · exact h1 n hs (Or.inl h207)
  by_cases h319 : n.primeFactors.card = 319
  · exact h1 n hs (Or.inr h319)
  by_cases h253 : n.primeFactors.card = 253
  · exact h2 n hs h253
  by_cases h267 : n.primeFactors.card = 267
  · exact h3 n hs h267
  exact h4 n hs h99 hodd hnp hex h115 h133 h145 h159 h161 h185 h187 h205 h207 h209 h215 h221
    h253 h265 h267 h295 h299 h305 h319 h329 h335 h355

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
