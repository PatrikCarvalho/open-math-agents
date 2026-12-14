import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Squarefree fixed points with 267 prime factors

For these counts `2^r + 1` has the following prime factors, counted with
multiplicity:

* 267: 3, 3, 179, 3739, 4273, 62020897, 18584774046020617, 7993364465170792998716337691033251350895453313

The tokens meet at most `k` of `k + 1` disjoint blocks of 17 positions, so one
block has every multiplier equal to one. Eighteen nonzero values of a unit walk
modulo 3, 5, 11, 13 and 19 force that block to start at minus one in each
modulus. From there the unused multiplier product and the five residues are
tracked; the reachable residues for each nonunit product are stored in binary
search trees, and once the product is one only unit steps remain, which never
return to minus one from any other state. The kernel checks that each table is
closed under every feasible transition and that the required return to minus
one with unused product one does not occur.

The cycle extraction, prime allocation and Lucas certificate verifier are
adapted from the merged proofs `.H4.R2.H1` and `.H4.R1.H1` in this reduction
tree; the block tables follow the merged proofs `.H4.R3.H2` and `.H4.R1.H2.R1.H1`.
-/

namespace CountsH3

open Finset Function
open OMA.R_OeisA245211_conjecture_R2
  (baseProduct_lt large_prime squarefree_fixed_point_product)

-- Cycle extraction follows the length-independent argument of reduction
-- OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R2.
section FiniteProducts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- No nonempty proper subset can be closed under a prime-divisibility map:
its integer product quotient is already too large. -/
private theorem closed_subset_is_all (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Injective p)
    (hbalance : (∏ i, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    (f : ι → ι) (hf : ∀ i, p i ∣ 2 * p (f i) + 1)
    (S : Finset ι) (hS : S.Nonempty) (hclosed : ∀ i ∈ S, f i ∈ S) :
    S = univ := by
  have hdiv : (∏ i ∈ S, p i) ∣ ∏ i ∈ S, (2 * p i + 1) := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i _ j _ hij
      apply Nat.coprime_iff_isRelPrime.mp
      exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hij (hi h))
    · intro i him
      exact (hf i).trans (dvd_prod_of_mem _ (hclosed i him))
  obtain ⟨k, hk⟩ := hdiv
  have hSpos : 0 < ∏ i ∈ S, p i := prod_pos fun i _ => (hp i).pos
  have hkmin : 2 ^ S.card + 1 ≤ k := by
    have hstrict := baseProduct_lt p S hS hp
    rw [hk, mul_comm (∏ i ∈ S, p i) k] at hstrict
    exact Nat.succ_le_of_lt ((Nat.mul_lt_mul_right hSpos).mp hstrict)

  let T : Finset ι := univ \ S
  have hdisj : Disjoint T S := disjoint_sdiff_self_left
  have hcover : T ∪ S = univ := sdiff_union_of_subset (subset_univ S)
  have hcard : Fintype.card ι = T.card + S.card := by
    rw [← card_union_of_disjoint hdisj, hcover, card_univ]
  have hremaining : k * (∏ i ∈ T, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i ∈ T, p i := by
    have htotal := hbalance
    rw [← hcover, prod_union hdisj, prod_union hdisj, hk] at htotal
    apply Nat.eq_of_mul_eq_mul_right hSpos
    nlinarith only [htotal]
  by_contra hproper
  have hT : T.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro hempty
    apply hproper
    simpa only [hempty, empty_union] using hcover
  have hTpos : 0 < ∏ i ∈ T, p i := prod_pos fun i _ => (hp i).pos
  have hTbound : 2 ^ T.card * (∏ i ∈ T, p i) ≤
      ∏ i ∈ T, (2 * p i + 1) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_le_prod' fun _ _ => Nat.le_succ _
  have hineq := Nat.mul_le_mul hkmin hTbound
  rw [hremaining, hcard, pow_add, ← mul_assoc] at hineq
  have hcancel : (2 ^ S.card + 1) * 2 ^ T.card ≤
      2 ^ T.card * 2 ^ S.card + 1 := le_of_mul_le_mul_right hineq hTpos
  have htwo : 2 ≤ 2 ^ T.card := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (card_pos.mpr hT)
  rw [add_mul, one_mul, mul_comm (2 ^ S.card)] at hcancel
  omega

/-- A finite function with no nonempty proper closed subset has an enumeration
in which it is exactly cyclic successor. -/
private theorem enumerate_cycle [Nonempty ι] (f : ι → ι)
    (hfull : ∀ S : Finset ι, S.Nonempty →
      (∀ i ∈ S, f i ∈ S) → S = univ) :
    Bijective f ∧ ∃ e : Fin (Fintype.card ι) ≃ ι,
      ∀ i, e ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) = f (e i) := by
  have hsurj : Surjective f := by
    have himage : univ.image f = univ := by
      apply hfull _ (univ_nonempty.image f)
      intro i _
      exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
    intro y
    have hy : y ∈ univ.image f := by rw [himage]; exact mem_univ y
    obtain ⟨x, _, hxy⟩ := mem_image.mp hy
    exact ⟨x, hxy⟩
  have hinj : Injective f := Finite.injective_iff_surjective.mpr hsurj
  classical
  let x : ι := Classical.choice inferInstance
  let period : ℕ := minimalPeriod f x
  have hperiodpos : 0 < period :=
    minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts x)
  let orbit : Finset ι := (range period).image (fun j => f^[j] x)
  have horbit : orbit = univ := by
    apply hfull
    · exact ⟨x, mem_image.mpr ⟨0, mem_range.mpr hperiodpos, rfl⟩⟩
    · intro y hy
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨(j + 1) % period,
        mem_range.mpr (Nat.mod_lt _ hperiodpos), ?_⟩
      dsimp only [period]
      rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']
  have horbitcard : orbit.card = period := by
    dsimp only [orbit]
    rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (mem_range.mp hi) (mem_range.mp hj)).mp hij
  have hperiod : minimalPeriod f x = Fintype.card ι := by
    rw [horbit, card_univ] at horbitcard
    exact horbitcard.symm
  let enumerate : Fin (Fintype.card ι) → ι := fun i => f^[i.val] x
  have heinj : Injective enumerate := by
    intro i j hij
    apply Fin.ext
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (by rw [hperiod]; exact i.isLt)
      (by rw [hperiod]; exact j.isLt)).mp hij
  have hesurj : Surjective enumerate := by
    intro y
    have hy : y ∈ orbit := by rw [horbit]; exact mem_univ y
    obtain ⟨j, hj, hjy⟩ := mem_image.mp hy
    refine ⟨⟨j, ?_⟩, hjy⟩
    have hjlt : j < minimalPeriod f x := mem_range.mp hj
    rwa [hperiod] at hjlt
  refine ⟨⟨hinj, hsurj⟩, Equiv.ofBijective enumerate ⟨heinj, hesurj⟩, ?_⟩
  intro i
  change f^[((i.val + 1) % Fintype.card ι)] x = f (f^[i.val] x)
  have hindex : (i.val + 1) % Fintype.card ι =
      (i.val + 1) % minimalPeriod f x :=
    congrArg (fun k : ℕ => (i.val + 1) % k) hperiod.symm
  rw [hindex, iterate_mod_minimalPeriod_eq, iterate_succ_apply']

private theorem prime_product_cycle [Nonempty ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Injective p)
    (hsize : 2 ≤ Fintype.card ι)
    (hbalance : (∏ i, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i, p i) :
    ∃ P d : Fin (Fintype.card ι) → ℕ,
      (∀ i, (P i).Prime ∧ 2 ^ (Fintype.card ι - 1) < P i) ∧
      (∀ i, 2 * P ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) + 1 = d i * P i) ∧
      (∏ i, d i) = 2 ^ Fintype.card ι + 1 := by
  classical
  have hfactor (i : ι) : ∃ j, p i ∣ 2 * p j + 1 := by
    have hdiv : p i ∣ ∏ j, (2 * p j + 1) := by
      rw [hbalance]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem p (mem_univ i)) _
    obtain ⟨j, _, hj⟩ := ((hp i).prime.dvd_finsetProd_iff
      (fun j => 2 * p j + 1)).mp hdiv
    exact ⟨j, hj⟩
  choose f hf using hfactor
  obtain ⟨hbij, e, he⟩ := enumerate_cycle f
    (closed_subset_is_all p hp hi hbalance f hf)
  choose coefficient hc using hf
  have hcoeff : (∏ i, coefficient i) = 2 ^ Fintype.card ι + 1 := by
    apply Nat.eq_of_mul_eq_mul_left
      (show 0 < ∏ i, p i from prod_pos fun i _ => (hp i).pos)
    calc
      (∏ i, p i) * (∏ i, coefficient i) = ∏ i, (2 * p (f i) + 1) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ => (hc i).symm
      _ = ∏ i, (2 * p i + 1) :=
        Fintype.prod_equiv (Equiv.ofBijective f hbij) _ _ (fun _ => rfl)
      _ = (∏ i, p i) * (2 ^ Fintype.card ι + 1) := by rw [hbalance]; ring
  refine ⟨fun i => p (e i), fun i => coefficient (e i), ?_, ?_, ?_⟩
  · intro i
    exact ⟨hp _, large_prime p hp hsize hbalance _⟩
  · intro i
    change 2 * p (e ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩))) + 1 = coefficient (e i) * p (e i)
    rw [he i, hc (e i), mul_comm]
  · calc
      (∏ i, coefficient (e i)) = ∏ i, coefficient i :=
        Fintype.prod_equiv e _ _ (fun _ => rfl)
      _ = 2 ^ Fintype.card ι + 1 := hcoeff

end FiniteProducts

/-- Every squarefree fixed point with at least three distinct prime factors
produces one complete cycle of large primes with the prescribed multiplier
product.  The recurrence has a unique next residue modulo every odd modulus. -/
theorem squarefree_cycle {n r : ℕ} (hs : Squarefree n)
    (ha : OeisA245211.a n = n) (hr : n.primeFactors.card = r) (hr3 : 3 ≤ r) :
    ∃ p d : Fin r → ℕ,
      (∀ i, (p i).Prime ∧ 2 ^ (r - 1) < p i) ∧
      (∀ i, 2 * p ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) + 1 = d i * p i) ∧
      (∏ i, d i) = 2 ^ r + 1 := by
  classical
  let S := n.primeFactors
  have hcard : Fintype.card S = r := by simpa [S] using hr
  have hnonempty : S.Nonempty := card_pos.mp (by dsimp [S]; omega)
  let inst : Nonempty S := hnonempty.to_subtype
  have hbalance : (∏ i : S, (2 * (i : ℕ) + 1)) =
      (2 ^ Fintype.card S + 1) * ∏ i : S, (i : ℕ) := by
    calc
      (∏ i : S, (2 * (i : ℕ) + 1)) = ∏ p ∈ S, (2 * p + 1) :=
        prod_coe_sort S (fun p => 2 * p + 1)
      _ = (2 ^ S.card + 1) * ∏ p ∈ S, p := squarefree_fixed_point_product hs ha
      _ = (2 ^ Fintype.card S + 1) * ∏ i : S, (i : ℕ) := by
        rw [Fintype.card_coe]
        exact congrArg (fun v : ℕ => (2 ^ S.card + 1) * v)
          (prod_coe_sort S (fun p => p)).symm
  have hcycle := prime_product_cycle (fun i : S => (i : ℕ))
    (fun i => Nat.prime_of_mem_primeFactors i.property) Subtype.val_injective
    (by omega) hbalance
  cases hcard
  exact hcycle

/-- A fixed point forces a nonzero cyclic walk modulo each of the five primes. -/
def MultiplierTest (r : ℕ) [NeZero r] : Prop :=
  ∀ d : Fin r → ℕ, (∏ i, d i) = 2 ^ r + 1 →
    (∀ q ∈ ({3, 5, 11, 13, 19} : Finset ℕ), ∃ x : Fin r → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i + 1) + 1 = (d i : ZMod q) * x i)) → False

private theorem fixed_point_impossible {n r : ℕ} [NeZero r] (hr : 6 ≤ r)
    (test : MultiplierTest r) (hs : Squarefree n) (hcard : n.primeFactors.card = r) :
    OeisA245211.a n ≠ n := by
  intro ha
  obtain ⟨p, d, hp, hrec, hd⟩ := squarefree_cycle hs ha hcard (by omega)
  apply test d hd
  intro q hq
  have casesQ : q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 13 ∨ q = 19 := by
    simpa only [mem_insert, mem_singleton] using hq
  have primeQ : q.Prime := by
    rcases casesQ with rfl | rfl | rfl | rfl | rfl <;> decide
  have boundQ : q < 2 ^ (r-1) := by
    calc
      q < 2 ^ 5 := by rcases casesQ with rfl | rfl | rfl | rfl | rfl <;> decide
      _ ≤ 2 ^ (r-1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨fun i => (p i : ZMod q), ?_, ?_⟩
  · intro i h
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp h
    have heq := (Nat.prime_dvd_prime_iff_eq primeQ (hp i).1).mp hdiv
    exact (boundQ.trans (hp i).2).ne heq
  · intro i
    have he := congrArg (Nat.cast : ℕ → ZMod q) (hrec i)
    push_cast at he
    have idx : i + 1 = ⟨(i.val + 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩ := by
      apply Fin.ext
      change (i.val + (1 % r)) % r = (i.val + 1) % r
      rw [Nat.mod_eq_of_lt (by omega : 1 < r)]
    simpa only [idx] using he

theorem join (h267 : MultiplierTest 267) :
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro n hs hcard
  rcases hcard with hcard
  · exact fixed_point_impossible (by decide) h267 hs hcard

end CountsH3
namespace CountsH3

private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_comm 2 n, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [Nat.bit_true, if_true]
      rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
      rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

private def checkAll : List Certificate → List ℕ → Bool
  | [], _ => true
  | c :: cs, verified => check c verified && checkAll cs (c.prime :: verified)

private theorem checkAll_sound (cs : List Certificate) (verified : List ℕ)
    (hv : ∀ p ∈ verified, Nat.Prime p) (h : checkAll cs verified = true) :
    ∀ p ∈ cs.map Certificate.prime, Nat.Prime p := by
  induction cs generalizing verified with
  | nil => simp
  | cons c cs ih =>
    change (check c verified && checkAll cs (c.prime :: verified)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    have hp := check_sound hv hc
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hp
    · refine ih (c.prime :: verified) (fun r hr => ?_) hs p hmem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hv r hr

private def certificates : List Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨3739, 7, [2, 3, 7, 89]⟩,
  ⟨4273, 5, [2, 2, 2, 2, 3, 89]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨62020897, 15, [2, 2, 2, 2, 2, 3, 7, 17, 61, 89]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨2663, 5, [2, 11, 11, 11]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨283, 3, [2, 3, 47]⟩,
  ⟨91127, 5, [2, 7, 23, 283]⟩,
  ⟨2369303, 5, [2, 13, 91127]⟩,
  ⟨18584774046020617, 13, [2, 2, 2, 3, 7, 89, 197, 2663, 2369303]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨2221, 2, [2, 2, 3, 5, 37]⟩,
  ⟨1373, 2, [2, 2, 7, 7, 7]⟩,
  ⟨1657, 11, [2, 2, 2, 3, 3, 23]⟩,
  ⟨536869, 2, [2, 2, 3, 3, 3, 3, 1657]⟩,
  ⟨367, 6, [2, 3, 61]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨947, 2, [2, 11, 43]⟩,
  ⟨695099, 2, [2, 367, 947]⟩,
  ⟨1390199, 13, [2, 695099]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨336181, 2, [2, 2, 3, 5, 13, 431]⟩,
  ⟨316010141, 2, [2, 2, 5, 47, 336181]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨461, 2, [2, 2, 5, 23]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨1683397, 2, [2, 2, 3, 3, 3, 11, 13, 109]⟩,
  ⟨30301147, 3, [2, 3, 3, 1683397]⟩,
  ⟨162597166847881, 7, [2, 2, 2, 3, 5, 97, 461, 30301147]⟩,
  ⟨105307626864685948568012499365432914247, 5, [2, 1373, 536869, 1390199, 316010141, 162597166847881]⟩,
  ⟨7993364465170792998716337691033251350895453313, 5, [2, 2, 2, 2, 2, 2, 2, 3, 89, 2221, 105307626864685948568012499365432914247]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem certificates_valid : checkAll certificates [] = true := by decide +kernel
theorem certified {factors : List ℕ}
    (h : factors.all (fun p => (certificates.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound certificates [] (by simp) certificates_valid
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)


end CountsH3

namespace CountsH3
open Finset

/-- The product of all prime tokens assigned to one position. -/
def tokenMultiplier {ι : Type*} [DecidableEq ι] (L : List ℕ)
    (pos : Fin L.length → ι) (i : ι) : ℕ :=
  ∏ j : Fin L.length, if pos j = i then L[j] else 1

/-- Every factorization of a finite product of prime occurrences allocates
each occurrence to exactly one factor.  Repeated primes remain distinct
because the allocation is indexed by positions in the list. -/
theorem allocate_prime_tokens {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List ℕ) (hL : ∀ q ∈ L, Nat.Prime q)
    (d : ι → ℕ) (hprod : (∏ i, d i) = L.prod) :
    ∃ pos : Fin L.length → ι, ∀ i, d i = tokenMultiplier L pos i := by
  classical
  revert hprod
  revert d
  revert hL
  induction L with
  | nil =>
      intro hL d hprod
      refine ⟨Fin.elim0, ?_⟩
      intro i
      have hdiv : d i ∣ 1 := by
        simpa only [hprod, List.prod_nil] using
          (dvd_prod_of_mem d (mem_univ i))
      simpa [tokenMultiplier] using hdiv
  | cons q L ih =>
      intro hL d hprod
      have hq : q.Prime := hL q (by simp)
      have htailprime : ∀ t ∈ L, t.Prime := by
        intro t ht
        exact hL t (by simp [ht])
      have hqdiv : q ∣ ∏ i, d i := by
        rw [hprod, List.prod_cons]
        exact dvd_mul_right q L.prod
      obtain ⟨a, _, ha⟩ := (hq.prime.dvd_finsetProd_iff d).mp hqdiv
      obtain ⟨c, hc⟩ := ha
      let rest : ι → ℕ := fun i => if a = i then c else d i
      have hpoint (i : ι) : d i = (if a = i then q else 1) * rest i := by
        by_cases hai : a = i
        · subst i
          simpa [rest] using hc
        · simp [rest, hai]
      have hsplit : (∏ i, d i) = q * ∏ i, rest i := by
        calc
          (∏ i, d i) = ∏ i, ((if a = i then q else 1) * rest i) :=
            prod_congr rfl fun i _ => hpoint i
          _ = (∏ i : ι, if a = i then q else 1) * ∏ i, rest i :=
            prod_mul_distrib
          _ = q * ∏ i, rest i := by simp
      have hrest : (∏ i, rest i) = L.prod := by
        apply Nat.eq_of_mul_eq_mul_left hq.pos
        rw [← hsplit, hprod, List.prod_cons]
      obtain ⟨pos, hpos⟩ := ih htailprime rest hrest
      refine ⟨Fin.cons a pos, ?_⟩
      intro i
      rw [hpoint i, hpos i]
      simp [tokenMultiplier, Fin.prod_univ_succ]

namespace Common

abbrev State := ZMod 3 × ZMod 5 × ZMod 11 × ZMod 13 × ZMod 19
def advance (d : ℕ) (s : State) : State :=
  ((d*s.1-1)*2, (d*s.2.1-1)*3, (d*s.2.2.1-1)*6, (d*s.2.2.2.1-1)*7, (d*s.2.2.2.2-1)*10)
def live (s : State) : Bool :=
  s.1 != 0 && s.2.1 != 0 && s.2.2.1 != 0 && s.2.2.2.1 != 0 && s.2.2.2.2 != 0
abbrev base : State := (2,4,10,12,18)

/-- The position of a state in the lexicographic order used by the search trees. -/
def key (s : State) : ℕ :=
  s.1.val + 3 * (s.2.1.val + 5 * (s.2.2.1.val + 11 * (s.2.2.2.1.val + 13 * s.2.2.2.2.val)))

/-- Decoding a key back to its state. -/
def decode (k : ℕ) : State :=
  ((k : ZMod 3), ((k / 3 : ℕ) : ZMod 5), ((k / 3 / 5 : ℕ) : ZMod 11),
    ((k / 3 / 5 / 11 : ℕ) : ZMod 13), ((k / 3 / 5 / 11 / 13 : ℕ) : ZMod 19))

theorem cast_split {m : ℕ} [NeZero m] (x y : ℕ) : (((x + m * y : ℕ)) : ZMod m) = (x : ZMod m) := by
  simp

theorem div_split {m : ℕ} (x y : ℕ) (hx : x < m) : (x + m * y) / m = y := by
  have hm : 0 < m := by omega
  rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hx, zero_add]

theorem decode_key (s : State) : decode (key s) = s := by
  obtain ⟨a, b, c, e, f⟩ := s
  simp only [decode, key]
  rw [div_split _ _ (ZMod.val_lt a), div_split _ _ (ZMod.val_lt b), div_split _ _ (ZMod.val_lt c),
    div_split _ _ (ZMod.val_lt e)]
  simp only [cast_split, ZMod.natCast_zmod_val]

/-- Binary search trees of state keys, with short sorted lists of keys at the leaves. -/
inductive Tree where
  | nil
  | leaf (ks : List ℕ)
  | node (pivot : ℕ) (l r : Tree)

def Tree.mem : Tree → State → Bool
  | .nil, _ => false
  | .leaf ks, s => ks.contains (key s)
  | .node p l r, s => if key s < p then l.mem s else r.mem s

def Tree.toList : Tree → List State
  | .nil => []
  | .leaf ks => ks.map decode
  | .node _ l r => l.toList ++ r.toList

theorem Tree.mem_toList : ∀ (t : Tree) (s : State), t.mem s = true → s ∈ t.toList
  | .nil, _, h => by simp [Tree.mem] at h
  | .leaf ks, s, h => by
      simp only [Tree.mem, List.contains_iff_mem] at h
      simp only [Tree.toList, List.mem_map]
      exact ⟨key s, h, decode_key s⟩
  | .node p l r, s, h => by
      simp only [Tree.mem] at h
      simp only [Tree.toList, List.mem_append]
      split at h
      · exact Or.inl (Tree.mem_toList l s h)
      · exact Or.inr (Tree.mem_toList r s h)

theorem unit_ne (s : State) (hs : s ≠ base) : advance 1 s ≠ base := by
  intro h
  apply hs
  obtain ⟨a, b, c, e, f⟩ := s
  simp only [advance, Nat.cast_one, one_mul, Prod.mk.injEq] at h
  obtain ⟨ha, hb, hc, he, hf⟩ := h
  have ka : ∀ x : ZMod 3, (x - 1) * 2 = 2 → x = 2 := by decide
  have kb : ∀ x : ZMod 5, (x - 1) * 3 = 4 → x = 4 := by decide
  have kc : ∀ x : ZMod 11, (x - 1) * 6 = 10 → x = 10 := by decide
  have ke : ∀ x : ZMod 13, (x - 1) * 7 = 12 → x = 12 := by decide
  have kf : ∀ x : ZMod 19, (x - 1) * 10 = 18 → x = 18 := by decide
  rw [ka a ha, kb b hb, kc c hc, ke e he, kf f hf]

def unitRun (k : ℕ) (s : State) : Bool :=
  match k with
  | 0 => live s
  | k+1 => live s && unitRun k (advance 1 s)

theorem unitRun_sound (f : ℕ → State) (k : ℕ)
    (hl : ∀ i, live (f i) = true) (h : ∀ j < k, f (j+1) = advance 1 (f j)) :
    unitRun k (f 0) = true := by
  induction k generalizing f with
  | zero => exact hl 0
  | succ k ih =>
    simp only [unitRun, hl, Bool.true_and]
    rw [← h 0 (by omega)]
    exact ih (fun i => f (i+1)) (fun i => hl _) (fun j hj => h (j+1) (by omega))

/-- The unit walk in one coordinate. -/
def run {q : ℕ} (m : ZMod q) : ℕ → ZMod q → Bool
  | 0, x => x != 0
  | k+1, x => x != 0 && run m k ((x - 1) * m)

theorem unitRun_split : ∀ (k : ℕ) (s : State), unitRun k s = true →
    run 2 k s.1 = true ∧ run 3 k s.2.1 = true ∧ run 6 k s.2.2.1 = true ∧
      run 7 k s.2.2.2.1 = true ∧ run 10 k s.2.2.2.2 = true
  | 0, s, h => by
      simp only [unitRun, live, Bool.and_eq_true] at h
      simp only [run]
      tauto
  | k+1, s, h => by
      simp only [unitRun, live, Bool.and_eq_true] at h
      obtain ⟨hl, hr⟩ := h
      have ih := unitRun_split k _ hr
      simp only [advance, Nat.cast_one, one_mul] at ih
      simp only [run, Bool.and_eq_true]
      tauto

/-- Eighteen nonzero values of a unit walk force minus one in every coordinate,
since two generates the units modulo 3, 5, 11, 13 and 19. -/
theorem unitRun_base : ∀ s : State, unitRun 17 s = true → s = base := by
  intro s h
  obtain ⟨h3, h5, h11, h13, h19⟩ := unitRun_split 17 s h
  have k3 : ∀ x : ZMod 3, run 2 17 x = true → x = 2 := by decide
  have k5 : ∀ x : ZMod 5, run 3 17 x = true → x = 4 := by decide
  have k11 : ∀ x : ZMod 11, run 6 17 x = true → x = 10 := by decide
  have k13 : ∀ x : ZMod 13, run 7 17 x = true → x = 12 := by decide
  have k19 : ∀ x : ZMod 19, run 10 17 x = true → x = 18 := by decide
  obtain ⟨a, b, c, e, f⟩ := s
  simp only at h3 h5 h11 h13 h19
  rw [k3 a h3, k5 b h5, k11 c h11, k13 e h13, k19 f h19]

end Common

open Common

namespace Case267

private abbrev primes : List ℕ := [3, 3, 179, 3739, 4273, 62020897, 18584774046020617, 7993364465170792998716337691033251350895453313]
private abbrev total : ℕ := 2^267+1

private def divisors : List ℕ := [1, 3, 9, 179, 537, 1611, 3739, 4273, 11217, 12819, 33651, 38457, 669281, 764867, 2007843, 2294601, 6023529, 6883803, 15976747, 47930241, 62020897, 143790723, 186062691, 558188073, 2859837713, 8579513139, 11101740563, 25738539417, 33305221689, 99915665067, 231896133883, 265015292881, 695688401649, 795045878643, 2087065204947, 2385137635929, 41509407965057, 47437737425699, 124528223895171, 142313212277097, 373584671685513, 426939636831291, 990892180082059, 2972676540246177, 8918029620738531, 18584774046020617, 55754322138061851, 167262966414185553, 177369700234688561, 532109100704065683, 1596327302112197049, 3326674554237690443, 9980023662713071329, 29940070988139213987, 69488470158071086963, 79412739498646096441, 208465410474213260889, 238238218495938289323, 625396231422639782667, 714714655487814867969, 12438436158294724566377, 14214880370257651262939, 37315308474884173699131, 42644641110772953788817, 111945925424652521097393, 127933923332318861366451, 296924232985437754592899, 890772698956313263778697, 1152644356876517946833449, 2672318096868939791336091, 3457933070629553840500347, 10373799211888661521501041, 53149437704393358072128921, 159448313113180074216386763, 206323339880896712483187371, 478344939339540222649160289, 618970019642690137449562113, 1856910058928070412348686339, 4309737250361300603210265811, 4925249336933361186819327577, 12929211751083901809630797433, 14775748010800083560457982731, 38787635253251705428892392299, 44327244032400250681373948193, 771442967814672807974637580169, 881619631311071652440659636283, 2314328903444018423923912740507, 2644858893933214957321978908849, 6942986710332055271771738221521, 7934576681799644871965936726547, 18415507270793837477517465810403, 55246521812381512432552397431209, 165739565437144537297657192293627, 3296375801472096908475626380062137, 9889127404416290725426879140186411, 29667382213248872176280637420559233, 7993364465170792998716337691033251350895453313, 23980093395512378996149013073099754052686359939, 71940280186537136988447039219299262158059079817, 1430812239265571946770224446694951991810286143027, 4292436717796715840310673340084855975430858429081, 12877310153390147520932020020254567926292575287243, 29887189735273595022200386626773326800998099937307, 34155646359674798483514910953785083022376272006449, 89661569205820785066601159880319980402994299811921, 102466939079024395450544732861355249067128816019347, 268984707617462355199803479640959941208982899435763, 307400817237073186351634198584065747201386448058041, 5349806962613973508973869206192425497378659888777953, 6113860698381788928549169060727529861005352689154371, 16049420887841920526921607618577276492135979666333859, 18341582095145366785647507182182589583016058067463113, 48148262663525761580764822855731829476407938999001577, 55024746285436100356942521546547768749048174202389339, 127707961738824071529862252056202425420664881032112811, 383123885216472214589586756168607276261994643096338433, 495755634177817839981707112152791105608997767693881761, 1149371655649416643768760268505821828785983929289015299, 1487266902533453519945121336458373316826993303081645283, 4461800707600360559835364009375119950480979909244935849, 22859725151249508803845343118060234150299013704748193169, 68579175453748526411536029354180702450897041114244579507, 88740258517829393356725573075349607904010600417204835219, 205737526361245579234608088062542107352691123342733738521, 266220775553488180070176719226048823712031801251614505657, 798662326660464540210530157678146471136095403754843516971, 1853630316190860903691602892339285943872042653407423904379, 2118363824841815630241834490228876394267247461355956764753, 5560890948572582711074808677017857831616127960222271713137, 6355091474525446890725503470686629182801742384067870294259, 16682672845717748133224426031053573494848383880666815139411, 19065274423576340672176510412059887548405227152203610882777, 331799826598164101760796917728732183953095634959928878883841, 379187124646684997813288373750968874573837295582716260890787, 995399479794492305282390753186196551859286904879786636651523, 1137561373940054993439865121252906623721511886748148782672361, 2986198439383476915847172259558589655577860714639359909954569, 3412684121820164980319595363758719871164535660244446348017083, 7920562341083548641474219158965768838165238258009922343411467, 23761687023250645924422657476897306514495714774029767030234401, 71285061069751937773267972430691919543487144322089301090703203, 148554872452689623874960330275740871363292292133948525958954121, 445664617358068871624880990827222614089876876401845577876862363, 1336993852074206614874642972481667842269630629205536733630587089, 1417780659053955206823885229454872622031577648183776099470652593, 4253341977161865620471655688364617866094732944551328298411957779, 12760025931485596861414967065093853598284198833653984895235873337, 26591322169031442673617899119357615974029320291976786146652787659, 79773966507094328020853697358072847922087960875930358439958362977, 239321899521282984062561092074218543766263882627791075319875088931, 555446668100606503668476674900995118027349880288833538560529458419, 634774969990342762817705491268240743335347964288362051422610959033, 1666340004301819511005430024702985354082049640866500615681588375257, 1904324909971028288453116473804722230006043892865086154267832877099, 4999020012905458533016290074108956062246148922599501847044765125771, 5712974729913084865359349421414166690018131678595258462803498631297, 99424953590008564156657324807278126126895628571701203402334773057001, 113624719628271354544369282937015093057027285607616807204647361666907, 298274860770025692469971974421834378380686885715103610207004319171003, 340874158884814063633107848811045279171081856822850421613942085000721, 894824582310077077409915923265503135142060657145310830621012957513009, 1022622476654442190899323546433135837513245570468551264841826255002163, 2373423612793891590175400831851952139330866038474185710269142375824387, 7120270838381674770526202495555856417992598115422557130807427127473161, 9213506443236400535317655523117706181513000831333531731802119766266537, 21360812515145024311578607486667569253977794346267671392422281382419483, 27640519329709201605952966569353118544539002494000595195406359298799611, 82921557989127604817858899708059355633617007482001785586219077896398833, 424842826690106594641396748901499432940225020886879242138176485272565273, 1274528480070319783924190246704498298820675062660637726414529455817695819, 1649217653339315695821860338638069406490827148808702179992579438161710123, 3823585440210959351772570740113494896462025187981913179243588367453087457, 4947652960017947087465581015914208219472481446426106539977738314485130369, 14842958880053841262396743047742624658417444339278319619933214943455391107, 34449300591260901601552714000937103412677110108356075145208125806070581843, 39369313031949139487412342050281958513605052552288181089990457761256912601, 103347901773782704804658142002811310238031330325068225435624377418211745529, 118107939095847418462237026150845875540815157656864543269971373283770737803, 310043705321348114413974426008433930714093990975204676306873132254635236587, 354323817287542255386711078452537626622445472970593629809914119851312213409, 6166424805835701386677935806167741510869202709395737450992254519286634149897, 7047107032718895968246809227000470573935304406859584415108291939264987355579, 18499274417507104160033807418503224532607608128187212352976763557859902449691, 21141321098156687904740427681001411721805913220578753245324875817794962066737, 55497823252521312480101422255509673597822824384561637058930290673579707349073, 63423963294470063714221283043004235165417739661736259735974627453384886200211, 147201861426457832543434746926004242882369291493005509095474321569339596215139, 441605584279373497630304240778012728647107874479016527286422964708018788645417, 1324816752838120492890912722334038185941323623437049581859268894124056365936251, 26349133195335952025274819699754759475944103177247986128089903560911787722509881, 79047399586007856075824459099264278427832309531743958384269710682735363167529643, 237142198758023568227473377297792835283496928595231875152809132048206089502588929]

set_option maxRecDepth 100000 in
private def t0 : Tree :=
  (.node 22400 (.node 11623 (.node 6434 (.node 4475 (.node 3394 (.node 2789 (.node 2584 (.node 2420 (.leaf [2330,2336,2339,2345,2351,2354,2360,2369,2381,2384,2405,2414]) (.node 2510 (.leaf [2420,2426,2429,2435,2441,2444,2450,2459,2474,2495,2501,2504]) (.leaf [2510,2516,2525,2531,2534,2540,2546,2549,2570,2575,2576,2579]))) (.node 2660 (.leaf [2584,2585,2594,2600,2605,2606,2609,2615,2621,2624,2630,2639]) (.node 2714 (.leaf [2660,2665,2666,2669,2675,2680,2681,2684,2690,2696,2699,2705]) (.leaf [2714,2735,2741,2750,2756,2759,2764,2765,2771,2774,2779,2780])))) (.node 2999 (.node 2869 (.leaf [2789,2794,2795,2804,2824,2831,2834,2846,2849,2855,2861,2864]) (.node 2930 (.leaf [2869,2870,2875,2879,2899,2900,2905,2906,2909,2915,2921,2924]) (.leaf [2930,2936,2939,2945,2951,2954,2960,2965,2966,2969,2990,2996]))) (.node 3071 (.leaf [2999,3011,3014,3020,3026,3029,3035,3040,3041,3043,3044,3065]) (.node 3134 (.leaf [3071,3074,3080,3086,3089,3095,3101,3104,3110,3116,3125,3131]) (.leaf [3134,3320,3326,3329,3335,3341,3350,3355,3359,3364,3365,3374]))))) (.node 3830 (.node 3590 (.node 3449 (.leaf [3394,3395,3401,3404,3410,3416,3419,3425,3430,3431,3434,3446]) (.node 3524 (.leaf [3449,3455,3461,3464,3484,3485,3494,3500,3505,3506,3509,3515]) (.leaf [3524,3530,3536,3538,3539,3559,3560,3566,3569,3575,3581,3584]))) (.node 3655 (.leaf [3590,3595,3596,3599,3604,3605,3611,3614,3620,3625,3629,3649]) (.node 3734 (.leaf [3655,3656,3659,3665,3671,3673,3674,3680,3689,3695,3725,3733]) (.leaf [3734,3749,3754,3760,3761,3764,3775,3785,3791,3794,3814,3824])))) (.node 4025 (.node 3896 (.leaf [3830,3836,3839,3845,3851,3854,3860,3865,3866,3869,3890,3895]) (.node 3950 (.leaf [3896,3899,3905,3911,3914,3920,3926,3929,3934,3935,3940,3944]) (.leaf [3950,3959,3980,3985,3989,3995,4001,4010,4016,4018,4019,4024]))) (.node 4169 (.node 4100 (.leaf [4025,4030,4031,4034,4055,4061,4064,4070,4076,4079,4085,4094]) (.leaf [4100,4106,4109,4124,4144,4145,4151,4154,4159,4160,4165,4166])) (.node 4241 (.leaf [4169,4175,4180,4181,4184,4190,4196,4199,4219,4220,4229,4235]) (.leaf [4241,4244,4250,4255,4256,4259,4265,4270,4274,4280,4285,4289])))))) (.node 5474 (.node 4844 (.node 4669 (.node 4525 (.leaf [4475,4480,4481,4484,4490,4496,4499,4505,4511,4514,4519,4520]) (.node 4595 (.leaf [4525,4526,4529,4550,4555,4558,4559,4565,4570,4571,4574,4580]) (.leaf [4595,4604,4610,4616,4619,4640,4645,4646,4649,4655,4661,4664]))) (.node 4736 (.leaf [4669,4670,4676,4679,4685,4691,4694,4715,4720,4721,4724,4730]) (.node 4780 (.leaf [4736,4739,4745,4750,4751,4754,4759,4760,4766,4768,4769,4775]) (.leaf [4780,4781,4784,4805,4811,4814,4819,4820,4826,4829,4835,4841])))) (.node 5084 (.node 4925 (.leaf [4844,4856,4886,4889,4895,4900,4901,4904,4909,4910,4916,4919]) (.node 5009 (.leaf [4925,4934,4939,4940,4946,4949,4970,4976,4979,4985,4991,5000]) (.leaf [5009,5014,5015,5020,5024,5044,5045,5060,5066,5069,5075,5081]))) (.node 5165 (.leaf [5084,5090,5096,5099,5105,5113,5114,5135,5144,5150,5156,5159]) (.node 5234 (.leaf [5165,5173,5174,5180,5185,5186,5189,5210,5216,5219,5225,5231]) (.leaf [5234,5240,5246,5249,5254,5255,5261,5264,5270,5276,5279,5465]))))) (.node 5923 (.node 5719 (.node 5564 (.leaf [5474,5480,5486,5495,5501,5504,5515,5516,5519,5549,5554,5555]) (.node 5644 (.leaf [5564,5570,5576,5579,5584,5585,5590,5591,5594,5609,5636,5639]) (.leaf [5644,5645,5650,5651,5654,5666,5669,5675,5684,5705,5711,5714]))) (.node 5765 (.leaf [5719,5720,5726,5729,5735,5741,5744,5749,5750,5755,5756,5759]) (.node 5846 (.leaf [5765,5770,5771,5774,5795,5801,5810,5815,5816,5825,5831,5840]) (.leaf [5846,5870,5875,5876,5885,5894,5899,5900,5909,5915,5920,5921])))) (.node 6146 (.node 6005 (.leaf [5923,5930,5936,5939,5959,5960,5969,5974,5981,5990,5995,5999]) (.node 6074 (.leaf [6005,6011,6014,6041,6044,6050,6055,6056,6058,6059,6065,6071]) (.leaf [6074,6080,6085,6089,6094,6095,6101,6104,6125,6130,6131,6134]))) (.node 6305 (.node 6230 (.leaf [6146,6149,6155,6161,6164,6170,6176,6179,6199,6209,6215,6224]) (.leaf [6230,6236,6239,6245,6251,6254,6260,6269,6290,6296,6299,6304])) (.node 6379 (.leaf [6305,6311,6320,6326,6329,6334,6341,6344,6365,6370,6371,6374]) (.leaf [6379,6380,6386,6389,6395,6400,6401,6404,6410,6419,6425,6431]))))))) (.node 8939 (.node 7706 (.node 7085 (.node 6866 (.node 6710 (.leaf [6434,6620,6629,6635,6641,6650,6656,6659,6670,6674,6695,6704]) (.node 6800 (.leaf [6710,6716,6719,6725,6740,6749,6755,6761,6764,6785,6791,6794]) (.leaf [6800,6805,6806,6809,6815,6821,6824,6830,6835,6836,6839,6860]))) (.node 6926 (.leaf [6866,6869,6875,6881,6884,6890,6899,6905,6911,6913,6914,6920]) (.node 6995 (.leaf [6926,6928,6929,6950,6956,6959,6965,6971,6979,6980,6986,6989]) (.leaf [6995,7001,7004,7025,7031,7039,7040,7046,7049,7055,7064,7079])))) (.node 7301 (.node 7151 (.leaf [7085,7093,7094,7115,7121,7123,7124,7130,7136,7138,7139,7145]) (.node 7220 (.leaf [7151,7153,7154,7160,7166,7169,7190,7196,7199,7205,7211,7213]) (.leaf [7220,7225,7226,7229,7235,7241,7244,7250,7258,7259,7280,7289]))) (.node 7376 (.leaf [7301,7304,7310,7315,7316,7319,7325,7334,7355,7361,7364,7370]) (.node 7625 (.leaf [7376,7379,7385,7391,7394,7400,7408,7409,7415,7421,7424,7619]) (.leaf [7625,7631,7640,7645,7646,7649,7655,7661,7664,7691,7694,7700]))))) (.node 8216 (.node 7949 (.node 7784 (.leaf [7706,7709,7714,7715,7721,7724,7730,7739,7745,7751,7754,7775]) (.node 7865 (.leaf [7784,7790,7796,7799,7805,7814,7820,7826,7829,7850,7856,7859]) (.leaf [7865,7871,7874,7880,7886,7889,7904,7910,7916,7919,7945,7946]))) (.node 8036 (.leaf [7949,7955,7961,7964,7970,7978,7979,7985,7991,7994,8015,8021]) (.node 8120 (.leaf [8036,8039,8051,8060,8068,8075,8081,8084,8105,8110,8113,8114]) (.leaf [8120,8126,8129,8135,8150,8156,8159,8180,8189,8195,8204,8210])))) (.node 8459 (.node 8291 (.leaf [8216,8218,8219,8225,8231,8234,8240,8249,8270,8276,8279,8285]) (.node 8381 (.leaf [8291,8294,8300,8305,8309,8324,8351,8354,8360,8366,8369,8375]) (.leaf [8381,8390,8396,8399,8405,8414,8435,8441,8443,8444,8450,8456]))) (.node 8774 (.node 8525 (.leaf [8459,8464,8465,8471,8473,8474,8480,8485,8489,8510,8516,8519]) (.leaf [8525,8531,8534,8540,8546,8555,8561,8564,8570,8576,8579,8765])) (.node 8840 (.leaf [8774,8779,8780,8785,8786,8788,8795,8801,8804,8810,8816,8819]) (.leaf [8840,8855,8861,8870,8876,8879,8885,8894,8900,8909,8929,8930])))))) (.node 10331 (.node 9538 (.node 9185 (.node 9020 (.leaf [8939,8945,8954,8960,8966,8969,8975,8980,8984,9004,9005,9011]) (.node 9104 (.leaf [9020,9026,9034,9041,9049,9055,9056,9059,9065,9070,9074,9095]) (.leaf [9104,9110,9116,9119,9124,9125,9131,9134,9145,9149,9170,9179]))) (.node 9260 (.leaf [9185,9191,9193,9194,9200,9206,9214,9215,9224,9229,9236,9259]) (.node 9359 (.leaf [9260,9275,9280,9284,9290,9296,9304,9305,9341,9344,9349,9355]) (.leaf [9359,9365,9374,9401,9404,9455,9461,9470,9479,9500,9521,9530])))) (.node 9971 (.node 9805 (.leaf [9538,9551,9554,9560,9566,9569,9755,9760,9769,9791,9793,9799]) (.node 9884 (.leaf [9805,9829,9830,9835,9836,9844,9853,9854,9860,9866,9869,9880]) (.leaf [9884,9896,9899,9919,9920,9926,9929,9935,9941,9950,9956,9965]))) (.node 10165 (.node 10094 (.leaf [9971,9994,9995,10001,10016,10025,10030,10031,10040,10054,10061,10085]) (.leaf [10094,10105,10106,10109,10114,10115,10121,10124,10130,10136,10138,10160])) (.node 10225 (.leaf [10165,10166,10169,10181,10184,10190,10195,10196,10210,10211,10213,10214]) (.leaf [10225,10249,10250,10256,10259,10264,10271,10286,10294,10301,10324,10325]))))) (.node 11051 (.node 10630 (.node 10430 (.leaf [10331,10340,10349,10355,10360,10369,10376,10385,10391,10394,10415,10424]) (.node 10541 (.leaf [10430,10436,10451,10454,10465,10496,10499,10505,10510,10514,10520,10525]) (.leaf [10541,10550,10555,10559,10586,10589,10594,10595,10601,10610,10616,10624]))) (.node 10709 (.leaf [10630,10631,10634,10655,10661,10670,10676,10679,10685,10691,10699,10706]) (.node 10964 (.leaf [10709,10910,10916,10919,10925,10930,10931,10940,10946,10949,10955,10961]) (.leaf [10964,10985,11000,11009,11015,11024,11030,11036,11038,11039,11044,11045])))) (.node 11279 (.node 11120 (.leaf [11051,11054,11074,11075,11081,11084,11090,11099,11104,11105,11111,11114]) (.node 11189 (.leaf [11120,11126,11129,11150,11155,11156,11159,11165,11171,11174,11180,11186]) (.leaf [11189,11195,11204,11209,11210,11219,11239,11246,11255,11264,11270,11276]))) (.node 11450 (.node 11375 (.leaf [11279,11294,11315,11329,11330,11339,11345,11351,11354,11360,11365,11369]) (.leaf [11375,11380,11384,11405,11411,11414,11419,11426,11429,11435,11444,11449])) (.node 11546 (.leaf [11450,11459,11479,11480,11494,11504,11510,11515,11516,11519,11525,11531]) (.leaf [11546,11549,11576,11579,11585,11591,11594,11600,11606,11609,11615,11621])))))))) (.node 15769 (.node 13670 (.node 12650 (.node 12194 (.node 11990 (.node 11681 (.leaf [11623,11624,11645,11650,11651,11653,11654,11660,11666,11669,11675,11680]) (.node 11936 (.leaf [11681,11684,11690,11699,11705,11711,11714,11900,11909,11920,11924,11930]) (.leaf [11936,11939,11944,11945,11950,11951,11954,11974,11975,11981,11984,11989]))) (.node 12074 (.leaf [11990,11996,11999,12005,12014,12019,12020,12040,12041,12044,12065,12071]) (.node 12140 (.leaf [12074,12085,12089,12095,12101,12103,12109,12110,12115,12116,12119,12139]) (.leaf [12140,12146,12149,12155,12161,12163,12164,12170,12179,12184,12185,12190])))) (.node 12434 (.node 12266 (.leaf [12194,12200,12206,12209,12230,12236,12239,12245,12250,12251,12259,12260]) (.node 12359 (.leaf [12266,12269,12275,12281,12284,12310,12320,12326,12329,12335,12341,12356]) (.leaf [12359,12365,12371,12395,12401,12404,12409,12410,12418,12419,12425,12431]))) (.node 12494 (.leaf [12434,12439,12440,12445,12446,12449,12469,12470,12476,12479,12485,12491]) (.node 12566 (.leaf [12494,12500,12506,12509,12515,12521,12524,12530,12536,12538,12539,12560]) (.leaf [12566,12569,12580,12581,12584,12590,12596,12599,12611,12635,12640,12641]))))) (.node 13229 (.node 12860 (.node 12731 (.leaf [12650,12659,12665,12671,12680,12686,12688,12689,12695,12701,12724,12725]) (.node 12800 (.leaf [12731,12734,12740,12745,12746,12749,12755,12764,12770,12776,12779,12799]) (.leaf [12800,12805,12809,12814,12815,12824,12830,12835,12836,12839,12845,12854]))) (.node 13105 (.leaf [12860,12866,12869,13055,13060,13061,13064,13070,13085,13094,13099,13100]) (.node 13169 (.leaf [13105,13106,13109,13130,13136,13139,13145,13151,13154,13160,13165,13166]) (.leaf [13169,13174,13180,13181,13184,13189,13190,13196,13199,13220,13225,13226])))) (.node 13424 (.node 13304 (.leaf [13229,13241,13244,13250,13256,13258,13259,13265,13271,13274,13295,13301]) (.node 13349 (.leaf [13304,13309,13316,13319,13324,13325,13331,13334,13339,13340,13345,13346]) (.leaf [13349,13355,13361,13364,13384,13394,13399,13400,13406,13408,13409,13415]))) (.node 13529 (.node 13484 (.leaf [13424,13429,13430,13436,13439,13459,13460,13465,13466,13469,13480,13483]) (.leaf [13484,13490,13495,13496,13498,13499,13504,13505,13513,13514,13520,13526])) (.node 13625 (.leaf [13529,13550,13556,13571,13574,13580,13586,13589,13595,13600,13601,13604]) (.leaf [13625,13630,13634,13640,13646,13649,13654,13655,13660,13661,13664,13669])))))) (.node 14666 (.node 14240 (.node 14054 (.node 13724 (.leaf [13670,13675,13676,13679,13685,13691,13694,13714,13715,13720,13721,13723]) (.node 13811 (.leaf [13724,13730,13736,13745,13751,13754,13760,13766,13769,13790,13796,13805]) (.leaf [13811,13814,13820,13826,13829,13835,13841,13844,13850,13856,13859,14045]))) (.node 14119 (.leaf [14054,14065,14066,14068,14075,14081,14083,14084,14090,14095,14096,14099]) (.node 14180 (.leaf [14119,14120,14125,14126,14135,14141,14144,14155,14159,14165,14170,14174]) (.leaf [14180,14186,14189,14209,14210,14215,14219,14225,14230,14231,14233,14239])))) (.node 14450 (.node 14309 (.leaf [14240,14246,14249,14255,14260,14261,14264,14285,14291,14294,14300,14306]) (.node 14396 (.leaf [14309,14315,14321,14330,14335,14336,14339,14345,14354,14375,14381,14384]) (.leaf [14396,14399,14404,14405,14410,14411,14414,14419,14420,14425,14426,14429]))) (.node 14539 (.leaf [14450,14456,14459,14464,14465,14471,14473,14485,14486,14495,14504,14515]) (.node 14621 (.leaf [14539,14540,14546,14549,14560,14561,14570,14576,14579,14584,14585,14615]) (.leaf [14621,14624,14629,14630,14636,14639,14645,14651,14654,14659,14660,14665]))))) (.node 15254 (.node 14879 (.node 14726 (.leaf [14666,14669,14675,14680,14681,14684,14705,14710,14711,14713,14714,14725]) (.node 14800 (.leaf [14726,14729,14735,14744,14750,14755,14756,14759,14780,14786,14789,14795]) (.leaf [14800,14801,14804,14816,14819,14831,14834,14840,14849,14870,14876,14878]))) (.node 14960 (.leaf [14879,14885,14891,14894,14900,14906,14909,14920,14921,14924,14945,14954]) (.node 15011 (.leaf [14960,14965,14966,14969,14975,14981,14984,14995,14999,15004,15005,15010]) (.leaf [15011,15014,15200,15205,15209,15215,15224,15230,15239,15245,15250,15251])))) (.node 15484 (.node 15329 (.leaf [15254,15275,15281,15284,15290,15295,15296,15299,15305,15314,15320,15325]) (.node 15410 (.leaf [15329,15334,15335,15344,15365,15373,15374,15380,15389,15394,15400,15404]) (.leaf [15410,15419,15440,15446,15449,15455,15461,15464,15470,15475,15476,15479]))) (.node 15619 (.node 15539 (.leaf [15484,15485,15491,15493,15494,15499,15500,15506,15508,15509,15530,15536]) (.leaf [15539,15545,15551,15554,15559,15560,15566,15569,15574,15575,15581,15584])) (.node 15695 (.leaf [15619,15620,15626,15629,15635,15641,15643,15644,15649,15650,15665,15674]) (.leaf [15695,15704,15709,15710,15718,15719,15725,15731,15739,15740,15746,15749]))))))) (.node 17960 (.node 16864 (.node 16399 (.node 16004 (.node 15839 (.leaf [15769,15770,15775,15776,15779,15785,15800,15805,15809,15821,15830,15835]) (.node 15950 (.leaf [15839,15860,15866,15869,15881,15890,15896,15899,15905,15914,15935,15941]) (.leaf [15950,15956,15959,15965,15971,15974,15980,15988,15989,15995,16001,16003]))) (.node 16274 (.leaf [16004,16190,16199,16204,16211,16220,16226,16229,16234,16235,16244,16265]) (.node 16325 (.leaf [16274,16286,16289,16294,16295,16303,16304,16309,16310,16315,16316,16319]) (.leaf [16325,16331,16334,16354,16360,16361,16364,16370,16376,16379,16385,16394])))) (.node 16646 (.node 16475 (.leaf [16399,16406,16409,16429,16430,16436,16439,16445,16451,16460,16466,16469]) (.node 16565 (.leaf [16475,16481,16484,16490,16496,16499,16520,16541,16544,16550,16556,16559]) (.leaf [16565,16571,16573,16595,16601,16604,16615,16616,16625,16631,16634,16640]))) (.node 16721 (.leaf [16646,16655,16661,16664,16684,16685,16691,16694,16700,16708,16709,16715]) (.node 16783 (.leaf [16721,16724,16729,16730,16736,16739,16760,16765,16766,16775,16780,16781]) (.leaf [16783,16784,16789,16790,16796,16799,16805,16814,16825,16826,16856,16859]))))) (.node 17473 (.node 17111 (.node 16949 (.leaf [16864,16865,16874,16880,16886,16889,16895,16901,16904,16931,16940,16946]) (.node 17030 (.leaf [16949,16955,16961,16964,16979,16985,16991,16994,17014,17015,17021,17024]) (.leaf [17030,17036,17039,17045,17051,17054,17060,17066,17069,17090,17096,17105]))) (.node 17345 (.leaf [17111,17114,17119,17120,17126,17129,17134,17135,17140,17144,17156,17159]) (.node 17399 (.leaf [17345,17351,17354,17360,17366,17374,17375,17381,17384,17390,17395,17396]) (.leaf [17399,17420,17429,17434,17435,17444,17450,17455,17456,17459,17465,17471])))) (.node 17681 (.node 17534 (.leaf [17473,17474,17480,17486,17489,17509,17510,17516,17519,17525,17531,17533]) (.node 17609 (.leaf [17534,17540,17545,17549,17555,17560,17561,17564,17585,17594,17600,17606]) (.leaf [17609,17615,17620,17621,17624,17630,17636,17639,17645,17650,17654,17675]))) (.node 17818 (.node 17750 (.leaf [17681,17684,17690,17704,17705,17710,17711,17714,17720,17725,17726,17729]) (.leaf [17750,17755,17756,17759,17765,17774,17780,17789,17795,17801,17804,17810])) (.node 17890 (.leaf [17818,17819,17840,17846,17849,17855,17860,17861,17863,17870,17879,17885]) (.leaf [17890,17891,17894,17915,17924,17930,17935,17936,17939,17945,17950,17951])))))) (.node 19130 (.node 18551 (.node 18344 (.node 18029 (.leaf [17960,17965,17966,17969,17975,17981,17983,18005,18011,18014,18025,18026]) (.node 18101 (.leaf [18029,18035,18041,18043,18044,18050,18056,18059,18080,18086,18089,18095]) (.leaf [18101,18104,18110,18116,18119,18125,18134,18140,18146,18149,18335,18340]))) (.node 18425 (.leaf [18344,18349,18356,18365,18371,18374,18380,18386,18389,18410,18416,18419]) (.node 18499 (.leaf [18425,18430,18434,18439,18449,18454,18455,18464,18470,18475,18476,18479]) (.leaf [18499,18505,18509,18515,18521,18524,18530,18536,18538,18539,18544,18545])))) (.node 18809 (.node 18629 (.leaf [18551,18554,18575,18581,18584,18590,18599,18605,18611,18614,18620,18625]) (.node 18710 (.leaf [18629,18634,18641,18644,18671,18674,18680,18686,18695,18701,18704,18709]) (.leaf [18710,18719,18745,18749,18770,18776,18790,18791,18793,18794,18799,18806]))) (.node 18995 (.node 18914 (.leaf [18809,18830,18851,18860,18869,18874,18875,18880,18881,18884,18905,18910]) (.leaf [18914,18920,18925,18926,18929,18935,18941,18950,18958,18959,18965,18974])) (.node 19049 (.leaf [18995,19001,19004,19010,19016,19019,19025,19031,19034,19040,19045,19046]) (.leaf [19049,19070,19076,19079,19085,19091,19094,19100,19106,19109,19115,19124]))))) (.node 21851 (.node 19304 (.node 19189 (.leaf [19130,19135,19136,19139,19160,19165,19166,19169,19175,19180,19181,19184]) (.node 19256 (.leaf [19189,19190,19196,19199,19205,19210,19211,19214,19235,19241,19244,19250]) (.leaf [19256,19259,19265,19271,19274,19280,19286,19289,19295,19300,19301,19303]))) (.node 21689 (.leaf [19304,21635,21644,21650,21658,21659,21665,21671,21674,21680,21686,21688]) (.node 21775 (.leaf [21689,21710,21716,21719,21725,21731,21740,21746,21749,21755,21764,21770]) (.leaf [21775,21776,21779,21799,21800,21806,21809,21823,21830,21836,21839,21845])))) (.node 22084 (.node 21920 (.leaf [21851,21853,21854,21875,21884,21890,21895,21899,21905,21911,21914,21919]) (.node 22010 (.leaf [21920,21928,21929,21935,21940,21944,21965,21974,21979,21986,22001,22004]) (.leaf [22010,22016,22019,22039,22040,22046,22054,22055,22061,22064,22070,22079]))) (.node 22249 (.node 22169 (.leaf [22084,22085,22093,22094,22109,22129,22130,22135,22136,22145,22160,22166]) (.leaf [22169,22174,22175,22180,22181,22184,22205,22211,22214,22220,22229,22235])) (.node 22325 (.leaf [22249,22256,22259,22264,22265,22270,22271,22274,22295,22304,22316,22318]) (.leaf [22325,22331,22334,22340,22346,22349,22370,22376,22379,22385,22391,22394]))))))))) (.node 31655 (.node 27179 (.node 24950 (.node 23561 (.node 23081 (.node 22769 (.node 22640 (.leaf [22400,22406,22409,22415,22424,22430,22436,22439,22625,22630,22634,22639]) (.node 22714 (.leaf [22640,22646,22655,22661,22664,22669,22670,22679,22699,22700,22706,22709]) (.leaf [22714,22715,22724,22730,22735,22739,22744,22745,22751,22754,22760,22766]))) (.node 22844 (.leaf [22769,22790,22795,22798,22799,22804,22805,22810,22820,22829,22834,22835]) (.node 22976 (.leaf [22844,22865,22870,22880,22886,22889,22901,22910,22916,22919,22931,22934]) (.leaf [22976,22978,22979,22985,22994,22999,23030,23036,23039,23045,23060,23075])))) (.node 23321 (.node 23159 (.leaf [23081,23090,23096,23120,23126,23128,23129,23134,23135,23141,23150,23156]) (.node 23231 (.leaf [23159,23165,23170,23171,23174,23195,23201,23204,23210,23219,23224,23225]) (.leaf [23231,23234,23240,23249,23254,23255,23261,23264,23285,23294,23309,23315]))) (.node 23405 (.leaf [23321,23324,23336,23339,23360,23366,23368,23375,23384,23390,23396,23399]) (.node 23486 (.leaf [23405,23414,23420,23429,23449,23450,23455,23456,23459,23465,23471,23480]) (.leaf [23486,23489,23494,23504,23524,23525,23531,23540,23546,23549,23555,23560]))))) (.node 24206 (.node 23969 (.node 23789 (.leaf [23561,23564,23570,23575,23579,23585,23590,23591,23594,23780,23786,23788]) (.node 23879 (.leaf [23789,23801,23810,23816,23819,23825,23830,23834,23855,23864,23870,23876]) (.leaf [23879,23885,23894,23900,23906,23915,23924,23944,23945,23951,23954,23966]))) (.node 24044 (.leaf [23969,23974,23975,23984,23990,23995,23996,23999,24020,24026,24035,24041]) (.node 24125 (.leaf [24044,24056,24070,24071,24074,24080,24089,24109,24110,24116,24119,24124]) (.leaf [24125,24130,24131,24146,24149,24155,24164,24184,24185,24191,24194,24199])))) (.node 24440 (.node 24284 (.leaf [24206,24209,24215,24229,24230,24236,24239,24245,24251,24254,24275,24281]) (.node 24359 (.leaf [24284,24289,24296,24299,24305,24311,24314,24320,24325,24326,24329,24350]) (.leaf [24359,24364,24365,24371,24379,24380,24386,24389,24395,24401,24410,24419]))) (.node 24776 (.node 24530 (.leaf [24440,24449,24455,24460,24461,24476,24479,24485,24494,24515,24521,24524]) (.leaf [24530,24536,24539,24545,24551,24554,24560,24566,24569,24584,24769,24770])) (.node 24860 (.leaf [24776,24779,24784,24791,24800,24805,24815,24821,24824,24851,24853,24854]) (.leaf [24860,24869,24875,24881,24884,24889,24890,24899,24905,24911,24914,24935])))))) (.node 26009 (.node 25385 (.node 25181 (.node 25034 (.leaf [24950,24959,24964,24970,24974,24979,24980,24989,25010,25016,25019,25031]) (.node 25105 (.leaf [25034,25039,25040,25046,25049,25055,25064,25069,25070,25076,25079,25100]) (.leaf [25105,25106,25114,25115,25121,25130,25136,25139,25145,25150,25154,25175]))) (.node 25265 (.leaf [25181,25184,25190,25196,25199,25204,25205,25210,25211,25226,25229,25235]) (.node 25339 (.leaf [25265,25270,25274,25279,25280,25286,25295,25301,25309,25310,25316,25319]) (.leaf [25339,25340,25345,25346,25355,25361,25364,25369,25370,25375,25376,25384])))) (.node 25624 (.node 25484 (.leaf [25385,25400,25406,25430,25436,25439,25451,25454,25460,25469,25475,25481]) (.node 25550 (.leaf [25484,25505,25511,25514,25520,25525,25526,25529,25535,25541,25544,25549]) (.leaf [25550,25556,25559,25565,25571,25574,25595,25600,25601,25610,25615,25616]))) (.node 25694 (.leaf [25624,25625,25634,25640,25646,25649,25669,25670,25679,25684,25685,25691]) (.node 25933 (.leaf [25694,25700,25706,25709,25715,25720,25721,25724,25730,25736,25738,25925]) (.leaf [25933,25934,25940,25945,25949,25960,25964,25976,25979,26000,26005,26006]))))) (.node 26474 (.node 26231 (.node 26066 (.leaf [26009,26015,26021,26024,26029,26030,26035,26036,26039,26045,26054,26060]) (.node 26165 (.leaf [26066,26069,26090,26096,26099,26105,26111,26120,26129,26135,26141,26144]) (.leaf [26165,26180,26185,26186,26189,26195,26201,26204,26210,26219,26225,26230]))) (.node 26300 (.leaf [26231,26234,26255,26261,26264,26270,26276,26278,26279,26285,26291,26294]) (.node 26390 (.leaf [26300,26309,26330,26336,26345,26354,26360,26366,26369,26374,26381,26384]) (.leaf [26390,26396,26399,26420,26426,26429,26435,26444,26450,26456,26465,26470])))) (.node 26705 (.node 26560 (.leaf [26474,26495,26503,26504,26510,26516,26519,26525,26531,26534,26540,26549]) (.node 26630 (.leaf [26560,26561,26591,26593,26594,26600,26606,26609,26615,26620,26621,26624]) (.leaf [26630,26636,26639,26660,26666,26669,26675,26681,26684,26690,26696,26699]))) (.node 27040 (.node 26954 (.leaf [26705,26714,26726,26729,26915,26920,26923,26924,26936,26939,26945,26951]) (.leaf [26954,26960,26966,26969,26990,26999,27005,27014,27020,27026,27029,27035])) (.node 27119 (.leaf [27040,27041,27044,27049,27050,27056,27059,27080,27089,27100,27101,27110]) (.leaf [27119,27125,27130,27131,27133,27134,27155,27163,27164,27170,27176,27178]))))))) (.node 29405 (.node 28286 (.node 27689 (.node 27449 (.node 27275 (.leaf [27179,27194,27200,27209,27214,27215,27224,27244,27245,27251,27260,27266]) (.node 27365 (.leaf [27275,27281,27284,27290,27296,27335,27341,27343,27344,27350,27355,27359]) (.leaf [27365,27370,27371,27379,27380,27386,27389,27410,27416,27419,27431,27440]))) (.node 27515 (.leaf [27449,27455,27460,27461,27464,27485,27491,27494,27500,27506,27508,27509]) (.node 27596 (.leaf [27515,27524,27530,27538,27539,27544,27554,27575,27580,27581,27584,27590]) (.leaf [27596,27605,27614,27620,27626,27629,27650,27656,27671,27674,27680,27686])))) (.node 27869 (.node 27761 (.leaf [27689,27695,27701,27704,27710,27719,27740,27746,27749,27754,27755,27760]) (.node 27821 (.leaf [27761,27763,27764,27770,27776,27779,27784,27785,27790,27791,27794,27815]) (.leaf [27821,27824,27829,27830,27835,27836,27839,27845,27851,27854,27860,27865]))) (.node 28106 (.leaf [27869,27875,27881,27884,28070,28075,28076,28079,28085,28090,28094,28100]) (.node 28184 (.leaf [28106,28109,28115,28124,28145,28151,28154,28160,28166,28168,28169,28175]) (.leaf [28184,28199,28211,28214,28235,28244,28250,28265,28271,28274,28279,28285]))))) (.node 28750 (.node 28526 (.node 28346 (.leaf [28286,28288,28289,28310,28315,28319,28325,28331,28333,28334,28339,28340]) (.node 28439 (.leaf [28346,28349,28355,28361,28364,28370,28379,28400,28409,28414,28415,28424]) (.leaf [28439,28444,28445,28454,28474,28475,28481,28490,28499,28505,28514,28519]))) (.node 28609 (.leaf [28526,28529,28535,28544,28565,28571,28574,28579,28586,28595,28600,28601]) (.node 28679 (.leaf [28609,28610,28616,28619,28639,28640,28648,28655,28661,28664,28669,28676]) (.leaf [28679,28684,28685,28691,28693,28694,28700,28709,28730,28735,28739,28745])))) (.node 29141 (.node 28829 (.leaf [28750,28751,28754,28760,28766,28769,28775,28784,28805,28811,28814,28820]) (.node 29075 (.leaf [28829,28835,28840,28841,28844,28850,28859,28865,28871,28874,29066,29069]) (.leaf [29075,29081,29084,29090,29099,29104,29105,29110,29113,29114,29134,29135]))) (.node 29270 (.node 29201 (.leaf [29141,29144,29149,29150,29159,29164,29171,29174,29180,29185,29189,29195]) (.leaf [29201,29204,29225,29231,29234,29240,29245,29246,29249,29255,29261,29264])) (.node 29339 (.leaf [29270,29276,29279,29299,29300,29306,29315,29321,29324,29330,29335,29336]) (.leaf [29339,29344,29345,29350,29351,29353,29360,29365,29369,29390,29396,29399])))))) (.node 30506 (.node 29845 (.node 29639 (.node 29495 (.leaf [29405,29411,29414,29426,29435,29441,29471,29473,29474,29480,29486,29489]) (.node 29569 (.leaf [29495,29501,29519,29525,29530,29531,29534,29554,29555,29561,29563,29564]) (.leaf [29569,29579,29585,29590,29593,29594,29599,29600,29606,29609,29629,29630]))) (.node 29690 (.leaf [29639,29645,29651,29654,29659,29660,29665,29669,29675,29680,29681,29684]) (.node 29774 (.leaf [29690,29696,29699,29720,29729,29741,29750,29756,29758,29759,29770,29771]) (.leaf [29774,29795,29801,29810,29816,29818,29819,29825,29831,29833,29834,29840])))) (.node 30215 (.node 29906 (.leaf [29845,29846,29849,29860,29861,29864,29884,29885,29891,29894,29899,29900]) (.node 29975 (.leaf [29906,29909,29915,29924,29929,29930,29936,29939,29959,29960,29966,29969]) (.leaf [29975,29981,29984,29990,29995,29999,30005,30014,30020,30025,30026,30029]))) (.node 30380 (.node 30305 (.leaf [30215,30224,30236,30239,30245,30251,30254,30260,30266,30269,30290,30296]) (.leaf [30305,30310,30314,30320,30325,30326,30335,30344,30349,30350,30356,30359])) (.node 30455 (.leaf [30380,30386,30388,30389,30395,30404,30410,30419,30425,30430,30431,30434]) (.leaf [30455,30461,30464,30469,30470,30478,30479,30485,30491,30494,30499,30500]))))) (.node 30959 (.node 30733 (.node 30583 (.leaf [30506,30509,30514,30515,30521,30524,30545,30553,30554,30559,30560,30569]) (.node 30644 (.leaf [30583,30584,30590,30596,30599,30619,30620,30625,30626,30628,30629,30635]) (.leaf [30644,30650,30659,30674,30680,30685,30689,30710,30716,30719,30725,30731]))) (.node 30809 (.leaf [30733,30734,30740,30755,30763,30764,30785,30793,30794,30800,30805,30806]) (.node 30884 (.leaf [30809,30815,30821,30824,30830,30838,30839,30845,30851,30854,30875,30881]) (.leaf [30884,30890,30896,30899,30905,30910,30911,30913,30914,30926,30929,30956])))) (.node 31334 (.node 31019 (.leaf [30959,30965,30971,30973,30974,30980,30989,30994,30995,31001,31004,31016]) (.node 31280 (.leaf [31019,31205,31211,31214,31220,31226,31235,31241,31244,31250,31255,31259]) (.leaf [31280,31286,31289,31295,31300,31304,31309,31310,31316,31318,31319,31325]))) (.node 31475 (.node 31405 (.leaf [31334,31340,31346,31349,31369,31370,31378,31379,31385,31391,31399,31400]) (.leaf [31405,31406,31409,31414,31415,31420,31424,31445,31451,31454,31460,31469])) (.node 31559 (.leaf [31475,31484,31489,31496,31499,31505,31511,31514,31541,31544,31550,31556]) (.leaf [31559,31565,31574,31588,31616,31624,31625,31631,31633,31634,31646,31649])))))))) (.node 36176 (.node 34016 (.node 32726 (.node 32114 (.node 31886 (.node 31736 (.leaf [31655,31669,31670,31675,31676,31706,31709,31714,31715,31721,31730,31735]) (.node 31811 (.leaf [31736,31739,31745,31754,31775,31781,31784,31790,31796,31798,31799,31805]) (.leaf [31811,31814,31820,31826,31835,31840,31841,31843,31844,31865,31874,31880]))) (.node 31970 (.leaf [31886,31889,31895,31900,31901,31904,31916,31919,31940,31946,31955,31964]) (.node 32039 (.leaf [31970,31976,31979,31984,31985,31991,31993,31994,32000,32009,32030,32036]) (.leaf [32039,32045,32051,32060,32066,32069,32075,32080,32081,32084,32105,32111])))) (.node 32524 (.node 32171 (.leaf [32114,32120,32126,32129,32134,32135,32141,32150,32156,32159,32164,32165]) (.node 32414 (.leaf [32171,32174,32360,32366,32369,32374,32380,32384,32390,32399,32405,32411]) (.leaf [32414,32435,32444,32456,32459,32465,32474,32480,32486,32489,32495,32504]))) (.node 32578 (.leaf [32524,32525,32531,32534,32539,32540,32546,32549,32555,32561,32564,32575]) (.node 32650 (.leaf [32578,32579,32600,32606,32609,32614,32615,32624,32630,32635,32639,32645]) (.leaf [32650,32651,32654,32660,32669,32689,32690,32695,32699,32704,32710,32711]))))) (.node 33385 (.node 32939 (.node 32789 (.leaf [32726,32729,32734,32735,32741,32744,32765,32771,32774,32779,32780,32786]) (.node 32860 (.leaf [32789,32794,32795,32804,32810,32815,32816,32819,32825,32831,32834,32855]) (.leaf [32860,32864,32870,32876,32879,32885,32890,32894,32900,32906,32930,32935]))) (.node 33029 (.leaf [32939,32945,32951,32954,32966,32969,32975,32983,32984,32990,32999,33026]) (.node 33125 (.leaf [33029,33044,33050,33059,33065,33071,33074,33095,33101,33104,33110,33119]) (.leaf [33125,33131,33134,33140,33149,33161,33164,33350,33356,33359,33379,33380])))) (.node 33619 (.node 33470 (.leaf [33385,33386,33389,33394,33404,33425,33431,33434,33440,33446,33449,33461]) (.node 33551 (.leaf [33470,33476,33479,33485,33491,33494,33515,33524,33530,33535,33536,33545]) (.leaf [33551,33554,33560,33565,33566,33569,33590,33595,33596,33599,33604,33614]))) (.node 33800 (.node 33695 (.leaf [33619,33620,33626,33629,33635,33640,33641,33644,33650,33685,33689,33694]) (.leaf [33695,33703,33704,33716,33719,33730,33731,33761,33764,33776,33784,33785])) (.node 33899 (.leaf [33800,33806,33809,33820,33850,33853,33854,33860,33875,33884,33889,33898]) (.leaf [33899,33919,33920,33926,33935,33941,33943,33944,33959,33974,33989,34009])))))) (.node 35095 (.node 34669 (.node 34271 (.node 34106 (.leaf [34016,34019,34024,34039,34040,34049,34055,34064,34085,34091,34094,34100]) (.node 34196 (.leaf [34106,34109,34115,34120,34124,34130,34139,34151,34154,34175,34181,34184]) (.leaf [34196,34205,34211,34214,34220,34225,34226,34229,34250,34259,34264,34265]))) (.node 34511 (.leaf [34271,34274,34280,34286,34289,34295,34300,34301,34304,34310,34319,34505]) (.node 34595 (.leaf [34511,34514,34520,34526,34535,34544,34550,34559,34580,34585,34586,34589]) (.leaf [34595,34600,34601,34604,34610,34616,34619,34625,34634,34639,34640,34649])))) (.node 34865 (.node 34744 (.leaf [34669,34670,34679,34684,34685,34694,34700,34708,34709,34715,34721,34724]) (.node 34796 (.leaf [34744,34745,34750,34751,34754,34760,34766,34769,34775,34780,34781,34784]) (.leaf [34796,34799,34804,34805,34813,34814,34835,34840,34841,34844,34850,34856]))) (.node 34934 (.leaf [34865,34871,34874,34879,34880,34886,34889,34909,34910,34916,34925,34931]) (.node 35009 (.leaf [34934,34939,34940,34946,34949,34954,34955,34963,34964,34970,34979,35000]) (.leaf [35009,35015,35021,35030,35036,35039,35051,35054,35075,35080,35084,35090]))))) (.node 35711 (.node 35510 (.node 35174 (.leaf [35095,35105,35110,35114,35120,35126,35129,35135,35141,35144,35165,35171]) (.node 35261 (.leaf [35174,35186,35189,35204,35209,35210,35216,35219,35240,35246,35249,35255]) (.leaf [35261,35264,35270,35285,35294,35300,35306,35308,35309,35494,35501,35504]))) (.node 35584 (.leaf [35510,35516,35519,35525,35531,35534,35539,35540,35545,35549,35569,35579]) (.node 35660 (.leaf [35584,35585,35594,35600,35609,35615,35621,35624,35630,35635,35636,35639]) (.leaf [35660,35666,35669,35674,35675,35681,35684,35689,35690,35695,35699,35705])))) (.node 35879 (.node 35771 (.leaf [35711,35713,35714,35734,35735,35741,35744,35750,35756,35759,35765,35770]) (.node 35840 (.leaf [35771,35774,35779,35780,35789,35795,35800,35801,35803,35804,35831,35834]) (.leaf [35840,35845,35846,35849,35855,35860,35861,35864,35869,35870,35876,35878]))) (.node 36044 (.node 35945 (.leaf [35879,35900,35906,35908,35909,35921,35924,35929,35930,35935,35936,35939]) (.leaf [35945,35954,35990,35996,35999,36004,36011,36020,36026,36029,36035,36041])) (.node 36100 (.leaf [36044,36064,36065,36071,36074,36079,36080,36085,36086,36089,36094,36095]) (.leaf [36100,36104,36110,36116,36119,36125,36130,36131,36134,36155,36161,36164]))))))) (.node 38321 (.node 37241 (.node 36791 (.node 36394 (.node 36245 (.leaf [36176,36179,36185,36190,36191,36193,36194,36200,36206,36230,36235,36236]) (.node 36319 (.leaf [36245,36251,36254,36260,36266,36269,36275,36284,36290,36295,36296,36299]) (.leaf [36319,36320,36326,36329,36335,36341,36344,36350,36355,36359,36365,36374]))) (.node 36446 (.leaf [36394,36395,36401,36404,36410,36416,36419,36425,36431,36434,36439,36440]) (.node 36704 (.leaf [36446,36455,36461,36464,36650,36656,36659,36671,36680,36686,36689,36701]) (.leaf [36704,36725,36740,36748,36749,36755,36761,36764,36770,36776,36779,36785])))) (.node 37019 (.node 36869 (.leaf [36791,36794,36814,36824,36829,36830,36836,36839,36845,36851,36854,36866]) (.node 36944 (.leaf [36869,36890,36895,36899,36905,36910,36911,36914,36920,36926,36929,36941]) (.leaf [36944,36950,36956,36958,36959,36980,36985,36989,36994,36995,37010,37016]))) (.node 37079 (.leaf [37019,37024,37025,37030,37031,37034,37055,37061,37064,37069,37070,37078]) (.node 37159 (.leaf [37079,37090,37091,37094,37109,37114,37115,37121,37124,37145,37151,37154]) (.leaf [37159,37160,37165,37166,37169,37175,37184,37199,37219,37220,37229,37235]))))) (.node 37820 (.node 37445 (.node 37310 (.leaf [37241,37244,37250,37256,37259,37264,37265,37270,37271,37274,37280,37289]) (.node 37391 (.leaf [37310,37316,37319,37331,37334,37340,37346,37349,37355,37361,37364,37385]) (.leaf [37391,37393,37394,37400,37406,37415,37421,37423,37429,37430,37438,37439]))) (.node 37676 (.leaf [37445,37451,37454,37639,37640,37649,37655,37660,37661,37664,37670,37675]) (.node 37738 (.leaf [37676,37679,37684,37685,37691,37694,37720,37721,37724,37729,37730,37736]) (.leaf [37738,37739,37745,37754,37760,37769,37774,37781,37784,37805,37811,37814])))) (.node 38045 (.node 37901 (.leaf [37820,37826,37829,37835,37841,37849,37850,37859,37879,37880,37895,37900]) (.node 37970 (.leaf [37901,37904,37910,37916,37919,37930,37931,37934,37940,37945,37946,37949]) (.leaf [37970,37976,37979,37985,37991,38000,38006,38008,38015,38020,38021,38024]))) (.node 38189 (.node 38134 (.leaf [38045,38051,38053,38059,38060,38066,38069,38075,38080,38081,38096,38099]) (.leaf [38134,38135,38140,38144,38149,38156,38159,38165,38173,38174,38180,38186])) (.node 38260 (.leaf [38189,38210,38219,38225,38231,38234,38240,38245,38246,38249,38254,38255]) (.leaf [38260,38264,38270,38275,38276,38279,38300,38305,38306,38308,38309,38315])))))) (.node 39530 (.node 38893 (.node 38510 (.node 38381 (.leaf [38321,38323,38324,38329,38330,38336,38339,38344,38345,38351,38354,38375]) (.node 38441 (.leaf [38381,38384,38390,38398,38399,38405,38411,38414,38420,38426,38429,38435]) (.leaf [38441,38444,38471,38474,38479,38480,38486,38489,38495,38501,38504,38509]))) (.node 38570 (.leaf [38510,38516,38519,38539,38540,38545,38546,38549,38554,38555,38561,38564]) (.node 38816 (.leaf [38570,38576,38579,38585,38593,38594,38600,38605,38606,38609,38795,38804]) (.leaf [38816,38819,38830,38831,38834,38846,38849,38870,38875,38879,38885,38891])))) (.node 39104 (.node 38969 (.leaf [38893,38894,38900,38906,38909,38915,38924,38930,38935,38938,38939,38960]) (.node 39050 (.leaf [38969,38984,38989,38990,38996,38999,39011,39014,39035,39040,39043,39044]) (.leaf [39050,39056,39059,39064,39065,39071,39074,39080,39086,39089,39095,39101]))) (.node 39329 (.node 39224 (.leaf [39104,39124,39125,39134,39140,39146,39155,39164,39175,39179,39200,39209]) (.leaf [39224,39230,39239,39244,39254,39260,39269,39289,39290,39299,39310,39311])) (.node 39419 (.leaf [39329,39341,39364,39365,39371,39374,39380,39389,39395,39404,39409,39410]) (.leaf [39419,39425,39455,39464,39469,39476,39479,39491,39494,39499,39506,39509]))))) (.node 40166 (.node 39914 (.node 39596 (.leaf [39530,39539,39545,39553,39554,39560,39566,39568,39569,39575,39584,39590]) (.node 39835 (.leaf [39596,39598,39599,39785,39791,39794,39799,39806,39815,39821,39824,39830]) (.leaf [39835,39839,39859,39860,39866,39869,39875,39884,39890,39899,39904,39905]))) (.node 40024 (.leaf [39914,39920,39925,39926,39929,39959,39974,39980,39985,39989,39994,40004]) (.node 40085 (.leaf [40024,40025,40031,40040,40046,40049,40055,40061,40064,40069,40075,40079]) (.leaf [40085,40090,40091,40121,40124,40130,40136,40139,40145,40151,40153,40165])))) (.node 40451 (.node 40294 (.leaf [40166,40169,40199,40204,40205,40214,40220,40226,40229,40250,40255,40289]) (.node 40369 (.leaf [40294,40304,40309,40310,40316,40319,40325,40331,40334,40355,40361,40364]) (.leaf [40369,40370,40376,40379,40384,40385,40391,40394,40400,40409,40415,40445]))) (.node 40616 (.node 40526 (.leaf [40451,40454,40460,40466,40469,40475,40481,40484,40490,40496,40499,40520]) (.leaf [40526,40529,40535,40544,40550,40556,40559,40565,40574,40585,40588,40610])) (.node 40691 (.leaf [40616,40619,40624,40631,40634,40640,40649,40655,40661,40664,40684,40685]) (.leaf [40691,40694,40700,40705,40709,40715,40724,40730,40738,40739,40745,40754]))))))))))

set_option maxRecDepth 100000 in
private def t1 : Tree :=
  (.node 23194 (.node 11425 (.node 6988 (.node 4255 (.node 3004 (.node 2683 (.node 2473 (.leaf [2359,2374,2380,2383,2410,2413,2419,2434,2443,2449,2455,2458]) (.leaf [2473,2494,2515,2524,2530,2533,2608,2623,2659,2665,2668,2680])) (.node 2860 (.leaf [2683,2710,2713,2734,2740,2803,2824,2833,2839,2845,2848,2854]) (.leaf [2860,2869,2905,2908,2920,2938,2944,2953,2959,2965,2968,2995]))) (.node 3559 (.node 3343 (.leaf [3004,3034,3043,3064,3073,3079,3109,3115,3118,3130,3328,3334]) (.leaf [3343,3358,3424,3433,3439,3445,3484,3490,3508,3523,3535,3538])) (.node 3859 (.leaf [3559,3598,3604,3613,3625,3649,3670,3700,3754,3778,3850,3853]) (.node 4054 (.leaf [3859,3865,3868,3895,3898,3904,3919,3940,3979,3988,3994,4003]) (.leaf [4054,4060,4069,4084,4105,4144,4153,4159,4174,4195,4198,4225]))))) (.node 5638 (.node 4855 (.node 4639 (.leaf [4255,4258,4270,4498,4504,4513,4519,4549,4555,4570,4603,4615]) (.leaf [4639,4648,4663,4690,4729,4744,4804,4813,4819,4828,4834,4849])) (.node 5155 (.leaf [4855,4894,4924,4930,4945,4984,4990,4999,5050,5083,5095,5110]) (.leaf [5155,5173,5185,5188,5239,5254,5278,5494,5503,5584,5629,5635]))) (.node 6094 (.node 5935 (.leaf [5638,5644,5653,5659,5665,5704,5719,5743,5758,5764,5794,5929]) (.leaf [5935,5959,5980,5983,5989,5998,6010,6013,6043,6070,6079,6088])) (.node 6334 (.leaf [6094,6103,6130,6169,6178,6205,6250,6295,6310,6313,6319,6325]) (.node 6700 (.leaf [6334,6364,6370,6379,6409,6430,6625,6628,6640,6664,6670,6673]) (.leaf [6700,6739,6745,6760,6838,6874,6895,6904,6955,6970,6979,6985])))))) (.node 9298 (.node 7954 (.node 7300 (.node 7159 (.leaf [6988,7000,7039,7063,7075,7078,7090,7093,7114,7135,7138,7144]) (.leaf [7159,7168,7189,7204,7210,7213,7225,7234,7255,7279,7285,7288])) (.node 7705 (.leaf [7300,7303,7309,7315,7330,7354,7393,7408,7420,7609,7618,7648]) (.leaf [7705,7720,7729,7774,7825,7828,7849,7855,7885,7894,7900,7918]))) (.node 8488 (.node 8290 (.leaf [7954,7975,7990,8140,8185,8194,8200,8203,8209,8218,8248,8269]) (.leaf [8290,8293,8299,8305,8308,8350,8353,8383,8410,8443,8449,8455])) (.node 8875 (.leaf [8488,8518,8524,8545,8548,8770,8773,8785,8788,8809,8815,8839]) (.node 9058 (.leaf [8875,8884,8890,8893,8905,8968,8983,9019,9025,9028,9034,9049]) (.leaf [9058,9073,9115,9118,9178,9214,9220,9223,9274,9280,9283,9295]))))) (.node 10333 (.node 9889 (.node 9499 (.leaf [9298,9310,9340,9343,9370,9388,9403,9424,9430,9445,9475,9478]) (.leaf [9499,9538,9553,9754,9775,9784,9799,9808,9844,9868,9874,9880])) (.node 10090 (.leaf [9889,9919,9940,9943,9964,9970,9973,10000,10015,10030,10048,10054]) (.leaf [10090,10093,10105,10174,10183,10195,10210,10249,10258,10285,10300,10330]))) (.node 10660 (.node 10465 (.leaf [10333,10354,10360,10363,10369,10378,10393,10420,10423,10429,10450,10459]) (.leaf [10465,10468,10489,10498,10510,10513,10585,10603,10615,10618,10630,10654])) (.node 11080 (.leaf [10660,10663,10684,10708,10723,10918,10933,10954,11008,11014,11029,11035]) (.node 11248 (.leaf [11080,11083,11095,11098,11125,11155,11158,11170,11173,11185,11188,11200]) (.leaf [11248,11260,11263,11290,11293,11320,11353,11359,11368,11380,11410,11419]))))))) (.node 16333 (.node 13819 (.node 12565 (.node 12013 (.node 11665 (.leaf [11425,11443,11509,11518,11530,11539,11548,11590,11608,11620,11644,11653]) (.leaf [11665,11674,11680,11683,11710,11713,11899,11923,11929,11935,11998,12010])) (.node 12358 (.leaf [12013,12028,12073,12079,12094,12118,12139,12175,12178,12199,12229,12253]) (.leaf [12358,12370,12394,12400,12403,12415,12424,12448,12475,12508,12523,12559]))) (.node 13144 (.node 12820 (.leaf [12565,12595,12613,12685,12700,12730,12733,12739,12745,12748,12760,12769]) (.leaf [12820,12835,12838,13063,13078,13084,13090,13099,13108,13129,13135,13138])) (.node 13405 (.leaf [13144,13165,13183,13189,13234,13258,13273,13303,13315,13348,13393,13399]) (.node 13603 (.leaf [13405,13414,13420,13459,13489,13498,13513,13555,13564,13573,13579,13594]) (.leaf [13603,13660,13663,13675,13690,13693,13735,13738,13753,13765,13798,13810]))))) (.node 14920 (.node 14398 (.node 14218 (.leaf [13819,13825,13828,13843,13855,14053,14074,14083,14089,14098,14119,14209]) (.leaf [14218,14233,14245,14254,14263,14293,14308,14323,14329,14335,14353,14383])) (.node 14653 (.leaf [14398,14455,14515,14548,14560,14563,14575,14578,14590,14614,14620,14623]) (.leaf [14653,14668,14674,14719,14725,14740,14755,14758,14803,14809,14845,14893]))) (.node 15544 (.node 15283 (.leaf [14920,14944,14950,14968,14983,14998,15199,15214,15229,15238,15253,15274]) (.leaf [15283,15295,15313,15319,15364,15370,15403,15415,15418,15475,15484,15535])) (.node 15739 (.leaf [15544,15550,15553,15559,15580,15604,15694,15703,15715,15718,15724,15730]) (.node 15910 (.leaf [15739,15745,15778,15784,15808,15814,15820,15823,15868,15895,15898,15904]) (.leaf [15910,15955,15970,15973,16000,16189,16195,16204,16225,16228,16234,16294])))))) (.node 18343 (.node 17128 (.node 16765 (.node 16624 (.leaf [16333,16363,16375,16390,16408,16429,16435,16438,16450,16465,16498,16618]) (.leaf [16624,16630,16639,16645,16660,16693,16699,16720,16723,16729,16738,16759])) (.node 16900 (.leaf [16765,16783,16789,16795,16798,16804,16810,16828,16855,16864,16888,16894]) (.leaf [16900,16930,16948,16990,16993,17014,17023,17035,17038,17053,17095,17125]))) (.node 17638 (.node 17428 (.leaf [17128,17134,17140,17143,17158,17344,17350,17353,17365,17374,17383,17419]) (.leaf [17428,17458,17470,17473,17485,17545,17593,17599,17605,17614,17620,17623])) (.node 17854 (.leaf [17638,17644,17695,17698,17713,17779,17785,17803,17809,17815,17839,17845]) (.node 18019 (.leaf [17854,17863,17875,17893,17920,17950,17953,17965,17968,17980,17983,18004]) (.leaf [18019,18025,18034,18040,18043,18055,18058,18100,18118,18130,18133,18148]))))) (.node 21634 (.node 18775 (.node 18544 (.leaf [18343,18379,18388,18415,18418,18448,18460,18499,18505,18520,18529,18538]) (.leaf [18544,18550,18604,18610,18613,18625,18640,18685,18703,18739,18763,18769])) (.node 18949 (.leaf [18775,18793,18808,18844,18850,18853,18868,18874,18883,18910,18940,18943]) (.node 19108 (.leaf [18949,18958,18973,19000,19003,19009,19024,19048,19075,19090,19093,19099]) (.leaf [19108,19135,19159,19180,19183,19198,19210,19213,19270,19273,19285,19300])))) (.node 22180 (.node 21970 (.leaf [21634,21670,21688,21724,21769,21778,21805,21814,21880,21895,21925,21964]) (.leaf [21970,21994,22000,22009,22018,22069,22090,22108,22144,22150,22168,22174])) (.node 22378 (.leaf [22180,22210,22234,22255,22258,22270,22273,22294,22330,22333,22348,22375]) (.node 22864 (.leaf [22378,22438,22654,22675,22678,22714,22729,22744,22759,22795,22813,22843]) (.leaf [22864,22885,22909,22915,22990,23005,23008,23029,23050,23095,23125,23140])))))))) (.node 33073 (.node 27493 (.node 25315 (.node 24064 (.node 23548 (.node 23368 (.leaf [23194,23200,23203,23215,23248,23254,23260,23299,23314,23323,23359,23365]) (.leaf [23368,23374,23419,23425,23428,23449,23458,23464,23488,23500,23503,23530])) (.node 23905 (.leaf [23548,23554,23563,23569,23593,23788,23818,23833,23854,23863,23869,23890]) (.leaf [23905,23914,23920,23923,23974,23980,23995,23998,24028,24034,24040,24043]))) (.node 24493 (.node 24283 (.leaf [24064,24109,24145,24148,24184,24193,24205,24223,24229,24238,24244,24274]) (.leaf [24283,24304,24313,24358,24364,24394,24403,24415,24445,24448,24463,24469])) (.node 24868 (.leaf [24493,24520,24538,24550,24565,24583,24769,24775,24793,24799,24808,24865]) (.node 25120 (.leaf [24868,24913,24949,24958,24970,24988,25009,25033,25048,25063,25069,25108]) (.leaf [25120,25129,25135,25138,25153,25180,25183,25189,25234,25279,25288,25303]))))) (.node 26254 (.node 25708 (.node 25543 (.leaf [25315,25318,25369,25378,25393,25408,25429,25435,25438,25480,25483,25510]) (.leaf [25543,25549,25555,25570,25573,25600,25618,25630,25645,25678,25693,25705])) (.node 26020 (.leaf [25708,25714,25738,25924,25930,25933,25939,25945,25960,25969,25999,26014]) (.leaf [26020,26035,26050,26059,26095,26098,26113,26119,26164,26203,26218,26233]))) (.node 26614 (.node 26440 (.leaf [26254,26260,26263,26284,26299,26308,26329,26350,26365,26368,26383,26395]) (.leaf [26440,26464,26500,26515,26518,26524,26533,26539,26548,26563,26605,26608])) (.node 26968 (.leaf [26614,26623,26629,26638,26659,26668,26674,26689,26719,26920,26923,26950]) (.node 27160 (.leaf [26968,26989,27019,27025,27028,27034,27085,27088,27103,27109,27115,27130]) (.leaf [27160,27193,27208,27220,27253,27280,27298,27325,27334,27358,27433,27460])))))) (.node 30589 (.node 28828 (.node 27883 (.node 27688 (.leaf [27493,27508,27523,27538,27544,27550,27610,27619,27628,27664,27679,27685]) (.leaf [27688,27745,27748,27763,27769,27784,27790,27820,27838,27859,27865,27880])) (.node 28405 (.leaf [27883,28090,28120,28150,28159,28165,28240,28249,28318,28324,28333,28378]) (.leaf [28405,28435,28438,28444,28480,28498,28570,28573,28585,28645,28648,28810]))) (.node 29770 (.node 29338 (.leaf [28828,28834,28858,28870,29155,29158,29170,29179,29194,29239,29245,29308]) (.leaf [29338,29368,29479,29494,29500,29554,29593,29668,29674,29689,29725,29728])) (.node 30010 (.leaf [29770,29773,29800,29818,29845,29848,29893,29920,29929,29965,29980,29983]) (.node 30334 (.leaf [30010,30013,30019,30025,30223,30244,30253,30265,30268,30295,30298,30325]) (.leaf [30334,30358,30400,30415,30454,30478,30493,30523,30544,30568,30574,30583]))))) (.node 31915 (.node 31240 (.node 30814 (.leaf [30589,30619,30625,30649,30658,30664,30709,30739,30745,30748,30754,30784]) (.leaf [30814,30823,30844,30853,30883,30910,30928,30955,31018,31213,31219,31228])) (.node 31468 (.leaf [31240,31258,31294,31303,31315,31324,31339,31405,31408,31414,31423,31453]) (.node 31654 (.leaf [31468,31474,31480,31483,31489,31495,31498,31504,31543,31570,31618,31645]) (.leaf [31654,31675,31699,31714,31729,31774,31783,31795,31813,31834,31864,31894])))) (.node 32533 (.node 32134 (.leaf [31915,31948,31954,31963,31978,31990,32005,32029,32065,32074,32110,32113]) (.leaf [32134,32155,32359,32368,32383,32404,32413,32434,32458,32479,32485,32500])) (.node 32743 (.leaf [32533,32548,32653,32665,32668,32698,32704,32713,32719,32725,32728,32734]) (.node 32890 (.leaf [32743,32770,32779,32788,32803,32833,32854,32863,32869,32875,32878,32884]) (.leaf [32890,32908,32929,32938,32965,32983,33025,33034,33040,33043,33049,33070]))))))) (.node 36868 (.node 35038 (.node 33958 (.node 33604 (.node 33358 (.leaf [33073,33100,33103,33115,33124,33130,33133,33139,33145,33148,33163,33349]) (.leaf [33358,33370,33403,33430,33454,33490,33523,33535,33553,33565,33568,33598])) (.node 33775 (.leaf [33604,33610,33628,33634,33643,33649,33658,33679,33694,33730,33763,33769]) (.leaf [33775,33778,33784,33790,33793,33799,33853,33874,33880,33919,33925,33928]))) (.node 34300 (.node 34135 (.leaf [33958,33970,33973,34009,34015,34018,34030,34063,34105,34114,34123,34129]) (.leaf [34135,34138,34150,34180,34183,34195,34213,34219,34225,34255,34264,34294])) (.node 34669 (.leaf [34300,34303,34315,34504,34510,34588,34600,34615,34618,34624,34645,34648]) (.node 34840 (.leaf [34669,34675,34678,34690,34714,34720,34750,34759,34765,34795,34810,34834]) (.leaf [34840,34843,34849,34855,34864,34873,34888,34954,34963,34975,34978,35023]))))) (.node 35779 (.node 35569 (.node 35248 (.leaf [35038,35053,35083,35113,35119,35125,35128,35170,35173,35185,35200,35203]) (.leaf [35248,35263,35275,35278,35284,35308,35494,35503,35515,35524,35539,35548])) (.node 35683 (.leaf [35569,35578,35590,35608,35620,35629,35638,35659,35665,35668,35674,35680]) (.leaf [35683,35689,35695,35698,35710,35740,35743,35749,35755,35764,35770,35773]))) (.node 36154 (.node 36013 (.leaf [35779,35785,35800,35830,35833,35848,35860,35950,35953,35995,35998,36004]) (.leaf [36013,36019,36028,36034,36043,36070,36085,36094,36100,36103,36118,36130])) (.node 36274 (.leaf [36154,36163,36175,36178,36184,36190,36205,36208,36229,36244,36253,36265]) (.node 36439 (.leaf [36274,36283,36295,36319,36325,36340,36343,36364,36373,36415,36424,36433]) (.leaf [36439,36460,36463,36649,36658,36673,36733,36769,36778,36820,36829,36835])))))) (.node 38905 (.node 37825 (.node 37309 (.node 37093 (.leaf [36868,36949,36955,36979,36985,36988,37000,37003,37009,37060,37063,37078]) (.leaf [37093,37105,37150,37159,37168,37174,37198,37228,37234,37243,37270,37273])) (.node 37453 (.leaf [37309,37315,37324,37330,37333,37345,37348,37360,37363,37414,37435,37450]) (.leaf [37453,37654,37678,37684,37714,37723,37753,37765,37774,37783,37804,37813]))) (.node 38224 (.node 37984 (.leaf [37825,37828,37840,37849,37855,37885,37918,37930,37933,37945,37975,37978]) (.leaf [37984,37990,37999,38074,38083,38098,38113,38170,38179,38185,38209,38218])) (.node 38440 (.leaf [38224,38248,38254,38260,38305,38323,38350,38353,38395,38410,38419,38434]) (.node 38584 (.leaf [38440,38443,38470,38479,38488,38494,38509,38515,38518,38545,38548,38578]) (.leaf [38584,38590,38605,38794,38815,38818,38824,38830,38833,38848,38878,38884]))))) (.node 39949 (.node 39289 (.node 39133 (.leaf [38905,38914,38920,38923,38935,38998,39010,39049,39055,39070,39094,39103]) (.leaf [39133,39154,39160,39169,39175,39205,39214,39229,39235,39238,39250,39268])) (.node 39478 (.leaf [39289,39295,39313,39328,39334,39340,39343,39409,39418,39460,39463,39475]) (.node 39814 (.leaf [39478,39490,39493,39499,39508,39535,39553,39559,39568,39784,39799,39808]) (.leaf [39814,39823,39829,39868,39874,39880,39889,39895,39904,39910,39925,39928])))) (.node 40330 (.node 40063 (.leaf [39949,39958,39964,39970,39973,39994,40000,40024,40030,40045,40048,40060]) (.leaf [40063,40069,40114,40144,40189,40198,40210,40249,40258,40279,40285,40300])) (.node 40558 (.leaf [40330,40333,40363,40369,40375,40405,40408,40450,40459,40468,40480,40543]) (.node 40723 (.leaf [40558,40579,40609,40615,40618,40630,40639,40648,40654,40663,40684,40693]) (.leaf [40723,40738,40750])))))))))

set_option maxRecDepth 100000 in
private def t2 : Tree :=
  (.node 22675 (.node 11218 (.node 6724 (.node 4264 (.node 3034 (.node 2743 (.leaf [2350,2359,2374,2380,2443,2464,2470,2494,2548,2635,2689,2734]) (.leaf [2743,2758,2770,2773,2779,2800,2830,2845,2848,2875,2899,2944])) (.node 3583 (.leaf [3034,3070,3109,3124,3334,3355,3370,3373,3400,3403,3463,3514]) (.node 3823 (.leaf [3583,3589,3595,3604,3619,3664,3673,3685,3700,3754,3784,3814]) (.leaf [3823,3835,3949,3955,3979,3985,3988,4105,4108,4144,4150,4159])))) (.node 5515 (.node 4978 (.leaf [4264,4480,4519,4525,4564,4594,4618,4753,4819,4834,4945,4975]) (.leaf [4978,4999,5008,5044,5083,5095,5104,5113,5140,5143,5485,5503])) (.node 5803 (.leaf [5515,5563,5590,5605,5659,5665,5674,5680,5683,5734,5758,5794]) (.node 6100 (.leaf [5803,5830,5845,5875,5965,5968,5980,5998,6010,6034,6073,6085]) (.leaf [6100,6124,6130,6154,6160,6223,6265,6319,6625,6649,6658,6718]))))) (.node 9130 (.node 7633 (.node 7030 (.leaf [6724,6745,6748,6754,6760,6763,6790,6793,6835,6973,6988,7003]) (.leaf [7030,7060,7069,7129,7165,7228,7240,7279,7300,7309,7369,7609])) (.node 8020 (.leaf [7633,7648,7723,7750,7774,7783,7795,7879,7903,7915,7960,7990]) (.node 8314 (.leaf [8020,8038,8050,8068,8083,8104,8134,8155,8218,8230,8233,8245]) (.leaf [8314,8395,8410,8413,8464,8473,8539,8554,8770,8818,8890,8953])))) (.node 10048 (.node 9538 (.leaf [9130,9169,9199,9205,9235,9340,9373,9394,9400,9403,9439,9523]) (.leaf [9538,9553,9760,9775,9838,9865,9895,9934,9943,9958,10015,10033])) (.node 10384 (.leaf [10048,10054,10090,10099,10114,10165,10204,10255,10288,10300,10330,10378]) (.node 10615 (.leaf [10384,10390,10420,10444,10465,10468,10489,10534,10540,10579,10588,10594]) (.leaf [10615,10708,10714,10723,10909,10930,10954,10990,11029,11044,11098,11128])))))) (.node 15694 (.node 13393 (.node 12034 (.node 11539 (.leaf [11218,11239,11260,11278,11290,11314,11323,11368,11374,11404,11425,11428]) (.leaf [11539,11548,11569,11599,11620,11650,11905,11920,11944,11950,11980,12013])) (.node 12400 (.leaf [12034,12043,12088,12094,12109,12145,12235,12268,12283,12355,12358,12373]) (.node 12763 (.leaf [12400,12478,12499,12505,12508,12568,12598,12613,12664,12679,12688,12733]) (.leaf [12763,12769,12775,12778,12823,12838,13078,13090,13129,13138,13180,13384])))) (.node 14215 (.node 13744 (.leaf [13393,13414,13465,13510,13519,13525,13549,13555,13600,13678,13690,13738]) (.leaf [13744,13759,13789,13813,13825,13834,13849,13858,14044,14080,14155,14185])) (.node 14563 (.leaf [14215,14230,14293,14323,14380,14425,14449,14500,14515,14539,14545,14560]) (.node 14818 (.leaf [14563,14578,14590,14653,14659,14665,14674,14710,14719,14725,14728,14749]) (.leaf [14818,14914,14920,15199,15235,15244,15283,15469,15544,15559,15643,15658]))))) (.node 18139 (.node 16603 (.node 15934 (.leaf [15694,15700,15709,15715,15739,15745,15748,15790,15829,15895,15898,15913]) (.leaf [15934,15994,16198,16288,16303,16330,16354,16408,16435,16465,16519,16555])) (.node 17128 (.leaf [16603,16720,16738,16819,16849,16858,16879,16933,17059,17089,17095,17119]) (.node 17869 (.leaf [17128,17134,17374,17389,17419,17470,17485,17509,17695,17728,17749,17794]) (.leaf [17869,17884,17890,17914,17938,17944,17953,17965,17974,18058,18079,18085])))) (.node 19000 (.node 18634 (.leaf [18139,18370,18379,18415,18424,18430,18475,18514,18535,18544,18595,18628]) (.leaf [18634,18664,18784,18799,18805,18835,18838,18904,18913,18934,18955,18994])) (.node 21769 (.leaf [19000,19024,19114,19120,19138,19213,19273,21640,21649,21664,21688,21760]) (.node 22180 (.leaf [21769,21940,21973,21979,22015,22054,22060,22084,22135,22150,22153,22159]) (.leaf [22180,22249,22255,22294,22315,22318,22369,22378,22624,22630,22645,22660]))))))) (.node 31948 (.node 26605 (.node 24889 (.node 23410 (.node 23095 (.leaf [22675,22699,22738,22753,22828,22885,22888,22900,22984,23005,23029,23089]) (.leaf [23095,23125,23140,23155,23164,23209,23224,23239,23323,23329,23335,23398])) (.node 24244 (.leaf [23410,23413,23419,23425,23533,23779,23824,23875,23890,23914,24130,24190]) (.node 24445 (.leaf [24244,24250,24253,24274,24283,24289,24304,24310,24370,24373,24409,24439]) (.leaf [24445,24460,24469,24514,24544,24550,24775,24778,24784,24793,24820,24844])))) (.node 25483 (.node 25198 (.leaf [24889,24895,24910,24940,24943,24955,25030,25069,25105,25120,25129,25144]) (.leaf [25198,25234,25240,25264,25288,25309,25339,25384,25390,25399,25408,25429])) (.node 25669 (.leaf [25483,25504,25510,25549,25564,25570,25594,25600,25618,25630,25633,25648]) (.node 26254 (.leaf [25669,25729,25735,25924,25930,25933,26029,26035,26065,26185,26194,26230]) (.leaf [26254,26263,26275,26278,26290,26395,26398,26419,26455,26473,26500,26563]))))) (.node 29794 (.node 27463 (.node 27118 (.leaf [26605,26614,26620,26698,26728,26938,26944,26965,27034,27040,27079,27100]) (.leaf [27118,27154,27160,27199,27220,27253,27274,27295,27340,27349,27409,27424])) (.node 28339 (.leaf [27463,27490,27589,27598,27673,27703,27754,27775,27814,27853,28108,28123]) (.node 29080 (.leaf [28339,28399,28408,28444,28483,28564,28675,28678,28708,28768,28828,28873]) (.leaf [29080,29098,29170,29263,29278,29323,29338,29563,29635,29644,29650,29659])))) (.node 30844 (.node 30463 (.leaf [29794,29884,30028,30220,30250,30268,30295,30304,30319,30325,30358,30424]) (.leaf [30463,30493,30544,30598,30655,30679,30718,30730,30748,30754,30820,30835])) (.node 31405 (.leaf [30844,30874,30883,30925,30949,30955,31225,31243,31249,31255,31330,31345]) (.node 31654 (.leaf [31405,31423,31444,31483,31495,31540,31543,31558,31585,31588,31609,31615]) (.leaf [31654,31660,31663,31675,31750,31753,31804,31840,31864,31885,31915,31945])))))) (.node 36790 (.node 34249 (.node 32905 (.node 32503 (.leaf [31948,32029,32068,32143,32173,32389,32395,32398,32404,32473,32488,32494]) (.leaf [32503,32689,32719,32743,32764,32788,32794,32818,32824,32860,32875,32878])) (.node 33559 (.leaf [32905,32965,33025,33064,33154,33364,33400,33403,33433,33523,33535,33553]) (.node 33868 (.leaf [33559,33568,33589,33613,33619,33703,33715,33754,33763,33793,33799,33844]) (.leaf [33868,33898,33940,33958,33979,33988,34018,34048,34063,34084,34093,34153])))) (.node 35599 (.node 34999 (.leaf [34249,34285,34510,34540,34543,34639,34693,34714,34834,34864,34909,34939]) (.leaf [34999,35029,35044,35110,35143,35170,35188,35200,35284,35299,35494,35548])) (.node 36004 (.leaf [35599,35605,35614,35665,35743,35773,35824,35830,35833,35839,35848,35944]) (.node 36289 (.leaf [36004,36019,36040,36070,36073,36130,36133,36154,36169,36199,36229,36268]) (.leaf [36289,36319,36340,36358,36394,36430,36679,36700,36724,36754,36760,36775]))))) (.node 39034 (.node 37765 (.node 37270 (.leaf [36790,36820,36928,37003,37015,37030,37054,37099,37105,37183,37249,37258]) (.leaf [37270,37285,37315,37354,37384,37390,37414,37645,37678,37720,37723,37753])) (.node 38044 (.leaf [37765,37780,37825,37915,37930,37933,37945,37984,37990,37999,38020,38023]) (.node 38419 (.leaf [38044,38050,38083,38095,38134,38140,38155,38164,38260,38314,38374,38383]) (.leaf [38419,38479,38500,38503,38563,38584,38794,38800,38839,38920,38929,38935])))) (.node 39988 (.node 39409 (.leaf [39034,39079,39133,39160,39235,39244,39268,39310,39328,39334,39364,39403]) (.leaf [39409,39415,39433,39499,39565,39574,39598,39805,39814,39838,39919,39949])) (.node 40285 (.leaf [39988,40030,40069,40078,40114,40120,40153,40165,40204,40213,40240,40279]) (.node 40495 (.leaf [40285,40300,40309,40318,40324,40378,40393,40405,40420,40423,40450,40465]) (.leaf [40495,40498,40519,40558,40570,40573,40633,40645,40648,40654]))))))))

set_option maxRecDepth 100000 in
private def t3 : Tree :=
  (.node 22391 (.node 11186 (.node 6764 (.node 4085 (.node 3074 (.node 2669 (.leaf [2351,2360,2369,2405,2420,2429,2459,2534,2549,2579,2615,2621]) (.leaf [2669,2699,2765,2786,2789,2795,2825,2834,2870,2960,3026,3029])) (.node 3620 (.leaf [3074,3086,3101,3104,3326,3371,3410,3419,3449,3515,3575,3599]) (.leaf [3620,3686,3695,3761,3830,3890,3905,3950,4004,4025,4055,4079]))) (.node 5516 (.node 4646 (.leaf [4085,4091,4115,4145,4151,4154,4289,4475,4481,4484,4499,4529]) (.leaf [4646,4655,4679,4715,4805,4901,4919,4991,5075,5210,5270,5501])) (.node 6125 (.leaf [5516,5579,5585,5705,5726,5759,5891,5960,6011,6059,6065,6074]) (.leaf [6125,6131,6176,6209,6224,6254,6410,6431,6629,6656,6665,6674])))) (.node 8474 (.node 7619 (.node 7115 (.leaf [6764,6794,6836,6839,6860,6899,6920,6971,7001,7004,7049,7064]) (.leaf [7115,7121,7160,7166,7199,7205,7211,7235,7289,7304,7379,7391])) (.node 8150 (.leaf [7619,7649,7691,7700,7709,7796,7826,7895,7976,7979,8066,8081]) (.leaf [8150,8159,8186,8195,8225,8246,8285,8294,8354,8369,8375,8444]))) (.node 9881 (.node 8984 (.leaf [8474,8510,8540,8570,8579,8795,8840,8846,8849,8855,8861,8951]) (.leaf [8984,9014,9035,9041,9119,9224,9305,9365,9461,9536,9545,9851])) (.node 10505 (.leaf [9881,9950,10010,10121,10265,10280,10286,10331,10355,10415,10430,10490]) (.leaf [10505,10520,10586,10631,10661,10676,10691,10940,10994,11021,11075,11159]))))) (.node 15965 (.node 13790 (.node 12581 (.node 11936 (.leaf [11186,11249,11270,11279,11330,11360,11369,11435,11510,11576,11591,11669]) (.leaf [11936,11945,12101,12119,12149,12155,12170,12275,12311,12431,12440,12509])) (.node 13229 (.leaf [12581,12635,12680,12731,12800,12836,13055,13064,13085,13154,13199,13220]) (.leaf [13229,13259,13364,13415,13439,13514,13529,13580,13601,13631,13676,13766]))) (.node 14975 (.node 14345 (.leaf [13790,13844,14045,14054,14120,14126,14141,14144,14174,14189,14240,14261]) (.leaf [14345,14405,14681,14711,14759,14789,14801,14840,14879,14891,14906,14909])) (.node 15464 (.leaf [14975,14999,15011,15014,15209,15236,15275,15290,15344,15404,15410,15440]) (.leaf [15464,15470,15539,15569,15605,15665,15674,15806,15860,15881,15905,15944])))) (.node 18104 (.node 17045 (.node 16466 (.leaf [15965,15989,16001,16199,16205,16220,16244,16274,16319,16325,16406,16460]) (.leaf [16466,16529,16571,16631,16646,16739,16766,16856,16889,16904,16985,17036])) (.node 17684 (.leaf [17045,17054,17105,17114,17159,17354,17384,17480,17549,17561,17594,17624]) (.leaf [17684,17696,17720,17726,17729,17750,17756,17765,17780,17819,17915,18044]))) (.node 21665 (.node 18866 (.leaf [18104,18134,18149,18344,18374,18434,18479,18506,18509,18791,18845,18860]) (.leaf [18866,18875,18914,19049,19070,19094,19115,19205,19214,19235,19259,21635])) (.node 22091 (.leaf [21665,21725,21749,21764,21809,21845,21881,21896,21941,21944,21965,22055]) (.leaf [22091,22094,22160,22166,22169,22316,22325,22334,22340,22346,22349,22385])))))) (.node 31010 (.node 26924 (.node 24455 (.node 23456 (.node 23150 (.leaf [22391,22409,22634,22649,22676,22736,22865,22904,22979,22994,23006,23036]) (.leaf [23150,23171,23174,23195,23234,23324,23339,23366,23375,23390,23414,23426])) (.node 23954 (.leaf [23456,23465,23486,23495,23585,23591,23789,23825,23834,23864,23870,23945]) (.leaf [23954,24065,24071,24110,24134,24140,24155,24185,24275,24356,24380,24440]))) (.node 26000 (.node 25430 (.leaf [24455,24476,24575,24815,24845,24869,24881,24884,24890,25019,25025,25376]) (.leaf [25430,25445,25484,25535,25595,25616,25625,25685,25700,25715,25955,25979])) (.node 26309 (.leaf [26000,26024,26030,26069,26090,26144,26180,26189,26270,26276,26285,26294]) (.leaf [26309,26330,26345,26360,26399,26441,26456,26615,26669,26684,26699,26921])))) (.node 28766 (.node 27884 (.node 27440 (.leaf [26924,26930,27020,27026,27059,27116,27125,27170,27185,27194,27266,27386]) (.leaf [27440,27494,27500,27611,27680,27704,27710,27740,27749,27794,27815,27875])) (.node 28289 (.leaf [27884,28100,28145,28160,28169,28175,28214,28244,28250,28256,28271,28274]) (.leaf [28289,28340,28379,28409,28439,28454,28475,28505,28544,28610,28706,28736]))) (.node 30269 (.node 29561 (.leaf [28766,28769,28829,29069,29150,29156,29174,29189,29231,29396,29465,29480]) (.leaf [29561,29720,29729,29741,29834,29855,29900,29924,29984,29999,30245,30260])) (.node 30665 (.leaf [30269,30305,30389,30410,30434,30455,30470,30479,30509,30620,30629,30635]) (.leaf [30665,30719,30755,30794,30800,30809,30815,30884,30929,30974,30980,30995]))))) (.node 35774 (.node 33389 (.node 31994 (.node 31445 (.leaf [31010,31205,31235,31256,31295,31301,31310,31340,31349,31370,31379,31385]) (.leaf [31445,31475,31535,31565,31580,31706,31709,31790,31829,31910,31955,31964])) (.node 32564 (.leaf [31994,32030,32066,32135,32165,32369,32375,32435,32450,32459,32504,32549]) (.leaf [32564,32639,32654,32810,32834,32870,32930,32936,32990,33020,33074,33371]))) (.node 34721 (.node 34205 (.leaf [33389,33449,33515,33590,33845,33851,33944,33974,33986,34034,34124,34145]) (.leaf [34205,34274,34319,34520,34529,34601,34619,34676,34679,34706,34709,34715])) (.node 35204 (.leaf [34721,34769,34796,34814,34841,34865,34880,34916,34925,34979,35096,35195]) (.leaf [35204,35219,35246,35294,35510,35534,35549,35594,35660,35699,35705,35765])))) (.node 38090 (.node 36980 (.node 36449 (.leaf [35774,35921,35924,36011,36041,36044,36074,36179,36209,36245,36320,36359]) (.leaf [36449,36704,36734,36755,36761,36794,36824,36854,36869,36914,36920,36959])) (.node 37679 (.leaf [36980,36989,37019,37079,37121,37175,37184,37310,37394,37409,37640,37649]) (.leaf [37679,37685,37730,37769,37775,37784,37835,37880,37895,37901,37910,38045]))) (.node 39089 (.node 38585 (.leaf [38090,38144,38156,38264,38300,38375,38390,38399,38414,38444,38474,38519]) (.leaf [38585,38594,38834,38870,38894,38900,38939,38996,38999,39035,39065,39080])) (.node 39566 (.leaf [39089,39104,39179,39224,39269,39371,39410,39425,39464,39500,39536,39554]) (.node 40190 (.leaf [39566,39569,39599,39785,39794,39839,39860,39914,39929,39965,40055,40064]) (.leaf [40190,40226,40409,40421,40484,40499,40529,40571,40580,40589,40730]))))))))

set_option maxRecDepth 100000 in
private def t4 : Tree :=
  (.node 22138 (.node 11081 (.node 6206 (.node 4100 (.node 3029 (.node 2689 (.node 2449 (.leaf [2336,2338,2345,2353,2359,2360,2374,2384,2404,2405,2411,2441]) (.node 2530 (.leaf [2449,2450,2455,2458,2459,2464,2471,2474,2510,2516,2524,2525]) (.leaf [2530,2540,2548,2549,2579,2594,2600,2609,2615,2630,2636,2666]))) (.node 2899 (.node 2794 (.leaf [2689,2699,2704,2705,2714,2734,2756,2770,2773,2779,2780,2788]) (.leaf [2794,2800,2825,2833,2840,2848,2849,2855,2863,2869,2876,2879])) (.node 2954 (.leaf [2899,2900,2908,2909,2915,2923,2929,2930,2939,2945,2950,2953]) (.leaf [2954,2959,2960,2995,2996,2999,3004,3011,3019,3020,3025,3028])))) (.node 3664 (.node 3425 (.node 3131 (.leaf [3029,3034,3035,3043,3044,3074,3080,3086,3104,3109,3110,3119]) (.leaf [3131,3329,3334,3335,3344,3359,3370,3374,3401,3410,3416,3419])) (.node 3529 (.leaf [3425,3445,3449,3460,3463,3464,3485,3493,3500,3505,3514,3524]) (.leaf [3529,3536,3538,3575,3584,3589,3605,3610,3625,3628,3629,3655]))) (.node 3911 (.node 3793 (.leaf [3664,3671,3673,3679,3685,3700,3731,3740,3769,3770,3775,3778]) (.leaf [3793,3815,3823,3824,3836,3838,3839,3844,3850,3854,3869,3889])) (.node 3994 (.leaf [3911,3913,3928,3929,3934,3935,3943,3950,3979,3980,3985,3986]) (.leaf [3994,4000,4003,4009,4010,4019,4030,4033,4054,4055,4060,4070]))))) (.node 5104 (.node 4588 (.node 4244 (.leaf [4100,4123,4159,4165,4166,4174,4183,4198,4199,4220,4226,4241]) (.node 4496 (.leaf [4244,4250,4259,4265,4273,4274,4280,4288,4289,4475,4484,4489]) (.leaf [4496,4505,4519,4525,4529,4549,4550,4558,4565,4571,4574,4579]))) (.node 4895 (.node 4760 (.leaf [4588,4603,4609,4610,4618,4640,4679,4685,4694,4715,4730,4745]) (.leaf [4760,4768,4769,4784,4825,4829,4844,4858,4879,4885,4886,4888])) (.node 4990 (.leaf [4895,4904,4909,4910,4924,4933,4940,4949,4969,4975,4976,4985]) (.leaf [4990,4993,4999,5008,5009,5020,5044,5053,5065,5074,5075,5090])))) (.node 5681 (.node 5485 (.node 5209 (.leaf [5104,5105,5110,5135,5141,5165,5173,5174,5179,5180,5185,5186]) (.leaf [5209,5215,5225,5233,5234,5240,5248,5249,5260,5264,5279,5465])) (.node 5630 (.leaf [5485,5488,5494,5495,5509,5510,5555,5564,5578,5594,5599,5609]) (.leaf [5630,5635,5638,5639,5644,5645,5654,5659,5660,5669,5674,5680]))) (.node 5974 (.node 5845 (.leaf [5681,5683,5684,5705,5744,5750,5770,5774,5800,5810,5818,5824]) (.leaf [5845,5869,5876,5879,5885,5891,5899,5900,5906,5920,5930,5938])) (.node 6101 (.leaf [5974,5998,5999,6005,6035,6059,6064,6065,6073,6079,6085,6088]) (.leaf [6101,6104,6124,6125,6134,6140,6145,6160,6164,6175,6179,6200])))))) (.node 8321 (.node 7169 (.node 6671 (.node 6260 (.leaf [6206,6208,6209,6215,6230,6235,6236,6238,6239,6244,6251,6254]) (.node 6389 (.leaf [6260,6265,6269,6289,6298,6305,6311,6329,6335,6343,6380,6386]) (.leaf [6389,6395,6409,6415,6430,6434,6625,6640,6650,6655,6659,6670]))) (.node 6964 (.node 6755 (.leaf [6671,6673,6674,6701,6718,6725,6731,6733,6739,6745,6748,6749]) (.leaf [6755,6760,6785,6824,6839,6860,6884,6899,6905,6914,6929,6949])) (.node 7063 (.leaf [6964,6971,6973,6979,6985,6988,7003,7025,7040,7046,7055,7061]) (.leaf [7063,7079,7090,7094,7120,7121,7123,7129,7138,7159,7165,7166])))) (.node 7910 (.node 7615 (.node 7309 (.leaf [7169,7213,7228,7240,7255,7259,7279,7288,7289,7300,7303,7304]) (.leaf [7309,7310,7315,7318,7334,7400,7408,7409,7415,7420,7421,7423])) (.node 7750 (.leaf [7615,7639,7640,7645,7654,7693,7709,7721,7723,7729,7735,7736]) (.leaf [7750,7775,7783,7790,7795,7798,7804,7814,7859,7865,7874,7894]))) (.node 8081 (.node 7990 (.leaf [7910,7915,7916,7918,7939,7940,7946,7949,7963,7976,7978,7984]) (.leaf [7990,8014,8021,8024,8029,8035,8036,8038,8051,8065,8069,8075])) (.node 8240 (.leaf [8081,8113,8114,8125,8134,8158,8180,8188,8201,8204,8224,8225]) (.leaf [8240,8248,8270,8275,8279,8290,8293,8300,8308,8309,8314,8315]))))) (.node 9805 (.node 8906 (.node 8563 (.node 8465 (.leaf [8321,8323,8354,8366,8368,8369,8374,8381,8399,8413,8435,8458]) (.leaf [8465,8489,8510,8515,8516,8518,8539,8540,8548,8549,8554,8555])) (.node 8809 (.leaf [8563,8564,8569,8570,8579,8764,8770,8774,8789,8794,8801,8803]) (.leaf [8809,8815,8818,8839,8840,8848,8854,8876,8878,8885,8893,8905]))) (.node 9314 (.node 9125 (.leaf [8906,8959,8960,8983,9020,9026,9028,9041,9049,9100,9109,9118]) (.leaf [9125,9185,9191,9199,9200,9209,9220,9221,9235,9290,9298,9299])) (.node 9536 (.leaf [9314,9356,9385,9388,9394,9403,9424,9430,9433,9446,9523,9529]) (.leaf [9536,9538,9539,9544,9550,9568,9754,9755,9760,9776,9784,9791])))) (.node 10393 (.node 10129 (.node 9958 (.leaf [9805,9806,9829,9838,9865,9868,9880,9884,9889,9895,9926,9943]) (.leaf [9958,9964,10024,10039,10048,10054,10063,10085,10091,10099,10105,10123])) (.node 10273 (.leaf [10129,10138,10174,10181,10198,10204,10213,10219,10229,10255,10258,10270]) (.leaf [10273,10274,10279,10286,10288,10324,10334,10346,10348,10354,10375,10384]))) (.node 10691 (.node 10511 (.leaf [10393,10421,10429,10444,10450,10453,10459,10465,10468,10490,10495,10498]) (.leaf [10511,10514,10528,10541,10555,10609,10610,10616,10661,10663,10676,10690])) (.node 10949 (.leaf [10691,10693,10699,10706,10708,10721,10723,10910,10916,10933,10940,10948]) (.leaf [10949,10954,10961,10994,11008,11009,11020,11023,11044,11053,11054,11080]))))))) (.node 15539 (.node 13109 (.node 12044 (.node 11503 (.node 11248 (.leaf [11081,11084,11104,11105,11110,11129,11180,11189,11195,11200,11219,11245]) (.node 11345 (.leaf [11248,11249,11260,11261,11276,11279,11290,11294,11314,11320,11335,11336]) (.leaf [11345,11353,11359,11368,11369,11381,11428,11434,11444,11449,11455,11480]))) (.node 11684 (.node 11585 (.leaf [11503,11504,11509,11510,11518,11525,11534,11545,11549,11569,11576,11584]) (.leaf [11585,11590,11591,11593,11599,11606,11614,11645,11651,11669,11675,11681])) (.node 11951 (.leaf [11684,11690,11695,11696,11699,11713,11714,11899,11908,11929,11930,11950]) (.leaf [11951,11953,11954,11980,11990,11998,11999,12004,12019,12035,12041,12043])))) (.node 12539 (.node 12320 (.node 12229 (.leaf [12044,12070,12095,12110,12139,12140,12154,12164,12169,12200,12205,12209]) (.leaf [12229,12238,12239,12244,12250,12259,12268,12274,12275,12283,12304,12311])) (.node 12434 (.leaf [12320,12328,12329,12340,12343,12349,12365,12370,12403,12415,12419,12425]) (.leaf [12434,12440,12469,12479,12485,12494,12499,12500,12505,12508,12509,12529]))) (.node 12704 (.node 12643 (.leaf [12539,12560,12566,12589,12590,12596,12598,12604,12613,12614,12640,12641]) (.leaf [12643,12644,12659,12665,12673,12674,12679,12686,12694,12695,12700,12703])) (.node 12845 (.leaf [12704,12730,12733,12748,12763,12778,12800,12806,12823,12824,12830,12835]) (.leaf [12845,12865,12869,13055,13063,13064,13070,13076,13084,13091,13105,13108]))))) (.node 14284 (.node 13690 (.node 13409 (.node 13241 (.leaf [13109,13130,13138,13154,13159,13160,13166,13169,13184,13198,13199,13229]) (.leaf [13241,13258,13271,13274,13295,13318,13325,13331,13384,13393,13394,13405])) (.node 13558 (.leaf [13409,13424,13429,13439,13465,13466,13469,13484,13519,13525,13528,13529]) (.leaf [13558,13573,13579,13588,13625,13631,13633,13639,13648,13649,13679,13684]))) (.node 14089 (.node 13814 (.leaf [13690,13714,13723,13739,13744,13751,13754,13760,13765,13769,13798,13805]) (.leaf [13814,13820,13828,13829,13849,13855,13856,13858,14050,14051,14068,14075])) (.node 14174 (.leaf [14089,14090,14095,14099,14129,14143,14149,14158,14159,14164,14165,14170]) (.leaf [14174,14180,14185,14189,14210,14230,14234,14239,14240,14248,14254,14264])))) (.node 14714 (.node 14503 (.node 14345 (.leaf [14284,14285,14290,14291,14300,14308,14309,14314,14315,14324,14329,14344]) (.leaf [14345,14380,14389,14395,14411,14419,14425,14449,14450,14458,14489,14494])) (.node 14594 (.leaf [14503,14509,14549,14555,14561,14569,14570,14578,14579,14584,14590,14593]) (.leaf [14594,14620,14624,14636,14639,14651,14653,14659,14666,14680,14705,14710]))) (.node 14914 (.node 14833 (.leaf [14714,14719,14720,14725,14734,14750,14758,14795,14809,14810,14815,14825]) (.leaf [14833,14839,14845,14849,14869,14890,14891,14893,14899,14905,14908,14909])) (.node 15215 (.leaf [14914,14924,14944,14966,14990,14995,15004,15010,15013,15014,15209,15214]) (.leaf [15215,15223,15229,15230,15311,15371,15374,15395,15419,15445,15505,15538])))))) (.node 17788 (.node 16526 (.node 15838 (.node 15671 (.leaf [15539,15550,15560,15565,15568,15580,15604,15611,15629,15649,15659,15664]) (.node 15775 (.leaf [15671,15694,15701,15715,15724,15725,15731,15733,15740,15746,15749,15770]) (.leaf [15775,15785,15794,15805,15808,15815,15820,15823,15829,15830,15835,15836]))) (.node 16195 (.node 15935 (.leaf [15838,15860,15869,15875,15881,15890,15895,15896,15905,15913,15914,15934]) (.leaf [15935,15944,15950,15959,15970,15974,15980,15988,15989,15994,16004,16189])) (.node 16334 (.leaf [16195,16211,16219,16234,16241,16265,16270,16271,16273,16294,16304,16309]) (.leaf [16334,16370,16376,16384,16385,16399,16409,16465,16474,16475,16489,16490])))) (.node 17099 (.node 16864 (.node 16715 (.leaf [16526,16534,16540,16549,16594,16600,16633,16640,16648,16654,16663,16714]) (.leaf [16715,16724,16730,16739,16781,16784,16799,16811,16828,16849,16858,16859])) (.node 16984 (.leaf [16864,16879,16889,16894,16895,16925,16930,16954,16960,16961,16963,16964]) (.leaf [16984,16985,17015,17024,17035,17036,17044,17051,17065,17089,17090,17096]))) (.node 17471 (.node 17350 (.leaf [17099,17105,17111,17120,17126,17128,17129,17143,17144,17150,17155,17159]) (.leaf [17350,17353,17354,17365,17368,17375,17380,17383,17384,17396,17456,17470])) (.node 17674 (.leaf [17471,17474,17489,17519,17531,17548,17564,17585,17630,17636,17645,17654]) (.leaf [17674,17680,17684,17689,17698,17714,17720,17725,17749,17759,17765,17785]))))) (.node 18955 (.node 18356 (.node 18011 (.node 17920 (.leaf [17788,17800,17801,17803,17809,17819,17845,17861,17870,17884,17890,17915]) (.leaf [17920,17929,17930,17939,17944,17945,17954,17960,17965,17966,17969,18005])) (.node 18110 (.leaf [18011,18041,18043,18044,18050,18056,18079,18080,18085,18086,18095,18109]) (.leaf [18110,18116,18118,18119,18124,18133,18139,18140,18149,18340,18344,18349]))) (.node 18640 (.node 18478 (.leaf [18356,18364,18373,18379,18409,18410,18419,18424,18434,18446,18460,18475]) (.leaf [18478,18479,18499,18509,18515,18523,18536,18596,18599,18610,18611,18613])) (.node 18769 (.leaf [18640,18644,18664,18673,18679,18680,18685,18695,18704,18709,18740,18755]) (.leaf [18769,18776,18794,18835,18839,18851,18853,18880,18884,18905,18913,18944])))) (.node 21643 (.node 19166 (.node 19045 (.leaf [18955,18959,18970,18994,18995,19000,19004,19015,19024,19025,19034,19039]) (.leaf [19045,19070,19075,19091,19093,19094,19099,19106,19130,19136,19138,19160])) (.node 19241 (.leaf [19166,19174,19189,19190,19199,19204,19205,19211,19213,19214,19234,19240]) (.leaf [19241,19250,19256,19265,19271,19273,19274,19294,19301,19304,21640,21641]))) (.node 21851 (.node 21755 (.leaf [21643,21644,21650,21656,21674,21685,21688,21719,21724,21733,21739,21740]) (.leaf [21755,21760,21761,21764,21769,21778,21779,21809,21814,21835,21836,21839])) (.node 22018 (.leaf [21851,21854,21890,21905,21929,21941,21944,21988,22003,22004,22009,22015]) (.leaf [22018,22019,22060,22070,22078,22090,22094,22105,22109,22129,22130,22136])))))))) (.node 31570 (.node 26614 (.node 24485 (.node 23315 (.node 22654 (.node 22264 (.leaf [22138,22144,22160,22168,22174,22183,22184,22235,22243,22244,22250,22256]) (.node 22394 (.leaf [22264,22270,22271,22301,22304,22309,22315,22324,22325,22340,22349,22393]) (.leaf [22394,22400,22406,22409,22414,22415,22423,22424,22439,22624,22631,22634]))) (.node 22985 (.node 22799 (.leaf [22654,22679,22699,22705,22708,22715,22724,22736,22751,22768,22769,22796]) (.leaf [22799,22840,22843,22864,22873,22888,22895,22909,22915,22924,22954,22984])) (.node 23194 (.leaf [22985,22991,22993,23005,23035,23053,23068,23069,23080,23125,23129,23141]) (.leaf [23194,23204,23210,23219,23224,23230,23245,23249,23264,23284,23291,23294])))) (.node 23914 (.node 23495 (.node 23399 (.leaf [23315,23320,23324,23329,23330,23339,23359,23368,23375,23389,23396,23398]) (.leaf [23399,23419,23420,23425,23426,23429,23459,23465,23470,23474,23480,23489])) (.node 23803 (.leaf [23495,23503,23525,23548,23561,23575,23578,23591,23594,23779,23785,23788]) (.leaf [23803,23804,23809,23810,23818,23825,23830,23863,23864,23869,23884,23909]))) (.node 24244 (.node 24073 (.leaf [23914,23915,23920,23923,23924,23953,23995,24020,24041,24043,24050,24065]) (.leaf [24073,24074,24080,24088,24089,24110,24125,24146,24160,24164,24185,24200])) (.node 24365 (.leaf [24244,24250,24254,24275,24283,24290,24296,24304,24305,24310,24329,24358]) (.leaf [24365,24370,24410,24415,24418,24419,24439,24449,24455,24470,24475,24479]))))) (.node 25459 (.node 24988 (.node 24575 (.leaf [24485,24490,24514,24520,24521,24524,24530,24538,24544,24550,24551,24574]) (.node 24884 (.leaf [24575,24583,24584,24770,24775,24790,24799,24800,24808,24869,24880,24883]) (.leaf [24884,24889,24890,24895,24905,24943,24944,24955,24959,24965,24979,24980]))) (.node 25244 (.node 25121 (.leaf [24988,25018,25019,25034,25060,25075,25079,25099,25105,25109,25114,25120]) (.leaf [25121,25123,25129,25130,25144,25195,25198,25199,25204,25211,25214,25235])) (.node 25378 (.leaf [25244,25264,25289,25294,25301,25303,25315,25339,25346,25349,25355,25369]) (.leaf [25378,25393,25394,25400,25406,25409,25429,25430,25438,25444,25445,25450])))) (.node 26015 (.node 25685 (.node 25555 (.leaf [25459,25460,25468,25474,25480,25504,25511,25513,25514,25520,25541,25544]) (.leaf [25555,25565,25570,25574,25594,25595,25603,25624,25625,25630,25640,25648])) (.node 25954 (.leaf [25685,25700,25706,25715,25729,25730,25739,25930,25931,25934,25939,25945]) (.leaf [25954,25960,25963,25964,25970,25975,25976,25978,25999,26005,26008,26009]))) (.node 26309 (.node 26129 (.leaf [26015,26021,26024,26030,26038,26039,26050,26059,26069,26090,26099,26128]) (.leaf [26129,26174,26180,26189,26201,26219,26225,26263,26276,26278,26290,26308])) (.node 26426 (.leaf [26309,26353,26354,26368,26369,26375,26383,26384,26395,26399,26419,26420]) (.leaf [26426,26428,26443,26444,26450,26464,26474,26510,26549,26585,26590,26609])))))) (.node 29105 (.node 27689 (.node 27163 (.node 26968 (.leaf [26614,26623,26635,26666,26675,26681,26683,26704,26711,26719,26729,26920]) (.node 27086 (.leaf [26968,26989,26990,26995,26998,27005,27014,27028,27034,27035,27058,27080]) (.leaf [27086,27089,27101,27110,27115,27116,27118,27119,27125,27130,27134,27160]))) (.node 27454 (.node 27281 (.leaf [27163,27169,27176,27185,27208,27220,27251,27253,27254,27259,27265,27275]) (.leaf [27281,27283,27326,27335,27340,27341,27418,27430,27431,27439,27446,27449])) (.node 27584 (.leaf [27454,27461,27494,27506,27509,27515,27523,27539,27544,27550,27551,27554]) (.leaf [27584,27595,27598,27604,27605,27610,27614,27619,27620,27650,27674,27688])))) (.node 28288 (.node 27881 (.node 27814 (.leaf [27689,27695,27703,27709,27716,27718,27740,27746,27749,27755,27770,27784]) (.leaf [27814,27815,27820,27821,27823,27824,27830,27836,27839,27853,27865,27866])) (.node 28154 (.leaf [27881,27883,27884,28069,28076,28079,28114,28115,28121,28144,28145,28151]) (.leaf [28154,28159,28160,28168,28183,28184,28210,28214,28234,28235,28244,28259]))) (.node 28595 (.node 28399 (.leaf [28288,28310,28325,28340,28348,28355,28360,28361,28364,28375,28376,28379]) (.leaf [28399,28400,28421,28439,28445,28475,28514,28520,28528,28544,28574,28586])) (.node 28753 (.leaf [28595,28601,28616,28619,28646,28649,28685,28706,28730,28739,28745,28751]) (.leaf [28753,28760,28769,28805,28811,28825,28828,28850,28865,28873,29089,29099]))))) (.node 30460 (.node 29729 (.node 29419 (.node 29264 (.leaf [29105,29113,29114,29135,29143,29155,29158,29159,29173,29189,29204,29240]) (.leaf [29264,29270,29278,29279,29300,29315,29323,29330,29354,29396,29398,29411])) (.node 29591 (.leaf [29419,29420,29444,29480,29494,29495,29504,29510,29555,29561,29563,29585]) (.leaf [29591,29594,29608,29636,29638,29653,29666,29674,29675,29683,29699,29720]))) (.node 30224 (.node 29894 (.leaf [29729,29734,29749,29750,29771,29774,29795,29803,29815,29819,29840,29849]) (.leaf [29894,29915,29923,29975,29984,29990,29995,29996,30005,30014,30020,30029])) (.node 30335 (.leaf [30224,30229,30236,30238,30250,30259,30265,30269,30295,30314,30325,30326]) (.leaf [30335,30349,30350,30355,30358,30359,30395,30400,30419,30424,30425,30434])))) (.node 31001 (.node 30724 (.node 30619 (.leaf [30460,30479,30500,30505,30509,30523,30524,30544,30559,30584,30590,30595]) (.leaf [30619,30643,30644,30650,30665,30670,30673,30685,30688,30689,30710,30715])) (.node 30850 (.leaf [30724,30725,30739,30740,30761,30784,30808,30809,30823,30829,30839,30844]) (.leaf [30850,30874,30875,30884,30890,30913,30926,30955,30956,30974,30988,30995]))) (.node 31340 (.node 31235 (.leaf [31001,31003,31004,31009,31010,31016,31018,31019,31205,31210,31214,31228]) (.leaf [31235,31250,31255,31259,31295,31301,31304,31309,31316,31331,31333,31339])) (.node 31468 (.leaf [31340,31345,31348,31349,31375,31385,31405,31414,31415,31423,31450,31460]) (.leaf [31468,31469,31474,31475,31481,31499,31504,31505,31513,31550,31559,31564]))))))) (.node 36334 (.node 34124 (.node 32669 (.node 31948 (.node 31675 (.leaf [31570,31580,31588,31609,31619,31625,31631,31640,31646,31660,31663,31669]) (.node 31871 (.leaf [31675,31723,31751,31775,31784,31796,31804,31813,31826,31834,31835,31870]) (.leaf [31871,31879,31885,31886,31888,31900,31904,31915,31919,31939,31940,31945]))) (.node 32174 (.node 32050 (.leaf [31948,31955,31961,31978,31979,31985,32000,32009,32035,32036,32039,32044]) (.leaf [32050,32053,32074,32083,32111,32114,32126,32135,32143,32150,32159,32165])) (.node 32504 (.leaf [32174,32399,32404,32414,32435,32459,32473,32479,32488,32489,32501,32503]) (.leaf [32504,32533,32534,32546,32548,32555,32560,32570,32578,32609,32630,32638])))) (.node 33620 (.node 33029 (.node 32860 (.leaf [32669,32689,32696,32698,32729,32743,32773,32794,32824,32833,32854,32855]) (.leaf [32860,32864,32869,32885,32908,32938,32959,32960,32966,32968,32974,32984])) (.node 33404 (.leaf [33029,33055,33059,33094,33145,33149,33155,33163,33359,33388,33389,33403]) (.leaf [33404,33464,33469,33470,33478,33493,33559,33569,33598,33599,33614,33619]))) (.node 33875 (.node 33731 (.leaf [33620,33625,33644,33655,33658,33679,33694,33700,33701,33709,33718,33724]) (.leaf [33731,33734,33755,33763,33784,33790,33791,33809,33823,33845,33854,33859])) (.node 34040 (.leaf [33875,33883,33898,33920,33925,33944,33971,34010,34019,34024,34033,34034]) (.leaf [34040,34046,34048,34049,34061,34063,34064,34085,34100,34120,34121,34123]))))) (.node 35164 (.node 34724 (.node 34514 (.node 34249 (.leaf [34124,34136,34139,34145,34154,34181,34183,34196,34204,34205,34214,34220]) (.leaf [34249,34256,34258,34265,34280,34289,34309,34310,34319,34504,34510,34513])) (.node 34595 (.leaf [34514,34525,34526,34534,34540,34543,34544,34549,34558,34580,34588,34594]) (.leaf [34595,34610,34633,34646,34648,34649,34679,34700,34709,34715,34721,34723]))) (.node 34933 (.node 34849 (.leaf [34724,34760,34768,34769,34774,34775,34783,34804,34805,34814,34840,34841]) (.leaf [34849,34856,34864,34865,34870,34874,34879,34880,34885,34888,34909,34925])) (.node 35020 (.leaf [34933,34934,34946,34948,34954,34955,34963,34969,34978,34979,34999,35006]) (.leaf [35020,35030,35045,35074,35081,35083,35084,35099,35104,35113,35114,35120])))) (.node 35788 (.node 35534 (.node 35255 (.leaf [35164,35173,35174,35179,35185,35188,35195,35201,35204,35209,35216,35240]) (.leaf [35255,35264,35278,35293,35294,35308,35309,35504,35509,35515,35530,35533])) (.node 35675 (.leaf [35534,35539,35540,35549,35575,35578,35579,35594,35600,35608,35629,35639]) (.leaf [35675,35696,35698,35699,35704,35714,35740,35750,35759,35770,35771,35785]))) (.node 36064 (.node 35951 (.leaf [35788,35789,35800,35824,35833,35869,35876,35899,35906,35936,35938,35944]) (.leaf [35951,35953,35966,35969,35996,36004,36019,36025,36029,36034,36043,36044])) (.node 36208 (.leaf [36064,36070,36080,36103,36110,36115,36134,36154,36184,36185,36190,36200]) (.leaf [36208,36229,36230,36245,36253,36260,36268,36269,36296,36298,36299,36325])))))) (.node 38548 (.node 37655 (.node 36794 (.node 36425 (.leaf [36334,36340,36350,36358,36364,36371,36374,36394,36410,36415,36416,36424]) (.node 36689 (.leaf [36425,36430,36431,36434,36446,36464,36655,36658,36659,36670,36673,36680]) (.leaf [36689,36700,36701,36704,36724,36725,36755,36760,36763,36770,36778,36790]))) (.node 37235 (.node 37033 (.leaf [36794,36815,36824,36854,36869,36905,36910,36959,36989,37009,37015,37019]) (.leaf [37033,37054,37079,37090,37094,37124,37160,37165,37175,37183,37190,37219])) (.node 37385 (.leaf [37235,37240,37249,37250,37265,37280,37285,37289,37316,37318,37324,37339]) (.leaf [37385,37390,37421,37439,37444,37445,37451,37454,37639,37646,37648,37649])))) (.node 38135 (.node 37910 (.node 37766 (.leaf [37655,37670,37675,37679,37691,37715,37720,37730,37738,37739,37750,37760]) (.leaf [37766,37780,37784,37804,37805,37825,37826,37844,37880,37889,37894,37900])) (.node 38015 (.leaf [37910,37915,37918,37919,37934,37969,37979,37984,37985,37990,38005,38014]) (.leaf [38015,38020,38023,38024,38050,38051,38060,38066,38074,38081,38083,38134]))) (.node 38375 (.node 38234 (.leaf [38135,38140,38141,38143,38144,38155,38164,38171,38174,38189,38215,38231]) (.leaf [38234,38255,38305,38306,38309,38315,38320,38329,38330,38344,38350,38351])) (.node 38440 (.leaf [38375,38380,38381,38384,38390,38398,38399,38404,38413,38419,38426,38428]) (.leaf [38440,38441,38443,38444,38470,38479,38495,38500,38501,38509,38510,38546]))))) (.node 40000 (.node 39224 (.node 38920 (.node 38804 (.leaf [38548,38555,38561,38564,38578,38585,38591,38594,38599,38600,38609,38803]) (.leaf [38804,38819,38824,38834,38839,38845,38848,38876,38885,38899,38908,38914])) (.node 39058 (.leaf [38920,38924,38938,38939,38959,38968,38983,38990,38998,39010,39011,39014]) (.leaf [39058,39059,39073,39089,39095,39134,39154,39163,39164,39175,39176,39208]))) (.node 39560 (.node 39365 (.leaf [39224,39238,39244,39245,39250,39259,39260,39268,39269,39290,39295,39340]) (.leaf [39365,39370,39389,39401,39415,39419,39454,39464,39469,39508,39509,39550])) (.node 39884 (.leaf [39560,39569,39584,39590,39784,39790,39808,39814,39824,39838,39839,39875]) (.leaf [39884,39890,39896,39904,39919,39928,39929,39955,39959,39970,39988,39989])))) (.node 40480 (.node 40300 (.node 40135 (.leaf [40000,40003,40004,40033,40034,40045,40049,40054,40070,40075,40114,40120]) (.leaf [40135,40136,40159,40160,40165,40169,40219,40234,40240,40249,40255,40289])) (.node 40379 (.leaf [40300,40309,40315,40319,40330,40331,40354,40361,40364,40369,40370,40378]) (.leaf [40379,40391,40394,40399,40408,40420,40423,40444,40450,40454,40459,40474]))) (.node 40645 (.node 40559 (.leaf [40480,40484,40495,40498,40519,40525,40529,40535,40543,40549,40550,40558]) (.leaf [40559,40565,40570,40574,40585,40586,40588,40610,40619,40630,40639,40640])) (.node 40709 (.leaf [40645,40646,40648,40649,40655,40661,40664,40684,40691,40700,40706,40708]) (.leaf [40709,40714,40715,40724,40738,40739,40744,40745,40751])))))))))

set_option maxRecDepth 100000 in
private def t5 : Tree :=
  (.node 22679 (.node 11530 (.node 6860 (.node 4289 (.node 3133 (.node 2734 (.node 2414 (.leaf [2330,2335,2339,2345,2360,2366,2368,2369,2374,2375,2380,2384]) (.node 2594 (.leaf [2414,2429,2440,2449,2450,2455,2464,2495,2504,2534,2549,2569]) (.leaf [2594,2606,2636,2665,2666,2669,2675,2689,2699,2704,2713,2714]))) (.node 2831 (.leaf [2734,2735,2743,2756,2759,2764,2774,2785,2789,2795,2804,2830]) (.node 2999 (.leaf [2831,2840,2876,2879,2915,2929,2930,2945,2950,2960,2989,2990]) (.leaf [2999,3011,3029,3064,3070,3073,3086,3094,3110,3116,3125,3131])))) (.node 3793 (.node 3494 (.leaf [3133,3320,3325,3326,3358,3359,3365,3374,3434,3445,3464,3491]) (.node 3650 (.leaf [3494,3524,3535,3559,3575,3604,3605,3619,3620,3625,3626,3628]) (.leaf [3650,3673,3686,3695,3701,3725,3731,3734,3760,3769,3784,3785]))) (.node 4070 (.node 3898 (.leaf [3793,3815,3820,3829,3835,3839,3844,3859,3865,3868,3890,3895]) (.leaf [3898,3941,3950,3979,3986,3988,3989,4000,4003,4009,4034,4060])) (.node 4175 (.leaf [4070,4079,4093,4105,4108,4114,4120,4124,4144,4145,4151,4153]) (.leaf [4175,4181,4184,4189,4199,4220,4226,4249,4255,4259,4285,4286]))))) (.node 5474 (.node 4925 (.node 4603 (.leaf [4289,4475,4480,4490,4514,4519,4525,4555,4559,4586,4595,4600]) (.node 4768 (.leaf [4603,4619,4654,4664,4670,4678,4684,4694,4730,4736,4744,4745]) (.leaf [4768,4769,4804,4805,4810,4813,4835,4859,4885,4904,4918,4924]))) (.node 5023 (.leaf [4925,4945,4969,4975,4976,4979,4990,4994,5008,5009,5014,5015]) (.node 5179 (.leaf [5023,5044,5051,5060,5069,5090,5095,5104,5134,5140,5144,5156]) (.leaf [5179,5185,5215,5225,5230,5231,5234,5260,5264,5275,5464,5470])))) (.node 6004 (.node 5651 (.leaf [5474,5518,5519,5540,5564,5569,5578,5590,5606,5608,5629,5638]) (.node 5839 (.leaf [5651,5668,5705,5741,5744,5750,5765,5800,5801,5804,5809,5833]) (.leaf [5839,5869,5870,5885,5900,5929,5930,5938,5969,5981,5998,5999]))) (.node 6259 (.node 6089 (.leaf [6004,6005,6034,6035,6040,6043,6050,6055,6059,6071,6074,6085]) (.leaf [6089,6124,6139,6148,6163,6175,6178,6209,6214,6238,6250,6253])) (.node 6643 (.leaf [6259,6269,6289,6313,6320,6329,6395,6401,6403,6424,6434,6629]) (.leaf [6643,6659,6670,6671,6695,6700,6734,6749,6764,6785,6794,6821])))))) (.node 9259 (.node 7849 (.node 7256 (.node 6980 (.leaf [6860,6883,6884,6889,6911,6914,6925,6929,6964,6965,6970,6974]) (.node 7114 (.leaf [6980,6986,6988,6989,7004,7045,7049,7060,7061,7063,7069,7079]) (.leaf [7114,7120,7123,7130,7138,7154,7159,7165,7166,7213,7214,7255]))) (.node 7616 (.leaf [7256,7280,7288,7289,7300,7316,7319,7330,7334,7379,7408,7409]) (.node 7724 (.leaf [7616,7619,7631,7633,7640,7655,7664,7694,7699,7700,7709,7715]) (.leaf [7724,7735,7739,7751,7754,7774,7783,7790,7805,7811,7819,7820])))) (.node 8320 (.node 8015 (.leaf [7849,7870,7888,7910,7915,7916,7918,7939,7955,7960,7984,7990]) (.node 8234 (.leaf [8015,8045,8051,8053,8065,8128,8144,8149,8156,8159,8180,8230]) (.leaf [8234,8240,8245,8248,8249,8269,8279,8284,8290,8305,8306,8309]))) (.node 8839 (.node 8519 (.leaf [8320,8369,8381,8390,8395,8398,8440,8456,8480,8485,8488,8518]) (.leaf [8519,8531,8533,8534,8548,8563,8564,8579,8770,8773,8801,8803])) (.node 9059 (.leaf [8839,8849,8869,8876,8878,8891,8894,8906,8909,8966,9049,9056]) (.leaf [9059,9065,9074,9116,9125,9131,9176,9194,9199,9209,9220,9221]))))) (.node 10286 (.node 9926 (.node 9463 (.leaf [9259,9296,9304,9310,9334,9355,9356,9385,9400,9403,9404,9461]) (.node 9770 (.leaf [9463,9476,9499,9500,9506,9539,9544,9551,9553,9565,9755,9760]) (.leaf [9770,9784,9791,9799,9800,9829,9836,9844,9881,9890,9896,9920]))) (.node 10091 (.leaf [9926,9956,9958,9970,9994,9995,10001,10018,10033,10034,10046,10063]) (.node 10184 (.leaf [10091,10094,10114,10115,10120,10121,10135,10160,10165,10166,10168,10175]) (.leaf [10184,10189,10196,10204,10211,10214,10219,10225,10228,10250,10256,10264])))) (.node 10720 (.node 10423 (.leaf [10286,10294,10300,10339,10346,10348,10354,10361,10369,10375,10376,10391]) (.node 10549 (.leaf [10423,10435,10444,10460,10466,10468,10495,10499,10528,10534,10540,10541]) (.leaf [10549,10550,10585,10588,10589,10594,10603,10616,10618,10678,10706,10709]))) (.node 11240 (.node 11081 (.leaf [10720,10918,10919,10930,10940,10985,10993,11008,11029,11044,11045,11050]) (.leaf [11081,11084,11096,11114,11129,11149,11165,11194,11203,11204,11209,11218])) (.node 11384 (.leaf [11240,11248,11269,11284,11290,11314,11315,11339,11360,11365,11380,11383]) (.leaf [11384,11404,11411,11413,11414,11420,11426,11443,11455,11489,11495,11503]))))))) (.node 15883 (.node 13826 (.node 12614 (.node 12095 (.node 11689 (.leaf [11530,11533,11540,11546,11569,11584,11608,11644,11651,11666,11668,11684]) (.node 11996 (.leaf [11689,11699,11905,11909,11920,11930,11936,11944,11953,11954,11974,11975]) (.leaf [11996,12005,12011,12019,12025,12029,12043,12065,12070,12074,12086,12088]))) (.node 12269 (.leaf [12095,12104,12116,12119,12164,12179,12191,12205,12239,12244,12250,12259]) (.node 12469 (.leaf [12269,12274,12280,12284,12320,12341,12349,12365,12373,12419,12424,12433]) (.leaf [12469,12485,12493,12499,12520,12523,12538,12539,12583,12605,12610,12613])))) (.node 13229 (.node 12815 (.leaf [12614,12665,12680,12694,12724,12725,12739,12754,12769,12778,12799,12806]) (.node 13099 (.leaf [12815,12821,12824,12829,12838,12844,12853,12869,13060,13063,13075,13085]) (.leaf [13099,13100,13105,13145,13151,13160,13168,13174,13183,13184,13190,13199]))) (.node 13475 (.node 13363 (.leaf [13229,13244,13258,13259,13265,13274,13304,13310,13319,13331,13333,13349]) (.leaf [13363,13364,13385,13390,13391,13394,13421,13424,13435,13438,13439,13466])) (.node 13664 (.leaf [13475,13490,13504,13520,13525,13574,13585,13594,13595,13600,13640,13655]) (.leaf [13664,13675,13693,13714,13715,13720,13724,13744,13745,13754,13768,13805]))))) (.node 14758 (.node 14344 (.node 14090 (.leaf [13826,13844,13849,13850,13859,14054,14066,14075,14081,14083,14084,14089]) (.node 14254 (.leaf [14090,14095,14099,14128,14129,14135,14165,14188,14189,14210,14230,14240]) (.leaf [14254,14255,14260,14263,14264,14284,14294,14309,14315,14329,14338,14339]))) (.node 14510 (.leaf [14344,14380,14383,14390,14410,14413,14428,14459,14471,14480,14500,14504]) (.node 14621 (.leaf [14510,14545,14546,14549,14555,14561,14576,14578,14584,14590,14593,14594]) (.leaf [14621,14630,14638,14665,14669,14683,14704,14711,14713,14728,14741,14749])))) (.node 15254 (.node 14893 (.leaf [14758,14759,14788,14795,14809,14816,14819,14830,14839,14840,14845,14879]) (.node 14990 (.leaf [14893,14900,14905,14909,14920,14921,14923,14954,14960,14968,14969,14981]) (.leaf [14990,14995,15004,15010,15013,15014,15199,15205,15208,15209,15215,15239]))) (.node 15610 (.node 15416 (.leaf [15254,15290,15314,15319,15328,15329,15344,15374,15388,15389,15403,15404]) (.leaf [15416,15419,15446,15470,15479,15493,15494,15509,15536,15551,15565,15569])) (.node 15740 (.leaf [15610,15614,15629,15634,15644,15649,15655,15674,15718,15730,15733,15739]) (.leaf [15740,15769,15778,15785,15791,15800,15814,15859,15868,15869,15880,15881])))))) (.node 18104 (.node 16886 (.node 16400 (.node 15985 (.leaf [15883,15889,15899,15904,15910,15913,15914,15935,15940,15970,15974,15979]) (.node 16286 (.leaf [15985,15994,16004,16199,16204,16205,16228,16235,16244,16264,16265,16270]) (.leaf [16286,16289,16304,16315,16319,16324,16333,16354,16376,16384,16390,16399]))) (.node 16564 (.leaf [16400,16454,16469,16480,16489,16495,16499,16526,16528,16529,16534,16558]) (.node 16720 (.leaf [16564,16570,16574,16594,16609,16619,16633,16645,16654,16655,16705,16715]) (.leaf [16720,16724,16735,16739,16760,16765,16784,16789,16796,16819,16820,16879])))) (.node 17426 (.node 17014 (.leaf [16886,16889,16900,16904,16924,16939,16949,16964,16969,16979,16984,16985]) (.node 17134 (.leaf [17014,17021,17035,17045,17059,17065,17069,17095,17098,17105,17119,17129]) (.leaf [17134,17140,17150,17155,17159,17345,17368,17374,17375,17383,17384,17399]))) (.node 17779 (.node 17624 (.leaf [17426,17455,17456,17458,17489,17510,17519,17554,17591,17600,17606,17609]) (.leaf [17624,17630,17636,17680,17684,17704,17719,17720,17749,17758,17771,17774])) (.node 17924 (.leaf [17779,17794,17804,17809,17819,17839,17845,17854,17869,17870,17875,17915]) (.leaf [17924,17951,17954,17960,17980,18005,18013,18025,18043,18049,18058,18059]))))) (.node 19204 (.node 18748 (.node 18416 (.leaf [18104,18119,18139,18140,18149,18334,18335,18344,18355,18371,18374,18415]) (.node 18580 (.leaf [18416,18454,18460,18469,18475,18478,18479,18499,18500,18505,18520,18524]) (.leaf [18580,18581,18583,18614,18619,18664,18665,18671,18679,18680,18701,18740]))) (.node 18958 (.leaf [18748,18808,18830,18835,18859,18874,18880,18881,18883,18905,18919,18929]) (.node 19075 (.leaf [18958,18970,18974,19009,19010,19016,19024,19025,19031,19034,19048,19049]) (.leaf [19075,19078,19091,19094,19109,19120,19124,19135,19160,19165,19169,19181])))) (.node 21995 (.node 19304 (.leaf [19204,19211,19214,19234,19240,19241,19259,19265,19280,19289,19300,19301]) (.node 21820 (.leaf [19304,21635,21640,21674,21685,21688,21710,21719,21734,21739,21745,21761]) (.leaf [21820,21830,21836,21838,21839,21854,21875,21880,21896,21910,21911,21994]))) (.node 22255 (.node 22138 (.leaf [21995,22003,22004,22009,22015,22055,22064,22078,22084,22100,22106,22108]) (.leaf [22138,22145,22150,22151,22153,22168,22174,22180,22204,22205,22220,22235])) (.node 22399 (.leaf [22255,22264,22294,22300,22304,22309,22310,22324,22325,22331,22333,22385]) (.leaf [22399,22409,22414,22435,22439,22624,22654,22655,22660,22661,22664,22675])))))))) (.node 31534 (.node 26714 (.node 24778 (.node 23594 (.node 23149 (.node 22799 (.leaf [22679,22699,22700,22709,22715,22724,22730,22735,22753,22759,22765,22796]) (.node 22915 (.leaf [22799,22805,22810,22813,22829,22844,22865,22874,22888,22895,22901,22909]) (.leaf [22915,22924,22925,23009,23038,23053,23054,23066,23080,23095,23125,23135]))) (.node 23320 (.leaf [23149,23150,23156,23173,23195,23240,23245,23249,23260,23261,23290,23294]) (.node 23458 (.leaf [23320,23324,23339,23360,23365,23398,23404,23405,23410,23413,23414,23450]) (.leaf [23458,23459,23473,23474,23488,23524,23525,23533,23554,23570,23578,23584])))) (.node 24110 (.node 23869 (.leaf [23594,23780,23785,23801,23809,23816,23818,23819,23825,23833,23854,23855]) (.node 23975 (.leaf [23869,23870,23884,23885,23899,23905,23909,23945,23950,23960,23965,23966]) (.leaf [23975,23984,23990,24025,24026,24035,24040,24050,24059,24070,24073,24074]))) (.node 24374 (.node 24245 (.leaf [24110,24116,24124,24125,24131,24133,24155,24160,24193,24215,24223,24244]) (.leaf [24245,24250,24251,24253,24275,24314,24319,24320,24329,24349,24365,24371])) (.node 24455 (.leaf [24374,24379,24380,24394,24395,24400,24403,24404,24410,24415,24418,24439]) (.leaf [24455,24469,24485,24523,24530,24538,24544,24554,24559,24575,24770,24775]))))) (.node 25625 (.node 25265 (.node 24910 (.leaf [24778,24799,24806,24814,24815,24820,24823,24824,24844,24860,24875,24895]) (.node 25114 (.leaf [24910,24914,24935,24950,24958,24965,25009,25039,25078,25079,25099,25109]) (.leaf [25114,25123,25124,25129,25138,25139,25144,25151,25195,25198,25225,25241]))) (.node 25370 (.leaf [25265,25270,25271,25279,25280,25294,25303,25309,25310,25318,25339,25348]) (.node 25475 (.leaf [25370,25376,25378,25384,25394,25400,25405,25429,25430,25435,25453,25460]) (.leaf [25475,25520,25534,25543,25544,25550,25564,25565,25573,25594,25595,25624])))) (.node 26188 (.node 25925 (.leaf [25625,25630,25639,25640,25646,25648,25649,25675,25678,25729,25730,25739]) (.node 26030 (.leaf [25925,25933,25934,25939,25940,25949,25955,25961,25976,25999,26005,26024]) (.leaf [26030,26038,26053,26054,26059,26069,26099,26114,26125,26140,26144,26180]))) (.node 26440 (.node 26305 (.leaf [26188,26209,26210,26219,26231,26234,26255,26261,26264,26270,26276,26293]) (.leaf [26305,26330,26335,26354,26369,26375,26380,26383,26389,26399,26420,26425])) (.node 26605 (.leaf [26440,26441,26450,26474,26500,26534,26548,26563,26585,26590,26593,26599]) (.leaf [26605,26609,26615,26621,26635,26666,26668,26684,26699,26705,26710,26711])))))) (.node 28691 (.node 27544 (.node 27193 (.node 26998 (.leaf [26714,26720,26725,26924,26929,26930,26935,26939,26944,26954,26969,26995]) (.node 27079 (.leaf [26998,26999,27014,27020,27028,27029,27035,27040,27043,27055,27058,27059]) (.leaf [27079,27085,27100,27101,27103,27104,27116,27118,27125,27134,27164,27176]))) (.node 27319 (.leaf [27193,27205,27209,27220,27253,27265,27266,27269,27275,27283,27284,27289]) (.node 27416 (.leaf [27319,27326,27335,27341,27343,27350,27356,27365,27370,27374,27389,27415]) (.leaf [27416,27424,27434,27439,27449,27463,27464,27484,27509,27515,27524,27535])))) (.node 27881 (.node 27674 (.leaf [27544,27551,27554,27575,27580,27581,27583,27599,27611,27629,27650,27665]) (.node 27779 (.leaf [27674,27679,27680,27686,27709,27715,27740,27748,27749,27755,27764,27778]) (.leaf [27779,27793,27823,27830,27844,27851,27854,27859,27860,27866,27868,27875]))) (.node 28280 (.node 28145 (.leaf [27881,27884,28070,28079,28090,28091,28100,28106,28109,28121,28124,28144]) (.leaf [28145,28153,28175,28189,28196,28204,28211,28214,28235,28249,28259,28274])) (.node 28451 (.leaf [28280,28286,28288,28331,28334,28345,28361,28364,28379,28400,28409,28445]) (.leaf [28451,28495,28496,28505,28514,28526,28541,28544,28565,28601,28610,28639]))))) (.node 30320 (.node 29660 (.node 28858 (.leaf [28691,28694,28730,28739,28760,28769,28781,28784,28805,28820,28829,28856]) (.node 29276 (.leaf [28858,28859,29074,29090,29099,29105,29111,29135,29165,29179,29189,29195]) (.leaf [29276,29278,29299,29329,29339,29345,29354,29420,29441,29606,29629,29639]))) (.node 29920 (.leaf [29660,29684,29695,29696,29759,29771,29810,29816,29818,29863,29864,29885]) (.node 30029 (.leaf [29920,29924,29936,29939,29960,29968,29975,29981,29984,29990,30010,30020]) (.leaf [30029,30215,30224,30236,30251,30253,30254,30259,30265,30266,30295,30305])))) (.node 30731 (.node 30470 (.leaf [30320,30334,30340,30349,30350,30380,30385,30395,30403,30415,30431,30460]) (.node 30559 (.leaf [30470,30478,30479,30484,30485,30499,30509,30515,30523,30524,30545,30554]) (.leaf [30559,30584,30589,30644,30659,30671,30679,30685,30688,30709,30716,30724]))) (.node 30974 (.node 30845 (.leaf [30731,30733,30739,30740,30749,30760,30800,30809,30824,30829,30830,30844]) (.leaf [30845,30850,30853,30874,30883,30884,30889,30895,30899,30926,30929,30955])) (.node 31280 (.leaf [30974,31003,31009,31205,31210,31214,31219,31226,31234,31235,31249,31255]) (.leaf [31280,31301,31304,31315,31325,31378,31384,31393,31445,31454,31474,31484]))))))) (.node 36404 (.node 34138 (.node 32743 (.node 32080 (.node 31751 (.leaf [31534,31540,31541,31556,31585,31640,31649,31660,31669,31670,31699,31709]) (.node 31894 (.leaf [31751,31774,31790,31799,31804,31810,31814,31820,31825,31840,31865,31886]) (.leaf [31894,31901,31909,31918,31919,31946,31999,32000,32008,32036,32053,32059]))) (.node 32455 (.leaf [32080,32083,32084,32114,32141,32143,32144,32156,32171,32174,32399,32435]) (.node 32570 (.leaf [32455,32456,32465,32486,32489,32494,32504,32525,32534,32539,32555,32564]) (.leaf [32570,32579,32609,32615,32630,32635,32651,32654,32689,32699,32729,32741])))) (.node 33380 (.node 32885 (.leaf [32743,32773,32774,32779,32789,32795,32804,32809,32819,32833,32834,32864]) (.node 33034 (.leaf [32885,32900,32905,32909,32930,32939,32960,32975,32995,32998,32999,33020]) (.leaf [33034,33059,33100,33101,33104,33115,33119,33125,33140,33145,33149,33154]))) (.node 33775 (.node 33590 (.leaf [33380,33385,33388,33403,33404,33434,33445,33449,33455,33460,33485,33494]) (.leaf [33590,33605,33614,33619,33620,33634,33640,33643,33644,33656,33703,33724])) (.node 34016 (.leaf [33775,33785,33806,33845,33875,33899,33920,33929,33944,33959,33974,33988]) (.leaf [34016,34019,34031,34049,34054,34060,34063,34094,34099,34109,34114,34115]))))) (.node 35144 (.node 34708 (.node 34270 (.leaf [34138,34139,34145,34154,34180,34181,34184,34195,34219,34220,34249,34259]) (.node 34529 (.leaf [34270,34280,34295,34300,34304,34310,34319,34505,34510,34511,34514,34520]) (.leaf [34529,34544,34549,34550,34555,34556,34580,34594,34618,34634,34678,34706]))) (.node 34856 (.leaf [34708,34709,34745,34753,34754,34760,34769,34796,34799,34835,34843,34850]) (.node 35008 (.leaf [34856,34865,34871,34873,34874,34886,34910,34918,34940,34954,34960,35006]) (.leaf [35008,35044,35075,35081,35089,35095,35119,35120,35128,35129,35134,35141])))) (.node 35824 (.node 35494 (.leaf [35144,35165,35195,35209,35216,35218,35240,35264,35270,35275,35290,35308]) (.node 35635 (.leaf [35494,35509,35533,35534,35539,35546,35549,35578,35585,35606,35629,35630]) (.leaf [35635,35639,35666,35669,35680,35699,35704,35714,35735,35758,35789,35801]))) (.node 36164 (.node 35966 (.leaf [35824,35833,35839,35840,35860,35876,35899,35905,35906,35923,35930,35935]) (.leaf [35966,36013,36019,36028,36100,36104,36118,36119,36133,36154,36160,36161])) (.node 36325 (.leaf [36164,36179,36193,36194,36245,36254,36274,36281,36283,36284,36296,36319]) (.leaf [36325,36326,36329,36349,36350,36355,36359,36365,36373,36394,36400,36401])))))) (.node 38579 (.node 37354 (.node 36985 (.node 36650 (.leaf [36404,36415,36419,36433,36434,36440,36448,36449,36455,36460,36463,36464]) (.node 36761 (.leaf [36650,36659,36670,36674,36685,36703,36724,36725,36731,36740,36754,36760]) (.leaf [36761,36769,36785,36790,36814,36851,36854,36904,36905,36914,36949,36959]))) (.node 37100 (.leaf [36985,36989,36995,37003,37009,37010,37018,37070,37079,37084,37090,37093]) (.node 37240 (.leaf [37100,37109,37123,37124,37150,37153,37168,37181,37220,37225,37229,37235]) (.leaf [37240,37250,37255,37264,37280,37309,37315,37316,37319,37333,37346,37349])))) (.node 37940 (.node 37640 (.leaf [37354,37355,37360,37364,37394,37415,37421,37429,37438,37444,37445,37450]) (.node 37774 (.leaf [37640,37649,37655,37669,37675,37679,37684,37685,37694,37714,37754,37766]) (.leaf [37774,37783,37784,37810,37820,37855,37859,37900,37909,37910,37918,37924]))) (.node 38270 (.node 38081 (.leaf [37940,37949,37970,37978,37991,37994,38008,38015,38050,38054,38060,38066]) (.leaf [38081,38144,38155,38158,38165,38189,38209,38231,38234,38263,38264,38269])) (.node 38441 (.leaf [38270,38299,38315,38336,38338,38354,38374,38384,38390,38398,38404,38429]) (.leaf [38441,38474,38485,38494,38501,38504,38510,38519,38546,38570,38576,38578]))))) (.node 39793 (.node 39148 (.node 38894 (.leaf [38579,38593,38594,38605,38608,38609,38804,38815,38830,38840,38869,38870]) (.node 39043 (.leaf [38894,38899,38915,38920,38930,38936,38939,38959,38983,38998,39014,39034]) (.leaf [39043,39050,39059,39064,39073,39074,39080,39100,39103,39124,39130,39134]))) (.node 39266 (.leaf [39148,39164,39170,39178,39179,39208,39230,39236,39244,39245,39250,39253]) (.node 39505 (.leaf [39266,39269,39314,39329,39334,39335,39364,39365,39379,39385,39389,39403]) (.leaf [39505,39506,39509,39529,39530,39539,39560,39566,39574,39583,39584,39590])))) (.node 40330 (.node 39973 (.leaf [39793,39814,39824,39838,39866,39868,39884,39914,39919,39929,39949,39959]) (.node 40135 (.leaf [39973,39988,39989,39994,40000,40034,40055,40063,40076,40093,40115,40120]) (.leaf [40135,40136,40165,40169,40214,40220,40241,40258,40288,40289,40294,40325]))) (.node 40586 (.node 40519 (.leaf [40330,40331,40363,40390,40393,40394,40408,40414,40444,40459,40466,40475]) (.leaf [40519,40526,40528,40534,40535,40549,40550,40558,40559,40570,40574,40579])) (.node 40729 (.leaf [40586,40610,40618,40619,40640,40649,40661,40664,40684,40690,40700,40709]) (.leaf [40729,40739,40745,40753])))))))))

set_option maxRecDepth 100000 in
private def t6 : Tree :=
  (.node 23129 (.node 11974 (.node 6914 (.node 4265 (.node 3374 (.node 2615 (.leaf [2336,2360,2381,2435,2456,2465,2474,2504,2534,2570,2579,2591]) (.node 2870 (.leaf [2615,2636,2639,2675,2690,2705,2711,2714,2765,2771,2786,2804]) (.leaf [2870,2900,2906,2920,2954,2966,3029,3035,3086,3134,3326,3341]))) (.node 3664 (.leaf [3374,3394,3425,3455,3461,3515,3536,3560,3569,3604,3620,3650]) (.node 4079 (.leaf [3664,3761,3830,3845,3889,3910,3914,3959,4000,4010,4025,4070]) (.leaf [4079,4085,4114,4120,4145,4154,4181,4184,4219,4220,4250,4259])))) (.node 5684 (.node 4604 (.leaf [4265,4274,4496,4511,4514,4529,4550,4555,4559,4565,4580,4585]) (.node 5231 (.leaf [4604,4619,4645,4721,4759,4769,4835,4991,5075,5144,5171,5189]) (.leaf [5231,5240,5246,5249,5471,5495,5519,5540,5564,5594,5639,5669]))) (.node 6131 (.leaf [5684,5705,5720,5764,5834,5920,5923,6044,6059,6070,6074,6101]) (.node 6620 (.leaf [6131,6146,6161,6209,6224,6365,6374,6380,6386,6416,6419,6431]) (.leaf [6620,6641,6656,6659,6695,6719,6725,6761,6815,6820,6875,6905]))))) (.node 9214 (.node 7961 (.node 7319 (.leaf [6914,7030,7039,7091,7094,7136,7160,7190,7225,7280,7289,7304]) (.node 7691 (.leaf [7319,7325,7355,7370,7379,7385,7391,7424,7616,7619,7625,7685]) (.leaf [7691,7700,7715,7736,7739,7754,7781,7790,7829,7871,7910,7919]))) (.node 8390 (.leaf [7961,8054,8120,8156,8159,8186,8195,8201,8240,8279,8285,8369]) (.node 8786 (.leaf [8390,8396,8414,8456,8471,8474,8510,8516,8534,8546,8549,8555]) (.leaf [8786,8861,8930,8945,8954,9005,9040,9041,9050,9095,9110,9131])))) (.node 10985 (.node 10124 (.leaf [9214,9229,9335,9350,9365,9461,9559,9836,10004,10016,10025,10085]) (.node 10361 (.leaf [10124,10159,10160,10165,10181,10196,10228,10265,10274,10280,10295,10346]) (.leaf [10361,10415,10420,10429,10450,10601,10604,10616,10661,10700,10961,10964]))) (.node 11215 (.leaf [10985,11029,11036,11096,11129,11150,11165,11171,11180,11189,11195,11204]) (.node 11426 (.leaf [11215,11240,11314,11315,11321,11330,11335,11339,11354,11369,11380,11384]) (.leaf [11426,11443,11480,11510,11534,11570,11579,11585,11599,11645,11684,11705])))))) (.node 16334 (.node 14210 (.node 13091 (.node 12311 (.leaf [11974,11996,12089,12100,12119,12149,12155,12170,12229,12230,12245,12250]) (.node 12695 (.leaf [12311,12425,12449,12469,12485,12530,12599,12641,12644,12650,12665,12689]) (.leaf [12695,12724,12731,12740,12745,12746,12755,12776,12800,12815,12839,13060]))) (.node 13355 (.leaf [13091,13094,13129,13151,13190,13199,13229,13250,13259,13274,13319,13349]) (.node 13724 (.leaf [13355,13364,13394,13424,13499,13529,13565,13625,13634,13640,13655,13715]) (.leaf [13724,13790,13805,13811,13850,14084,14120,14141,14144,14150,14174,14180])))) (.node 15209 (.node 14651 (.leaf [14210,14246,14330,14425,14426,14486,14549,14555,14576,14579,14585,14591]) (.node 14879 (.leaf [14651,14669,14684,14726,14744,14759,14779,14795,14801,14816,14840,14849]) (.leaf [14879,14906,14909,14945,14954,14966,14969,14975,14984,14990,15013,15206]))) (.node 15509 (.leaf [15209,15215,15236,15239,15245,15251,15290,15344,15386,15404,15440,15479]) (.node 15905 (.leaf [15509,15530,15551,15560,15566,15584,15620,15629,15650,15824,15839,15860]) (.leaf [15905,15911,15935,15955,15956,15965,15971,15974,16199,16205,16213,16295]))))) (.node 18545 (.node 17456 (.node 16775 (.leaf [16334,16400,16406,16429,16475,16484,16490,16646,16720,16724,16730,16739]) (.node 17069 (.leaf [16775,16790,16820,16880,16889,16894,16904,17015,17030,17036,17044,17045]) (.leaf [17069,17105,17114,17120,17359,17360,17366,17384,17390,17435,17441,17450]))) (.node 17750 (.leaf [17456,17464,17519,17525,17549,17585,17605,17606,17654,17675,17684,17714]) (.node 18026 (.leaf [17750,17765,17780,17786,17801,17804,17840,17890,17894,17939,17975,17984]) (.leaf [18026,18035,18059,18134,18356,18389,18416,18454,18470,18476,18530,18539])))) (.node 21899 (.node 18869 (.leaf [18545,18554,18581,18605,18614,18644,18680,18715,18770,18839,18860,18866]) (.node 19214 (.leaf [18869,18905,18929,18950,19010,19031,19049,19100,19106,19124,19160,19199]) (.leaf [19214,19243,19271,19295,21679,21800,21806,21820,21821,21830,21874,21881]))) (.node 22255 (.leaf [21899,21920,21929,21986,22004,22019,22040,22064,22091,22139,22154,22166]) (.node 22649 (.leaf [22255,22295,22301,22310,22331,22334,22339,22370,22391,22409,22430,22631]) (.leaf [22649,22679,22730,22820,22865,22885,22910,22919,22934,23006,23060,23128]))))))) (.node 31745 (.node 27665 (.node 25460 (.node 24085 (.node 23414 (.leaf [23129,23134,23135,23171,23219,23224,23225,23293,23306,23324,23389,23399]) (.node 23564 (.leaf [23414,23420,23426,23480,23486,23495,23504,23525,23540,23545,23549,23561]) (.leaf [23564,23585,23780,23816,23854,23921,23944,23945,23951,23974,24050,24080]))) (.node 24521 (.leaf [24085,24110,24215,24239,24284,24290,24305,24356,24380,24395,24461,24470]) (.node 25100 (.leaf [24521,24551,24559,24800,24806,24824,24854,24875,24890,25031,25055,25060]) (.leaf [25100,25121,25145,25174,25181,25214,25295,25364,25379,25406,25408,25451])))) (.node 26660 (.node 25931 (.leaf [25460,25466,25469,25514,25550,25571,25595,25640,25646,25670,25679,25700]) (.node 26285 (.leaf [25931,25934,26005,26051,26054,26069,26090,26095,26120,26135,26264,26270]) (.leaf [26285,26294,26309,26369,26450,26495,26510,26525,26534,26540,26594,26615]))) (.node 27058 (.leaf [26660,26681,26684,26690,26705,26729,26924,26954,26969,27014,27026,27041]) (.node 27289 (.leaf [27058,27059,27095,27101,27134,27160,27170,27185,27194,27215,27254,27259]) (.leaf [27289,27320,27350,27386,27410,27434,27508,27535,27575,27584,27599,27629]))))) (.node 29695 (.node 28541 (.node 27854 (.leaf [27665,27680,27695,27719,27740,27749,27754,27755,27770,27779,27815,27836]) (.node 28280 (.leaf [27854,27869,28079,28094,28109,28115,28124,28151,28159,28175,28190,28256]) (.leaf [28280,28289,28309,28310,28316,28330,28334,28474,28475,28499,28505,28535]))) (.node 28859 (.leaf [28541,28544,28565,28655,28676,28700,28708,28730,28784,28826,28829,28850]) (.node 29351 (.leaf [28859,28865,29069,29090,29104,29149,29159,29204,29225,29264,29315,29324]) (.leaf [29351,29369,29411,29441,29480,29525,29564,29570,29629,29654,29660,29684])))) (.node 30644 (.node 29939 (.leaf [29695,29699,29719,29720,29729,29741,29759,29771,29810,29894,29906,29924]) (.node 30314 (.leaf [29939,29960,29969,29984,29996,30005,30221,30224,30230,30254,30260,30290]) (.leaf [30314,30380,30389,30395,30410,30431,30506,30509,30596,30599,30620,30629]))) (.node 30950 (.leaf [30644,30710,30716,30746,30755,30785,30800,30884,30896,30899,30929,30949]) (.node 31346 (.leaf [30950,30956,31004,31010,31205,31220,31226,31244,31259,31280,31286,31310]) (.leaf [31346,31370,31385,31409,31414,31454,31460,31475,31631,31646,31649,31730])))))) (.node 36440 (.node 34256 (.node 32816 (.node 32105 (.leaf [31745,31754,31799,31811,31844,31904,31955,31964,32030,32036,32060,32069]) (.node 32504 (.leaf [32105,32111,32129,32135,32141,32150,32159,32369,32381,32459,32489,32501]) (.leaf [32504,32555,32564,32630,32650,32669,32699,32729,32735,32741,32789,32810]))) (.node 33164 (.leaf [32816,32834,32870,32966,32990,33029,33041,33065,33094,33104,33119,33155]) (.node 33941 (.leaf [33164,33401,33404,33446,33461,33515,33590,33596,33610,33644,33784,33920]) (.leaf [33941,33944,33974,33980,34084,34094,34184,34190,34205,34211,34226,34229])))) (.node 35585 (.node 34705 (.leaf [34256,34300,34304,34529,34535,34544,34595,34601,34604,34619,34624,34631]) (.node 34970 (.leaf [34705,34724,34745,34754,34769,34775,34813,34844,34856,34910,34934,34940]) (.leaf [34970,35030,35120,35126,35129,35174,35204,35254,35261,35510,35540,35549]))) (.node 35855 (.leaf [35585,35621,35660,35681,35741,35750,35756,35774,35831,35834,35839,35846]) (.node 36104 (.leaf [35855,35876,35921,35960,35999,36005,36020,36026,36074,36080,36085,36086]) (.leaf [36104,36154,36194,36209,36254,36275,36299,36329,36359,36373,36374,36425]))))) (.node 38474 (.node 37445 (.node 36986 (.leaf [36440,36446,36656,36665,36689,36725,36824,36845,36853,36860,36905,36950]) (.node 37235 (.leaf [36986,37024,37025,37031,37055,37070,37079,37145,37175,37220,37226,37229]) (.leaf [37235,37244,37250,37289,37319,37324,37331,37340,37348,37349,37409,37435]))) (.node 37879 (.leaf [37445,37454,37661,37679,37739,37754,37775,37805,37811,37826,37850,37859]) (.node 38210 (.leaf [37879,37880,37895,37915,37916,38000,38024,38059,38099,38111,38114,38165]) (.leaf [38210,38216,38225,38240,38264,38270,38300,38330,38390,38398,38414,38429])))) (.node 39569 (.node 38849 (.leaf [38474,38501,38510,38518,38539,38555,38564,38585,38594,38606,38819,38834]) (.node 39089 (.leaf [38849,38893,38894,38899,38900,38936,38974,38996,38999,39010,39044,39074]) (.leaf [39089,39179,39224,39254,39320,39374,39380,39400,39455,39461,39539,39554]))) (.node 40139 (.leaf [39569,39785,39791,39794,39839,39859,39899,39914,40024,40064,40070,40121]) (.node 40664 (.leaf [40139,40166,40301,40409,40469,40481,40499,40520,40619,40625,40640,40649]) (.leaf [40664,40684,40685,40709,40739,40745,40751]))))))))

set_option maxRecDepth 100000 in
private def t7 : Tree :=
  (.node 22790 (.node 11540 (.node 5981 (.node 4235 (.node 3431 (.node 2825 (.leaf [2339,2354,2360,2369,2411,2474,2585,2591,2621,2669,2674,2804]) (.leaf [2825,2831,2855,2879,2924,3041,3071,3134,3329,3350,3356,3359])) (.node 3989 (.leaf [3431,3434,3439,3449,3499,3530,3590,3596,3854,3910,3919,3949]) (.leaf [3989,3994,4010,4016,4055,4085,4091,4145,4151,4166,4199,4220]))) (.node 4946 (.node 4595 (.leaf [4235,4244,4271,4274,4286,4289,4481,4496,4520,4565,4580,4589]) (.leaf [4595,4616,4645,4670,4744,4769,4784,4814,4856,4859,4919,4934])) (.node 5276 (.leaf [4946,4985,5006,5051,5081,5105,5111,5156,5234,5246,5249,5264]) (.node 5728 (.leaf [5276,5278,5474,5501,5540,5555,5570,5609,5636,5638,5669,5684]) (.leaf [5728,5750,5759,5773,5839,5891,5900,5906,5920,5930,5960,5969]))))) (.node 7976 (.node 6899 (.node 6296 (.leaf [5981,6005,6014,6041,6089,6104,6164,6206,6215,6239,6266,6269]) (.leaf [6296,6299,6341,6626,6629,6641,6665,6674,6725,6824,6869,6884])) (.node 7331 (.leaf [6899,6920,6950,6989,7049,7094,7123,7213,7235,7241,7289,7310]) (.leaf [7331,7355,7385,7625,7649,7660,7730,7754,7820,7874,7880,7910]))) (.node 10034 (.node 8510 (.leaf [7976,7994,8069,8144,8201,8210,8285,8315,8414,8456,8471,8486]) (.leaf [8510,8525,8549,8564,8570,8579,8855,9134,9269,9290,9449,10010])) (.node 10595 (.leaf [10034,10039,10063,10106,10121,10169,10384,10391,10415,10451,10511,10526]) (.node 11269 (.leaf [10595,10610,10721,11045,11051,11080,11114,11126,11156,11165,11180,11194]) (.leaf [11269,11270,11285,11291,11324,11345,11366,11374,11405,11420,11516,11519])))))) (.node 15965 (.node 13415 (.node 12371 (.node 12088 (.leaf [11540,11660,11675,11689,11714,11915,11984,11990,12014,12029,12064,12070]) (.leaf [12088,12095,12104,12140,12155,12179,12191,12194,12200,12320,12335,12350])) (.node 12860 (.leaf [12371,12394,12395,12425,12446,12479,12485,12494,12539,12575,12614,12830]) (.leaf [12860,13070,13106,13109,13139,13160,13184,13199,13229,13259,13274,13349]))) (.node 14756 (.node 14156 (.leaf [13415,13655,13685,13721,13751,13760,13790,13826,14051,14066,14069,14134]) (.leaf [14156,14185,14315,14351,14414,14471,14540,14561,14579,14636,14666,14714])) (.node 15235 (.leaf [14756,14759,14815,14831,14840,14849,14870,14975,14990,15014,15209,15214]) (.node 15620 (.leaf [15235,15239,15245,15251,15410,15464,15476,15509,15560,15569,15575,15611]) (.leaf [15620,15673,15701,15710,15776,15805,15884,15914,15935,15944,15950,15959]))))) (.node 18508 (.node 16925 (.node 16454 (.leaf [15965,16199,16226,16244,16265,16289,16334,16354,16355,16364,16370,16430]) (.leaf [16454,16474,16475,16489,16535,16610,16631,16775,16820,16871,16880,16889])) (.node 17600 (.leaf [16925,17024,17129,17150,17159,17354,17375,17459,17489,17519,17540,17591]) (.node 17894 (.leaf [17600,17615,17630,17675,17684,17705,17765,17780,17819,17840,17860,17885]) (.leaf [17894,17930,17965,18005,18014,18041,18101,18440,18446,18449,18479,18500])))) (.node 19280 (.node 18911 (.leaf [18508,18530,18539,18545,18599,18614,18644,18686,18695,18740,18770,18830]) (.leaf [18911,18995,19004,19016,19049,19094,19130,19160,19181,19196,19199,19250])) (.node 21854 (.leaf [19280,19301,19304,21640,21689,21725,21734,21746,21764,21770,21830,21839]) (.node 22250 (.leaf [21854,21875,21920,21929,21935,21965,21970,22106,22109,22130,22150,22160]) (.leaf [22250,22265,22304,22400,22424,22430,22439,22639,22679,22721,22729,22769]))))))) (.node 31444 (.node 27350 (.node 24794 (.node 23801 (.node 23324 (.leaf [22790,22871,22895,22910,22925,22964,22970,22991,23068,23129,23174,23219]) (.leaf [23324,23329,23339,23360,23381,23384,23390,23429,23486,23489,23540,23789])) (.node 24275 (.leaf [23801,23810,23819,23945,23951,23969,23996,24029,24050,24059,24139,24200]) (.leaf [24275,24350,24359,24380,24389,24416,24440,24470,24490,24491,24539,24560]))) (.node 25949 (.node 25184 (.leaf [24794,24815,24851,24896,24959,24971,24986,24989,25079,25120,25136,25150]) (.leaf [25184,25241,25394,25436,25511,25565,25574,25594,25604,25730,25736,25945])) (.node 26429 (.leaf [25949,26000,26006,26050,26090,26186,26200,26210,26264,26330,26339,26375]) (.node 26969 (.leaf [26429,26450,26525,26585,26630,26675,26681,26684,26720,26729,26924,26945]) (.leaf [26969,27014,27055,27085,27110,27116,27160,27208,27275,27284,27290,27320]))))) (.node 29495 (.node 28265 (.node 27815 (.leaf [27350,27365,27419,27521,27545,27584,27605,27620,27650,27680,27685,27776]) (.leaf [27815,27839,27851,27860,27884,28070,28105,28106,28124,28175,28214,28235])) (.node 28769 (.leaf [28265,28310,28378,28481,28489,28520,28529,28544,28595,28640,28646,28736]) (.leaf [28769,28805,28829,28859,29090,29156,29165,29261,29275,29323,29324,29471]))) (.node 30251 (.node 29894 (.leaf [29495,29525,29531,29564,29578,29594,29645,29684,29699,29741,29825,29885]) (.leaf [29894,29929,29930,29960,29966,29974,29990,29996,30020,30029,30224,30230])) (.node 30641 (.leaf [30251,30266,30320,30350,30359,30380,30410,30434,30461,30524,30560,30575]) (.node 30884 (.leaf [30641,30644,30650,30679,30686,30689,30710,30740,30785,30800,30821,30881]) (.leaf [30884,30905,30914,30974,31019,31214,31226,31235,31259,31285,31304,31370])))))) (.node 36364 (.node 34061 (.node 32474 (.node 31910 (.leaf [31444,31505,31556,31565,31670,31715,31751,31796,31805,31825,31886,31904]) (.leaf [31910,31955,31964,31976,31991,32030,32039,32051,32075,32081,32126,32399])) (.node 32905 (.leaf [32474,32555,32564,32579,32654,32669,32690,32699,32729,32789,32815,32864]) (.leaf [32905,32909,32966,33380,33449,33553,33566,33643,33656,33845,33944,33949]))) (.node 34934 (.node 34585 (.leaf [34061,34064,34130,34138,34175,34214,34295,34303,34319,34534,34535,34544]) (.leaf [34585,34640,34649,34669,34679,34709,34759,34814,34834,34874,34910,34925])) (.node 35539 (.leaf [34934,34954,35036,35075,35174,35195,35204,35210,35240,35285,35509,35519]) (.node 35879 (.leaf [35539,35594,35600,35639,35660,35711,35750,35774,35780,35788,35801,35849]) (.leaf [35879,35954,35959,35969,36004,36109,36116,36185,36245,36254,36350,36356]))))) (.node 38576 (.node 37349 (.node 37019 (.leaf [36364,36395,36410,36656,36659,36671,36680,36689,36695,36824,36895,36899]) (.leaf [37019,37064,37076,37124,37181,37199,37229,37235,37244,37271,37289,37340])) (.node 37895 (.leaf [37349,37361,37391,37421,37649,37675,37736,37784,37805,37814,37849,37880]) (.node 38264 (.leaf [37895,37984,38000,38015,38021,38083,38096,38099,38171,38185,38189,38225]) (.leaf [38264,38270,38276,38336,38345,38398,38464,38465,38471,38494,38554,38564])))) (.node 39911 (.node 39341 (.leaf [38576,38819,38831,38839,38878,38894,38924,39074,39170,39179,39250,39260]) (.leaf [39341,39344,39365,39431,39485,39530,39539,39545,39550,39560,39874,39889])) (.node 40240 (.leaf [39911,39914,39926,39979,39989,40003,40040,40049,40085,40121,40136,40210]) (.node 40541 (.leaf [40240,40289,40301,40319,40324,40330,40415,40454,40466,40469,40496,40520]) (.leaf [40541,40570,40624,40691,40715]))))))))

set_option maxRecDepth 100000 in
private def t8 : Tree :=
  (.node 25210 (.node 11533 (.node 5878 (.node 4009 (.leaf [2383,2638,2953,3115,3439,3460,3619,3793,3850,3913,3925,3994]) (.leaf [4009,4063,4105,4150,4180,4603,4855,4909,5104,5263,5653,5743])) (.node 7414 (.leaf [5878,5998,6154,6313,6325,6874,6913,7159,7195,7198,7315,7408]) (.node 9943 (.leaf [7414,8113,8278,8353,8788,9043,9124,9214,9223,9259,9433,9868]) (.leaf [9943,10258,10438,10453,10498,10528,10603,10933,10939,11209,11323,11515])))) (.node 17149 (.node 13198 (.leaf [11533,11935,11995,12013,12349,12403,12538,12640,12748,12865,13060,13078]) (.node 15199 (.leaf [13198,13309,13318,13624,13723,13855,14308,14350,14488,14575,14833,14890]) (.leaf [15199,15304,15364,15793,15814,16228,16483,16543,16555,16708,17125,17134]))) (.node 19294 (.leaf [17149,17353,17779,18013,18409,18520,18640,18688,18919,18973,19195,19270]) (.node 23815 (.leaf [19294,21649,21655,21673,22303,22633,22903,23149,23173,23299,23374,23428]) (.leaf [23815,23818,23860,23899,24163,24319,24358,24484,24490,24793,24988,25105]))))) (.node 32743 (.node 27439 (.node 26029 (.leaf [25210,25228,25264,25363,25399,25450,25453,25543,25618,25678,25690,26014]) (.leaf [26029,26260,26374,26443,26533,26608,26620,26674,26944,27043,27214,27253])) (.node 29434 (.leaf [27439,27490,27583,27814,27844,28210,28273,28684,28744,28750,29110,29158]) (.node 30985 (.leaf [29434,29530,29725,29728,29758,29770,29980,30013,30478,30544,30553,30814]) (.leaf [30985,31204,31498,31558,31645,31738,31834,31993,32050,32065,32383,32458])))) (.node 38080 (.node 35098 (.leaf [32743,32803,33130,33139,33784,33895,33964,34015,34018,34210,34258,34600]) (.node 36724 (.leaf [35098,35245,35263,35278,35494,35953,35995,36118,36175,36178,36298,36358]) (.leaf [36724,36820,37003,37015,37183,37189,37765,37828,37834,37915,38053,38068]))) (.node 38428 (.leaf [38080,38095,38104,38113,38158,38170,38179,38233,38239,38254,38278,38353]) (.node 40408 (.leaf [38428,39319,39460,39478,39580,39598,39799,39808,39985,40045,40168,40333]) (.leaf [40408,40453,40615,40645]))))))

set_option maxRecDepth 100000 in
private def t9 : Tree :=
  (.node 22438 (.node 11263 (.node 6733 (.node 4144 (.leaf [2509,2743,2803,2863,2878,2914,2920,3328,3439,3895,3949,4018]) (.leaf [4144,4240,4258,4609,5005,5188,5629,5719,5758,6148,6250,6433])) (.node 8539 (.leaf [6733,7075,7123,7153,7198,7234,7423,7708,7990,8218,8293,8398]) (.node 9859 (.leaf [8539,8848,9040,9223,9259,9304,9349,9394,9424,9445,9559,9844]) (.leaf [9859,9874,9889,9958,10033,10045,10063,10189,10258,10369,10423,10918])))) (.node 14710 (.node 13318 (.leaf [11263,11290,11293,11419,11698,11920,11953,12139,12583,12589,12808,12838]) (.leaf [13318,13663,13750,13753,13828,14098,14218,14380,14395,14515,14545,14668])) (.node 16555 (.leaf [14710,14719,14788,14830,14878,15298,15529,15634,15670,15904,16378,16528]) (.node 18550 (.leaf [16555,16570,16804,16858,16963,17368,17698,17914,18079,18415,18505,18514]) (.leaf [18550,18625,18883,21649,21763,21853,21973,22063,22093,22159,22174,22423]))))) (.node 33028 (.node 26143 (.node 24274 (.leaf [22438,22723,22834,23083,23359,23404,23503,23530,23593,23785,23905,23980]) (.leaf [24274,24574,24769,24910,24958,25063,25099,25105,25348,25735,26014,26134])) (.node 29338 (.leaf [26143,26335,26359,26623,26965,26968,27118,27208,27220,27484,27493,28768]) (.node 30925 (.leaf [29338,29524,29644,29725,29758,29968,29974,29980,30295,30664,30814,30829]) (.leaf [30925,31255,31585,31645,31948,32050,32140,32413,32473,32488,32719,32875])))) (.node 36463 (.node 35143 (.leaf [33028,33034,33130,33163,34030,34084,34309,34624,34705,34840,35029,35119]) (.leaf [35143,35575,35635,35680,35704,35713,35773,35824,35935,35953,36034,36373])) (.node 38170 (.leaf [36463,36655,37153,37159,37273,37360,37810,38023,38065,38080,38098,38143]) (.node 39793 (.leaf [38170,38188,38218,38908,38923,39058,39088,39160,39250,39400,39538,39790]) (.leaf [39793,40225,40285,40444,40498,40663]))))))

set_option maxRecDepth 100000 in
private def t10 : Tree :=
  (.node 21850 (.node 10588 (.node 4984 (.leaf [2365,2590,2800,2833,3124,3724,4219,4264,4489,4645,4849,4930]) (.node 7240 (.leaf [4984,5578,5713,5755,5845,5875,6049,6259,6295,6745,6949,7000]) (.leaf [7240,7780,8230,8344,8515,8890,8944,9370,9793,9943,10054,10189]))) (.node 14080 (.leaf [10588,10924,11200,11374,11539,11650,12778,13255,13459,13633,13834,13840]) (.node 17485 (.leaf [14080,14185,14335,14353,14623,15319,15328,15745,15865,15910,16654,17134]) (.leaf [17485,17965,18055,18553,18640,18679,18790,18955,19009,19033,21709,21760])))) (.node 36130 (.node 27085 (.leaf [21850,21934,22255,22315,22630,24439,24955,25048,25720,25930,26215,26503]) (.node 31000 (.leaf [27085,28504,29080,29179,29338,29794,30298,30349,30403,30520,30574,30655]) (.leaf [31000,31408,32155,32158,32719,33598,34063,34849,35128,35164,35683,35704]))) (.node 38899 (.leaf [36130,36154,36370,36460,36835,37084,37360,37723,37810,37903,37984,38605]) (.node 40528 (.leaf [38899,39070,39103,39154,39334,39499,39799,39814,39868,39910,40240,40405]) (.leaf [40528,40750])))))

set_option maxRecDepth 100000 in
private def t11 : Tree :=
  (.node 22240 (.node 8800 (.node 7294 (.leaf [2740,2995,3124,3733,4075,5173,6010,6040,6169,6730,6799,7165]) (.leaf [7294,7414,7744,7774,7903,7939,7945,8038,8125,8185,8200,8440])) (.node 12310 (.leaf [8800,8905,9349,9925,9943,10039,10489,10630,10684,11113,12034,12094]) (.node 17149 (.leaf [12310,12343,12559,13195,13408,13723,14410,14848,15319,15604,16714,17059]) (.leaf [17149,17395,17935,18385,18388,18679,18700,18745,18970,21640,22084,22150])))) (.node 33064 (.node 26698 (.leaf [22240,22345,22423,22954,23224,23323,23833,24205,25285,25294,25648,26050]) (.leaf [26698,26950,27379,27529,28183,29554,30028,30379,30874,30919,31315,31624])) (.node 37345 (.leaf [33064,34153,34708,35023,35128,35698,35938,36199,36289,36823,37000,37150]) (.node 39820 (.leaf [37345,37780,37825,37885,38020,38110,38140,38185,38575,38584,39100,39265]) (.leaf [39820,39868,39895,40288])))))

set_option maxRecDepth 100000 in
private def t12 : Tree :=
  (.node 24374 (.node 11540 (.node 7166 (.leaf [2414,2600,2666,2930,3575,4025,4079,4484,4916,5516,5969,6764]) (.leaf [7166,7361,7949,8021,8159,8195,8984,10490,11045,11051,11165,11279])) (.node 14240 (.leaf [11540,12074,12104,12605,13364,13415,13439,13649,13790,13835,13859,14189]) (.node 17795 (.leaf [14240,14264,14780,14981,15344,15674,15869,16406,16484,17465,17549,17624]) (.leaf [17795,17849,18779,18941,18974,19025,19139,19250,21755,22055,23099,23375])))) (.node 32969 (.node 27119 (.leaf [24374,24491,24869,25241,25391,25550,25595,26024,26210,26234,26399,27059]) (.node 29189 (.leaf [27119,27275,27329,27509,27821,27860,28310,28661,28694,28874,29069,29156]) (.leaf [29189,29741,29831,29840,29864,30755,30854,31370,31679,31829,32504,32834]))) (.node 37394 (.leaf [32969,33494,33854,34010,34049,34280,34595,34616,35144,35804,36209,36230]) (.node 39989 (.leaf [37394,37409,37751,37940,37949,38009,38015,38279,38405,39080,39389,39566]) (.leaf [39989,40169,40289,40460])))))

set_option maxRecDepth 100000 in
private def t13 : Tree :=
  (.node 26624 (.node 13826 (.node 9950 (.leaf [2606,3494,3575,4025,6674,6704,6719,7166,8114,8231,8240,8540]) (.leaf [9950,10631,10676,10955,11045,11435,11495,11975,12335,12665,13109,13274])) (.node 18449 (.leaf [13826,14051,14750,15209,15554,15584,15659,16205,16496,16985,17885,18050]) (.leaf [18449,19190,21914,22385,23195,23966,24251,25625,25685,26174,26204,26210]))) (.node 36749 (.node 32384 (.leaf [26624,27014,27284,28409,28529,29660,29681,30251,30746,31280,31334,31640]) (.leaf [32384,32525,32534,32729,32864,33110,33464,33479,33605,34889,35189,35660])) (.node 40499 (.leaf [36749,36899,38999,39059,39134,39425,39509,39554,39794,39824,40034,40394]) (.leaf [40499,40574]))))

set_option maxRecDepth 100000 in
private def t14 : Tree :=
  (.node 23914 (.node 12344 (.node 6343 (.node 3464 (.leaf [2414,2689,2740,2741,2795,2830,2840,2854,2915,3079,3080,3419]) (.node 5099 (.leaf [3464,3596,3610,3845,3889,3989,4145,4165,4184,4589,4985,5095]) (.leaf [5099,5155,5170,5264,5474,5554,5756,5845,5969,6010,6056,6310]))) (.node 8908 (.node 7895 (.leaf [6343,6724,6733,6794,6839,6929,6974,7084,7414,7615,7654,7751]) (.leaf [7895,7945,8080,8144,8284,8321,8440,8471,8479,8524,8534,8801])) (.node 10624 (.leaf [8908,8981,9265,9929,9944,10033,10123,10189,10190,10196,10300,10550]) (.leaf [10624,10684,10918,11114,11324,11410,11495,11548,12064,12095,12104,12310])))) (.node 17345 (.node 14354 (.leaf [12344,12523,12566,12674,12688,12868,13195,14051,14060,14185,14330,14339]) (.node 15899 (.leaf [14354,14479,14665,14725,14890,14900,14906,14950,14980,15319,15604,15806]) (.leaf [15899,15989,16004,16240,16303,16454,16549,16654,16789,17050,17069,17105]))) (.node 18905 (.node 18035 (.leaf [17345,17420,17510,17585,17695,17725,17750,17818,17819,17869,17870,17915]) (.leaf [18035,18080,18340,18344,18385,18386,18410,18439,18539,18575,18665,18746])) (.node 22844 (.leaf [18905,19000,19046,19070,19160,19174,19190,19235,21854,21965,22304,22805]) (.leaf [22844,23054,23095,23165,23170,23315,23381,23429,23486,23824,23885,23909]))))) (.node 34535 (.node 28214 (.node 25549 (.leaf [23914,24055,24274,24305,24374,24394,24395,24793,24860,25069,25285,25349]) (.node 26950 (.leaf [25549,25573,25648,26021,26038,26120,26126,26339,26383,26510,26525,26546]) (.leaf [26950,27026,27089,27250,27274,27460,27464,27529,27554,27740,27776,27791]))) (.node 31919 (.node 30415 (.leaf [28214,28430,28490,28505,28670,28676,28709,28739,28820,29564,29974,30349]) (.leaf [30415,30493,30749,30874,30905,31019,31303,31304,31504,31624,31799,31909])) (.node 33560 (.leaf [31919,32030,32060,32156,32474,32600,32810,32909,32983,33095,33154,33350]) (.leaf [33560,33710,33730,33770,34090,34109,34124,34153,34154,34175,34265,34304])))) (.node 37258 (.node 35669 (.leaf [34535,34558,34624,34648,34814,34874,34975,35036,35083,35128,35264,35608]) (.node 36679 (.leaf [35669,35698,35788,35869,35995,36164,36175,36194,36199,36365,36659,36671]) (.leaf [36679,36688,36823,36836,36854,36979,37000,37001,37016,37150,37166,37183]))) (.node 38800 (.node 37991 (.leaf [37258,37319,37331,37345,37661,37670,37784,37805,37826,37858,37885,37976]) (.leaf [37991,38110,38156,38185,38239,38321,38329,38413,38486,38501,38561,38575])) (.node 40085 (.leaf [38800,38815,39079,39095,39100,39145,39175,39265,39395,39596,39979,40030]) (.leaf [40085,40090,40196,40288,40393,40495,40639]))))))

set_option maxRecDepth 100000 in
private def t15 : Tree :=
  (.node 26624 (.node 14639 (.node 10010 (.leaf [2669,3425,4054,4496,4649,4714,6265,6716,6959,7145,7649,9236]) (.leaf [10010,10676,11045,11150,11165,11609,12665,13625,14051,14066,14384,14615])) (.node 17969 (.leaf [14639,14654,14744,14804,14834,14909,15464,16229,17549,17819,17875,17885]) (.node 23915 (.leaf [17969,18554,18584,18629,19214,21640,21914,21974,22016,22061,22225,22766]) (.leaf [23915,24220,24251,24461,24491,24779,25405,25529,25625,25723,26330,26594])))) (.node 32126 (.node 29609 (.leaf [26624,26639,27284,27614,27704,27749,28214,28409,29069,29246,29279,29411]) (.leaf [29609,29654,29669,29984,30245,30305,30680,30746,31001,31334,31421,31790])) (.node 35909 (.leaf [32126,32165,32534,32624,32864,33029,33050,33074,33605,34715,34889,35660]) (.node 39509 (.leaf [35909,36080,36350,36749,36830,37169,37259,38044,38084,38869,39059,39134]) (.leaf [39509,39824,40034,40394,40445,40574,40685])))))

set_option maxRecDepth 100000 in
private def t16 : Tree :=
  (.node 22349 (.node 11615 (.node 6665 (.node 4481 (.node 3505 (.node 2774 (.node 2440 (.leaf [2335,2339,2345,2365,2369,2374,2375,2405,2410,2411,2429,2435]) (.node 2639 (.leaf [2440,2459,2465,2471,2474,2504,2525,2533,2579,2591,2600,2624]) (.leaf [2639,2659,2665,2674,2689,2695,2696,2698,2705,2710,2714,2765]))) (.node 3041 (.node 2909 (.leaf [2774,2788,2789,2794,2795,2800,2825,2845,2869,2899,2900,2905]) (.leaf [2909,2914,2921,2924,2936,2945,2965,2990,3013,3020,3025,3035])) (.node 3329 (.leaf [3041,3044,3064,3070,3080,3086,3089,3100,3119,3125,3134,3325]) (.leaf [3329,3334,3335,3359,3370,3403,3419,3425,3440,3449,3460,3464])))) (.node 3889 (.node 3619 (.leaf [3505,3506,3524,3530,3535,3536,3559,3560,3569,3590,3598,3604]) (.node 3763 (.leaf [3619,3629,3671,3674,3679,3686,3694,3700,3733,3755,3760,3761]) (.leaf [3763,3769,3775,3814,3815,3823,3824,3829,3830,3845,3851,3865]))) (.node 4105 (.node 4001 (.leaf [3889,3896,3905,3910,3914,3934,3940,3955,3959,3985,3994,4000]) (.leaf [4001,4009,4010,4016,4019,4030,4031,4054,4055,4063,4079,4094])) (.node 4226 (.leaf [4105,4114,4115,4121,4124,4159,4160,4180,4181,4196,4198,4199]) (.leaf [4226,4228,4229,4235,4244,4250,4264,4265,4273,4279,4280,4289]))))) (.node 5579 (.node 4880 (.node 4565 (.leaf [4481,4496,4498,4499,4505,4510,4514,4520,4529,4555,4556,4558]) (.node 4714 (.leaf [4565,4573,4574,4604,4609,4615,4616,4640,4646,4649,4664,4694]) (.leaf [4714,4735,4745,4760,4784,4835,4841,4843,4850,4856,4858,4859]))) (.node 5113 (.node 4984 (.leaf [4880,4894,4909,4910,4916,4918,4919,4924,4940,4945,4970,4975]) (.leaf [4984,4991,4993,5005,5009,5014,5045,5050,5075,5081,5095,5110])) (.node 5261 (.leaf [5113,5140,5144,5164,5170,5174,5240,5245,5246,5249,5254,5255]) (.leaf [5261,5465,5470,5479,5488,5501,5504,5516,5539,5548,5561,5564])))) (.node 6055 (.node 5705 (.leaf [5579,5584,5594,5600,5605,5608,5609,5635,5638,5651,5669,5675]) (.node 5906 (.leaf [5705,5719,5755,5770,5774,5816,5819,5845,5848,5869,5878,5879]) (.leaf [5906,5908,5920,5923,5929,5935,5965,5975,5980,6005,6011,6040]))) (.node 6299 (.node 6160 (.leaf [6055,6058,6059,6074,6085,6095,6100,6104,6130,6131,6133,6155]) (.leaf [6160,6163,6199,6200,6208,6230,6236,6238,6250,6254,6260,6269])) (.node 6373 (.leaf [6299,6310,6314,6320,6325,6329,6334,6335,6343,6344,6364,6371]) (.leaf [6373,6374,6389,6401,6404,6410,6419,6425,6629,6640,6644,6655])))))) (.node 8875 (.node 7739 (.node 7049 (.node 6823 (.leaf [6665,6674,6716,6724,6725,6734,6740,6749,6754,6764,6794,6815]) (.node 6929 (.leaf [6823,6824,6829,6838,6839,6866,6875,6884,6890,6896,6899,6928]) (.leaf [6929,6950,6955,6959,6964,6970,6971,6979,6988,6989,7000,7004]))) (.node 7289 (.node 7189 (.leaf [7049,7064,7070,7075,7076,7090,7091,7093,7094,7114,7124,7136]) (.leaf [7189,7196,7198,7205,7214,7220,7241,7243,7250,7259,7285,7286])) (.node 7615 (.leaf [7289,7319,7324,7333,7354,7361,7376,7384,7393,7394,7424,7610]) (.leaf [7615,7616,7633,7655,7660,7685,7691,7693,7694,7715,7724,7729])))) (.node 8204 (.node 7858 (.leaf [7739,7744,7750,7751,7784,7790,7795,7810,7811,7814,7819,7826]) (.node 8051 (.leaf [7858,7864,7871,7919,7939,7961,7963,7964,7970,7976,7984,8045]) (.leaf [8051,8053,8080,8083,8104,8111,8126,8134,8143,8155,8159,8188]))) (.node 8459 (.node 8384 (.leaf [8204,8230,8240,8246,8249,8279,8300,8306,8321,8324,8353,8380]) (.leaf [8384,8390,8395,8396,8399,8404,8410,8414,8434,8435,8444,8458])) (.node 8576 (.leaf [8459,8464,8473,8489,8510,8515,8525,8546,8554,8560,8564,8569]) (.leaf [8576,8578,8579,8765,8774,8779,8789,8803,8810,8815,8816,8864]))))) (.node 10339 (.node 9769 (.node 9104 (.leaf [8875,8890,8939,8945,8954,8966,8975,9014,9019,9026,9035,9044]) (.node 9370 (.leaf [9104,9109,9115,9124,9131,9178,9265,9269,9296,9310,9341,9364]) (.leaf [9370,9403,9424,9425,9455,9461,9463,9476,9521,9545,9760,9764]))) (.node 10106 (.node 9898 (.leaf [9769,9775,9778,9799,9839,9850,9868,9869,9880,9883,9889,9895]) (.leaf [9898,9929,9956,9964,9970,9973,10025,10030,10060,10090,10094,10099])) (.node 10250 (.leaf [10106,10114,10123,10136,10138,10166,10168,10181,10210,10213,10225,10226]) (.leaf [10250,10255,10256,10259,10280,10286,10288,10295,10304,10324,10330,10331])))) (.node 10984 (.node 10528 (.leaf [10339,10384,10393,10394,10414,10420,10424,10453,10465,10495,10496,10498]) (.node 10661 (.leaf [10528,10540,10555,10556,10580,10585,10589,10594,10601,10610,10618,10654]) (.leaf [10661,10669,10685,10691,10706,10909,10916,10919,10933,10954,10961,10964]))) (.node 11269 (.node 11129 (.leaf [10984,11009,11036,11038,11039,11050,11051,11053,11054,11105,11111,11125]) (.leaf [11129,11150,11155,11159,11165,11174,11180,11189,11216,11219,11240,11245])) (.node 11419 (.leaf [11269,11291,11294,11330,11339,11354,11365,11366,11369,11375,11410,11414]) (.leaf [11419,11425,11434,11480,11504,11531,11549,11570,11605,11606,11609,11614]))))))) (.node 15959 (.node 14065 (.node 12853 (.node 12239 (.node 11906 (.leaf [11615,11620,11645,11650,11660,11680,11689,11695,11710,11714,11900,11905]) (.node 12110 (.leaf [11906,11950,11983,11984,11990,11998,12005,12041,12070,12074,12085,12095]) (.leaf [12110,12115,12119,12139,12140,12178,12185,12190,12199,12206,12209,12238]))) (.node 12583 (.node 12424 (.leaf [12239,12244,12259,12274,12280,12283,12311,12320,12329,12358,12364,12394]) (.leaf [12424,12433,12440,12445,12491,12509,12520,12530,12536,12539,12574,12580])) (.node 12763 (.leaf [12583,12599,12604,12641,12643,12665,12671,12685,12700,12725,12730,12745]) (.leaf [12763,12764,12769,12775,12778,12779,12808,12809,12815,12821,12836,12839])))) (.node 13394 (.node 13109 (.leaf [12853,12854,12859,12866,13055,13060,13061,13064,13076,13084,13085,13106]) (.node 13241 (.leaf [13109,13130,13135,13136,13150,13154,13165,13166,13174,13189,13199,13229]) (.leaf [13241,13250,13255,13259,13265,13310,13316,13319,13330,13333,13361,13390]))) (.node 13715 (.node 13625 (.leaf [13394,13414,13435,13439,13484,13511,13513,13514,13549,13555,13580,13595]) (.leaf [13625,13646,13655,13660,13661,13664,13679,13684,13685,13691,13693,13694])) (.node 13789 (.leaf [13715,13723,13724,13729,13736,13738,13751,13754,13760,13765,13766,13769]) (.leaf [13789,13820,13826,13834,13840,13841,13844,13850,14045,14053,14054,14060]))))) (.node 14884 (.node 14425 (.node 14186 (.leaf [14065,14090,14096,14129,14134,14144,14165,14170,14174,14179,14180,14185]) (.node 14315 (.leaf [14186,14215,14219,14231,14246,14248,14249,14254,14255,14261,14285,14294]) (.leaf [14315,14324,14329,14338,14339,14354,14374,14375,14390,14399,14411,14419]))) (.node 14683 (.node 14545 (.leaf [14425,14428,14449,14455,14456,14474,14479,14480,14500,14504,14519,14539]) (.leaf [14545,14554,14561,14570,14575,14576,14615,14623,14639,14645,14650,14665])) (.node 14794 (.leaf [14683,14705,14710,14711,14713,14714,14734,14741,14743,14744,14755,14785]) (.leaf [14794,14804,14809,14815,14824,14830,14846,14849,14869,14870,14875,14879])))) (.node 15445 (.node 14998 (.leaf [14884,14891,14909,14915,14920,14921,14924,14944,14945,14969,14980,14983]) (.node 15283 (.leaf [14998,14999,15004,15199,15209,15214,15220,15224,15229,15239,15245,15274]) (.leaf [15283,15290,15304,15326,15334,15335,15344,15365,15371,15386,15400,15440]))) (.node 15674 (.node 15539 (.leaf [15445,15446,15449,15454,15469,15470,15479,15485,15491,15500,15530,15538]) (.leaf [15539,15560,15569,15604,15635,15641,15643,15644,15656,15659,15664,15665])) (.node 15860 (.leaf [15674,15694,15748,15775,15784,15785,15790,15794,15799,15815,15830,15839]) (.leaf [15860,15866,15889,15890,15899,15904,15905,15914,15934,15941,15944,15956])))))) (.node 18019 (.node 16955 (.node 16475 (.node 16243 (.leaf [15959,15964,15979,15985,15988,15989,15995,16000,16004,16189,16226,16234]) (.node 16334 (.leaf [16243,16244,16265,16270,16279,16280,16289,16295,16303,16315,16325,16330]) (.leaf [16334,16354,16355,16361,16363,16364,16378,16384,16385,16409,16435,16460]))) (.node 16769 (.node 16654 (.leaf [16475,16484,16490,16499,16526,16555,16559,16571,16574,16615,16639,16640]) (.leaf [16654,16655,16661,16664,16684,16699,16705,16724,16730,16738,16759,16765])) (.node 16864 (.leaf [16769,16781,16790,16796,16799,16814,16819,16820,16829,16849,16858,16859]) (.leaf [16864,16870,16879,16885,16889,16894,16895,16900,16925,16930,16934,16949])))) (.node 17465 (.node 17105 (.leaf [16955,16975,16985,16994,17014,17024,17029,17053,17054,17059,17066,17089]) (.node 17366 (.leaf [17105,17113,17135,17140,17144,17149,17150,17155,17159,17350,17354,17360]) (.leaf [17366,17375,17380,17390,17399,17425,17428,17429,17435,17441,17444,17450]))) (.node 17729 (.node 17609 (.leaf [17465,17470,17473,17474,17486,17488,17489,17510,17540,17593,17605,17606]) (.leaf [17609,17615,17624,17630,17639,17644,17650,17684,17698,17704,17725,17726])) (.node 17870 (.leaf [17729,17774,17794,17795,17801,17803,17809,17816,17819,17849,17860,17863]) (.leaf [17870,17876,17884,17885,17890,17891,17915,17921,17930,17950,18005,18014]))))) (.node 19120 (.node 18550 (.node 18131 (.leaf [18019,18026,18041,18044,18050,18079,18080,18085,18089,18104,18110,18115]) (.node 18410 (.leaf [18131,18134,18140,18148,18334,18350,18355,18356,18365,18371,18388,18409]) (.leaf [18410,18431,18434,18464,18478,18479,18500,18505,18509,18514,18530,18544]))) (.node 18791 (.node 18640 (.leaf [18550,18551,18554,18574,18575,18583,18604,18605,18613,18625,18629,18634]) (.leaf [18640,18644,18664,18665,18688,18689,18695,18716,18718,18719,18746,18790])) (.node 18935 (.leaf [18791,18805,18829,18830,18853,18881,18884,18904,18911,18913,18914,18929]) (.leaf [18935,18964,19000,19003,19049,19069,19070,19090,19091,19094,19099,19106])))) (.node 21763 (.node 19199 (.leaf [19120,19124,19129,19130,19159,19160,19165,19166,19169,19174,19183,19189]) (.node 19303 (.leaf [19199,19204,19205,19234,19244,19258,19259,19265,19274,19279,19280,19286]) (.leaf [19303,21634,21635,21643,21649,21673,21680,21725,21733,21734,21749,21755]))) (.node 22079 (.node 21965 (.leaf [21763,21764,21809,21821,21845,21854,21881,21890,21896,21920,21928,21929]) (.leaf [21965,21974,21979,21995,22004,22009,22016,22019,22040,22045,22048,22055])) (.node 22214 (.leaf [22079,22090,22094,22108,22109,22135,22136,22144,22151,22169,22204,22205]) (.leaf [22214,22234,22241,22244,22250,22255,22270,22301,22315,22316,22339,22340])))))))) (.node 31915 (.node 26996 (.node 24884 (.node 23561 (.node 22925 (.node 22699 (.leaf [22349,22369,22370,22376,22390,22391,22415,22435,22439,22630,22669,22675]) (.node 22813 (.leaf [22699,22708,22709,22724,22729,22738,22750,22766,22769,22789,22799,22810]) (.leaf [22813,22819,22820,22844,22865,22870,22873,22894,22895,22903,22910,22924]))) (.node 23320 (.node 23149 (.leaf [22925,22955,22960,22969,22990,23000,23005,23051,23089,23096,23129,23143]) (.leaf [23149,23164,23165,23170,23171,23195,23201,23254,23260,23264,23299,23306])) (.node 23456 (.leaf [23320,23324,23335,23338,23360,23369,23375,23410,23414,23425,23429,23455]) (.leaf [23456,23459,23473,23486,23489,23495,23503,23504,23534,23549,23554,23555])))) (.node 24235 (.node 23909 (.leaf [23561,23564,23570,23579,23584,23780,23795,23803,23810,23861,23890,23908]) (.node 24079 (.leaf [23909,23915,23945,23969,23975,23981,23983,23996,24026,24034,24035,24050]) (.leaf [24079,24085,24088,24115,24139,24140,24148,24164,24214,24224,24229,24230]))) (.node 24454 (.node 24371 (.leaf [24235,24238,24239,24254,24280,24284,24296,24305,24328,24349,24350,24365]) (.leaf [24371,24380,24386,24394,24400,24401,24409,24410,24415,24419,24439,24445])) (.node 24575 (.leaf [24454,24461,24464,24478,24494,24514,24521,24524,24530,24538,24545,24559]) (.leaf [24575,24580,24770,24800,24806,24821,24824,24844,24854,24860,24874,24883]))))) (.node 25964 (.node 25264 (.node 24985 (.leaf [24884,24895,24898,24899,24910,24913,24935,24940,24941,24955,24970,24980]) (.node 25138 (.leaf [24985,25015,25019,25024,25040,25055,25060,25063,25079,25100,25105,25114]) (.leaf [25138,25139,25154,25174,25180,25204,25205,25219,25235,25240,25243,25244]))) (.node 25570 (.node 25444 (.leaf [25264,25265,25270,25310,25346,25378,25393,25400,25405,25429,25430,25439]) (.leaf [25444,25451,25460,25474,25480,25481,25513,25529,25535,25543,25555,25558])) (.node 25694 (.leaf [25570,25573,25574,25594,25603,25609,25631,25640,25646,25670,25675,25679]) (.leaf [25694,25700,25714,25715,25724,25729,25735,25924,25930,25945,25946,25949])))) (.node 26369 (.node 26059 (.leaf [25964,25970,25975,25978,25979,26005,26008,26015,26021,26024,26035,26054]) (.node 26188 (.leaf [26059,26066,26090,26099,26110,26135,26141,26144,26165,26174,26180,26186]) (.leaf [26188,26189,26203,26210,26231,26234,26275,26276,26294,26300,26309,26345]))) (.node 26594 (.node 26471 (.leaf [26369,26374,26389,26390,26395,26396,26419,26420,26440,26456,26458,26459]) (.leaf [26471,26473,26474,26495,26504,26516,26525,26531,26561,26564,26584,26585])) (.node 26725 (.leaf [26594,26608,26623,26624,26635,26659,26681,26689,26696,26710,26711,26720]) (.leaf [26725,26726,26729,26924,26935,26938,26944,26945,26954,26965,26989,26990])))))) (.node 29609 (.node 27880 (.node 27370 (.node 27130 (.leaf [26996,26998,27014,27020,27028,27049,27050,27055,27059,27100,27110,27116]) (.node 27244 (.leaf [27130,27134,27175,27193,27199,27200,27205,27209,27214,27215,27221,27224]) (.leaf [27244,27251,27260,27265,27274,27296,27298,27329,27344,27350,27358,27359]))) (.node 27595 (.node 27490 (.leaf [27370,27371,27373,27385,27386,27389,27410,27416,27419,27455,27464,27485]) (.leaf [27490,27493,27500,27514,27523,27524,27539,27544,27554,27575,27580,27590])) (.node 27718 (.leaf [27595,27604,27605,27611,27614,27619,27650,27655,27658,27671,27680,27716]) (.leaf [27718,27739,27749,27775,27779,27794,27815,27824,27830,27839,27844,27865])))) (.node 28520 (.node 28235 (.leaf [27880,27881,27883,28109,28114,28115,28123,28160,28168,28169,28205,28214]) (.node 28354 (.leaf [28235,28240,28244,28249,28271,28274,28280,28285,28289,28310,28346,28349]) (.leaf [28354,28361,28376,28400,28415,28430,28436,28438,28439,28454,28475,28504]))) (.node 28865 (.node 28670 (.leaf [28520,28529,28544,28586,28595,28604,28610,28615,28648,28649,28655,28664]) (.leaf [28670,28735,28760,28768,28769,28781,28784,28826,28829,28843,28850,28864])) (.node 29344 (.leaf [28865,29090,29099,29114,29179,29189,29194,29225,29246,29279,29315,29330]) (.leaf [29344,29360,29404,29413,29474,29494,29495,29500,29534,29591,29594,29599]))))) (.node 30895 (.node 30305 (.node 29846 (.leaf [29609,29645,29654,29668,29699,29756,29759,29764,29810,29819,29825,29834]) (.node 30011 (.leaf [29846,29849,29894,29920,29921,29923,29924,29930,29939,29960,29999,30004]) (.leaf [30011,30014,30214,30224,30236,30239,30253,30254,30260,30265,30266,30269]))) (.node 30565 (.node 30461 (.leaf [30305,30311,30313,30314,30340,30344,30359,30380,30395,30410,30425,30455]) (.leaf [30461,30463,30464,30479,30485,30491,30493,30494,30508,30521,30524,30550])) (.node 30740 (.leaf [30565,30584,30625,30650,30659,30664,30670,30680,30689,30716,30731,30739]) (.leaf [30740,30748,30760,30785,30791,30794,30800,30814,30823,30824,30845,30884])))) (.node 31469 (.node 31018 (.leaf [30895,30925,30926,30929,30949,30950,30956,30971,30989,31000,31009,31010]) (.node 31310 (.leaf [31018,31019,31235,31243,31244,31256,31258,31259,31279,31280,31304,31309]) (.leaf [31310,31319,31324,31330,31345,31348,31379,31394,31420,31424,31444,31445]))) (.node 31639 (.node 31555 (.leaf [31469,31474,31475,31481,31483,31484,31490,31496,31499,31504,31510,31550]) (.leaf [31555,31570,31579,31585,31586,31588,31610,31616,31618,31619,31630,31631])) (.node 31774 (.leaf [31639,31645,31646,31654,31660,31720,31721,31724,31736,31744,31750,31753]) (.leaf [31774,31789,31799,31811,31834,31841,31870,31871,31873,31879,31894,31909]))))))) (.node 36649 (.node 34255 (.node 33044 (.node 32443 (.node 32009 (.leaf [31915,31916,31954,31955,31963,31970,31978,31984,31990,31993,32000,32005]) (.node 32120 (.leaf [32009,32030,32039,32045,32050,32059,32066,32069,32081,32084,32104,32113]) (.leaf [32120,32129,32144,32149,32150,32159,32365,32369,32374,32375,32384,32435]))) (.node 32729 (.node 32570 (.leaf [32443,32459,32471,32489,32494,32495,32503,32530,32534,32545,32546,32555]) (.leaf [32570,32606,32608,32615,32645,32653,32654,32660,32669,32696,32699,32728])) (.node 32930 (.leaf [32729,32740,32795,32803,32810,32816,32831,32834,32884,32894,32900,32908]) (.leaf [32930,32936,32945,32966,32968,32969,32984,32990,32999,33020,33029,33041])))) (.node 33605 (.node 33385 (.leaf [33044,33050,33073,33094,33100,33101,33104,33115,33118,33155,33364,33380]) (.node 33485 (.leaf [33385,33389,33424,33431,33439,33440,33448,33449,33455,33460,33463,33464]) (.leaf [33485,33494,33515,33524,33538,33539,33544,33545,33568,33589,33596,33599]))) (.node 33980 (.node 33791 (.leaf [33605,33614,33629,33635,33649,33650,33659,33694,33695,33731,33763,33770]) (.leaf [33791,33821,33824,33845,33866,33880,33883,33890,33899,33944,33958,33971])) (.node 34105 (.leaf [33980,33985,33988,33989,34015,34019,34034,34045,34046,34064,34085,34090]) (.leaf [34105,34106,34109,34120,34136,34138,34139,34154,34184,34198,34214,34219]))))) (.node 35609 (.node 34844 (.node 34541 (.leaf [34255,34274,34285,34286,34288,34289,34310,34319,34504,34513,34514,34540]) (.node 34691 (.leaf [34541,34588,34589,34604,34634,34646,34649,34670,34675,34679,34684,34685]) (.leaf [34691,34700,34721,34745,34760,34765,34769,34775,34784,34799,34814,34834]))) (.node 35120 (.node 35015 (.leaf [34844,34858,34870,34874,34889,34925,34931,34934,34940,34964,34978,35009]) (.leaf [35015,35029,35030,35053,35074,35080,35083,35090,35104,35105,35113,35114])) (.node 35276 (.leaf [35120,35135,35174,35180,35185,35188,35194,35200,35204,35216,35218,35255]) (.leaf [35276,35278,35294,35299,35309,35500,35503,35524,35534,35569,35599,35600])))) (.node 36035 (.node 35734 (.leaf [35609,35615,35623,35624,35630,35639,35659,35680,35681,35698,35711,35713]) (.node 35846 (.leaf [35734,35735,35744,35764,35765,35770,35774,35789,35794,35830,35831,35833]) (.leaf [35846,35854,35860,35864,35878,35905,35924,35929,35996,36004,36005,36029]))) (.node 36274 (.node 36190 (.leaf [36035,36043,36044,36070,36074,36089,36110,36119,36155,36163,36164,36178]) (.leaf [36190,36194,36199,36206,36208,36230,36235,36236,36239,36260,36265,36268])) (.node 36359 (.leaf [36274,36275,36289,36290,36295,36298,36319,36320,36329,36341,36344,36358]) (.leaf [36359,36374,36400,36410,36416,36418,36419,36424,36433,36448,36449,36463])))))) (.node 38920 (.node 37910 (.node 37085 (.node 36704 (.leaf [36649,36655,36658,36659,36664,36673,36674,36680,36688,36689,36694,36700]) (.node 36905 (.leaf [36704,36724,36725,36749,36775,36790,36820,36821,36824,36850,36869,36890]) (.leaf [36905,36929,36935,36943,36959,36989,37003,37030,37031,37034,37060,37061]))) (.node 37354 (.node 37184 (.leaf [37085,37091,37099,37105,37108,37109,37115,37124,37150,37154,37181,37183]) (.leaf [37184,37195,37198,37220,37228,37250,37259,37270,37285,37309,37315,37319])) (.node 37690 (.leaf [37354,37391,37400,37414,37415,37424,37430,37645,37655,37660,37679,37684]) (.leaf [37690,37694,37715,37730,37753,37765,37768,37769,37784,37829,37850,37879])))) (.node 38399 (.node 38096 (.leaf [37910,37933,37934,37939,37945,37975,37991,38021,38066,38074,38089,38095]) (.node 38249 (.leaf [38096,38110,38135,38156,38164,38165,38185,38189,38210,38225,38239,38240]) (.leaf [38249,38260,38264,38275,38276,38308,38309,38324,38336,38339,38344,38354]))) (.node 38563 (.node 38489 (.leaf [38399,38404,38414,38426,38441,38443,38464,38470,38473,38474,38485,38488]) (.leaf [38489,38494,38495,38501,38504,38509,38515,38518,38519,38540,38546,38549])) (.node 38819 (.leaf [38563,38564,38576,38584,38591,38599,38608,38795,38800,38801,38804,38816]) (.leaf [38819,38825,38830,38834,38839,38845,38848,38849,38869,38878,38894,38914]))))) (.node 39929 (.node 39304 (.node 39065 (.leaf [38920,38938,38939,38960,39005,39011,39014,39035,39041,39044,39056,39058]) (.node 39161 (.leaf [39065,39070,39071,39074,39080,39086,39095,39104,39133,39134,39145,39154]) (.leaf [39161,39164,39169,39178,39179,39205,39224,39253,39254,39260,39269,39295]))) (.node 39595 (.node 39463 (.leaf [39304,39311,39325,39329,39340,39365,39379,39395,39410,39415,39425,39460]) (.leaf [39463,39464,39475,39479,39491,39536,39538,39539,39566,39580,39584,39589])) (.node 39839 (.leaf [39595,39596,39598,39599,39785,39790,39799,39808,39814,39815,39830,39838]) (.leaf [39839,39859,39874,39875,39884,39890,39899,39905,39910,39914,39919,39926])))) (.node 40375 (.node 40078 (.leaf [39929,39959,39964,39970,39979,39989,39994,40004,40025,40063,40069,40070]) (.node 40214 (.leaf [40078,40090,40091,40120,40121,40129,40136,40144,40145,40159,40168,40189]) (.leaf [40214,40226,40234,40249,40250,40256,40279,40289,40294,40301,40325,40331]))) (.node 40616 (.node 40484 (.leaf [40375,40379,40391,40415,40420,40423,40424,40460,40465,40469,40474,40483]) (.leaf [40484,40519,40520,40534,40535,40559,40564,40565,40570,40589,40610,40615])) (.node 40715 (.leaf [40616,40619,40624,40631,40633,40645,40646,40648,40661,40685,40693,40700]) (.leaf [40715])))))))))

set_option maxRecDepth 100000 in
private def t17 : Tree :=
  (.node 23429 (.node 12395 (.node 6404 (.node 4154 (.node 3044 (.node 2630 (.leaf [2339,2359,2360,2414,2516,2519,2525,2534,2540,2549,2570,2606]) (.leaf [2630,2639,2690,2759,2764,2789,2861,2909,2914,2936,2945,3041])) (.node 3610 (.leaf [3044,3089,3101,3110,3320,3326,3359,3425,3440,3455,3464,3590]) (.leaf [3610,3731,3746,3836,3905,3920,3980,3989,4019,4064,4079,4121]))) (.node 4886 (.node 4511 (.leaf [4154,4184,4196,4220,4235,4250,4256,4265,4274,4289,4475,4499]) (.leaf [4511,4565,4586,4604,4640,4715,4769,4780,4784,4804,4841,4859])) (.node 5246 (.leaf [4886,4934,4970,5014,5015,5054,5066,5069,5186,5210,5225,5234]) (.node 5981 (.leaf [5246,5576,5579,5644,5669,5681,5735,5774,5801,5885,5909,5924]) (.leaf [5981,5999,6050,6095,6104,6170,6224,6254,6299,6344,6386,6401]))))) (.node 9041 (.node 7400 (.node 6929 (.leaf [6404,6419,6659,6701,6764,6794,6821,6860,6866,6884,6896,6905]) (.leaf [6929,6959,6989,6995,7046,7196,7220,7301,7310,7370,7376,7379])) (.node 8144 (.leaf [7400,7409,7421,7424,7619,7724,7774,7820,7856,8051,8129,8141]) (.node 8486 (.leaf [8144,8159,8315,8324,8345,8381,8390,8399,8434,8444,8456,8474]) (.leaf [8486,8516,8534,8546,8549,8579,8774,8816,8855,8861,8876,8884])))) (.node 10985 (.node 10025 (.leaf [9041,9115,9145,9170,9304,9311,9530,9799,9839,9850,9853,9956]) (.leaf [10025,10034,10094,10286,10324,10339,10340,10355,10496,10631,10721,10910])) (.node 11525 (.leaf [10985,11000,11030,11039,11209,11240,11276,11405,11450,11495,11504,11509]) (.node 12079 (.leaf [11525,11549,11591,11600,11606,11615,11668,11684,11900,11990,12014,12029]) (.leaf [12079,12080,12095,12116,12139,12170,12199,12206,12254,12266,12320,12325])))))) (.node 16904 (.node 14321 (.node 13139 (.node 12725 (.leaf [12395,12439,12449,12470,12509,12566,12581,12610,12611,12614,12650,12665]) (.leaf [12725,12731,12755,12764,12770,12800,12809,12839,12854,13064,13091,13109])) (.node 13394 (.leaf [13139,13151,13160,13190,13199,13229,13250,13256,13294,13325,13340,13354]) (.node 13751 (.leaf [13394,13424,13430,13504,13505,13529,13595,13631,13634,13661,13669,13724]) (.leaf [13751,13790,13804,13820,13835,13859,14045,14216,14219,14264,14306,14309])))) (.node 15410 (.node 14819 (.leaf [14321,14339,14486,14560,14561,14615,14639,14669,14681,14711,14735,14780]) (.leaf [14819,14834,14845,14921,14951,14999,15005,15014,15320,15341,15373,15404])) (.node 15890 (.leaf [15410,15454,15485,15539,15635,15674,15704,15709,15740,15785,15869,15881]) (.node 16385 (.leaf [15890,15899,15914,15965,15971,16004,16220,16229,16235,16265,16280,16289]) (.leaf [16385,16399,16454,16460,16484,16519,16550,16624,16685,16760,16775,16901]))))) (.node 19169 (.node 17795 (.node 17531 (.leaf [16904,16946,16961,16964,16970,17054,17099,17134,17159,17429,17444,17455]) (.leaf [17531,17546,17549,17564,17609,17621,17651,17654,17705,17759,17774,17789])) (.node 18344 (.leaf [17795,17819,17870,17876,17945,17950,18014,18101,18103,18116,18131,18140]) (.node 18791 (.leaf [18344,18386,18463,18479,18509,18575,18584,18635,18740,18749,18764,18779]) (.leaf [18791,18836,18839,18875,18929,18974,19016,19031,19076,19094,19130,19166])))) (.node 22166 (.node 21844 (.leaf [19169,19244,19265,19304,21635,21689,21731,21734,21740,21806,21836,21839]) (.leaf [21844,21854,21875,21890,21919,21920,21940,22040,22085,22094,22159,22160])) (.node 22676 (.leaf [22166,22169,22175,22184,22211,22259,22271,22334,22349,22406,22624,22664]) (.node 23030 (.leaf [22676,22679,22699,22705,22706,22769,22820,22829,22904,22934,22969,23009]) (.leaf [23030,23081,23096,23129,23159,23165,23210,23225,23264,23294,23339,23360]))))))) (.node 32141 (.node 28115 (.node 25694 (.node 24356 (.node 23981 (.leaf [23429,23480,23504,23549,23561,23570,23579,23780,23785,23891,23951,23960]) (.leaf [23981,23996,24020,24029,24059,24131,24184,24214,24221,24224,24275,24289])) (.node 25025 (.leaf [24356,24370,24449,24515,24545,24806,24890,24956,24971,24980,25010,25019]) (.node 25346 (.leaf [25025,25064,25154,25189,25211,25219,25226,25265,25279,25288,25300,25316]) (.leaf [25346,25394,25429,25430,25475,25526,25616,25619,25631,25679,25685,25691])))) (.node 26621 (.node 26279 (.leaf [25694,25709,25730,25934,26035,26038,26069,26090,26126,26135,26189,26234]) (.leaf [26279,26285,26293,26305,26381,26420,26495,26515,26516,26524,26540,26585])) (.node 27266 (.leaf [26621,26639,26681,26714,26915,27025,27125,27176,27185,27194,27200,27259]) (.node 27626 (.leaf [27266,27329,27371,27431,27440,27449,27464,27509,27521,27530,27554,27614]) (.leaf [27626,27629,27650,27701,27710,27791,27794,27830,27845,27884,28100,28109]))))) (.node 30340 (.node 28769 (.node 28439 (.leaf [28115,28169,28184,28199,28214,28265,28271,28280,28325,28355,28414,28424]) (.leaf [28439,28490,28529,28541,28544,28604,28610,28619,28679,28694,28699,28730])) (.node 29195 (.leaf [28769,28805,28835,28841,29060,29069,29099,29135,29159,29171,29180,29186]) (.node 29669 (.leaf [29195,29204,29225,29246,29279,29339,29350,29395,29396,29414,29576,29639]) (.leaf [29669,29695,29741,29759,29864,29959,29990,29999,30004,30026,30029,30269])))) (.node 31019 (.node 30635 (.leaf [30340,30341,30388,30389,30394,30431,30461,30479,30500,30554,30581,30595]) (.leaf [30635,30644,30650,30689,30716,30755,30799,30809,30824,30830,30845,30974])) (.node 31475 (.leaf [31019,31205,31214,31304,31345,31370,31379,31420,31421,31424,31451,31469]) (.node 31841 (.leaf [31475,31490,31505,31541,31544,31616,31676,31709,31739,31784,31814,31829]) (.leaf [31841,31844,31874,31919,31940,32006,32009,32051,32069,32084,32126,32129])))))) (.node 36725 (.node 34319 (.node 32998 (.node 32624 (.leaf [32141,32150,32171,32174,32405,32414,32444,32525,32546,32555,32579,32621]) (.leaf [32624,32651,32734,32801,32830,32854,32900,32909,32930,32936,32951,32969])) (.node 33530 (.leaf [32998,33029,33065,33110,33119,33131,33155,33350,33389,33395,33460,33494]) (.node 34019 (.leaf [33530,33536,33545,33566,33719,33731,33800,33806,33875,33929,33956,33974]) (.leaf [34019,34049,34085,34091,34106,34109,34130,34154,34199,34265,34274,34318])))) (.node 35534 (.node 34915 (.leaf [34319,34505,34544,34649,34700,34709,34781,34805,34814,34856,34874,34910]) (.leaf [34915,35045,35105,35111,35135,35201,35261,35264,35270,35300,35309,35525])) (.node 36005 (.leaf [35534,35585,35600,35624,35699,35756,35789,35855,35861,35864,35924,35930]) (.node 36326 (.leaf [36005,36011,36029,36080,36089,36095,36164,36209,36269,36284,36290,36299]) (.leaf [36326,36329,36341,36350,36359,36395,36419,36440,36455,36461,36464,36659]))))) (.node 38894 (.node 37649 (.node 37145 (.leaf [36725,36739,36815,36845,36850,36854,36920,36959,36980,36989,37034,37075]) (.leaf [37145,37154,37166,37169,37184,37264,37316,37364,37409,37439,37454,37639])) (.node 38045 (.leaf [37649,37664,37694,37724,37751,37760,37784,37811,37859,37925,37931,38020]) (.node 38441 (.leaf [38045,38051,38066,38105,38144,38165,38189,38215,38276,38309,38339,38375]) (.leaf [38441,38474,38479,38504,38540,38546,38600,38609,38795,38804,38834,38876])))) (.node 39419 (.node 39206 (.leaf [38894,38900,38915,38920,38939,38969,39014,39059,39095,39104,39134,39164]) (.leaf [39206,39236,39269,39289,39290,39296,39320,39326,39329,39365,39380,39386])) (.node 39980 (.leaf [39419,39425,39464,39500,39584,39599,39824,39884,39929,39950,39959,39965]) (.node 40379 (.leaf [39980,39995,40001,40004,40136,40151,40166,40229,40249,40256,40369,40370]) (.leaf [40379,40420,40421,40484,40571,40580,40616,40640]))))))))

set_option maxRecDepth 100000 in
private def t18 : Tree :=
  (.node 16618 (.leaf [2848,3835,7090,8908,10165,10438,10999,11218,11569,11923,12343,16453]) (.node 32689 (.leaf [16618,16858,24973,25234,25294,26359,27094,28585,29095,29965,30619,32629]) (.leaf [32689,33043,33715,33760,33985,35050,36070])))

set_option maxRecDepth 100000 in
private def t19 : Tree :=
  (.node 31564 (.leaf [2785,3448,6139,8560,8818,9043,10045,13108,22420,24148,24883,31279]) (.leaf [31564,34108,36259]))

set_option maxRecDepth 100000 in
private def t20 : Tree :=
  (.node 23314 (.node 11368 (.node 7210 (.node 5470 (.leaf [2638,2668,2785,2869,2953,3103,3118,3340,3793,3940,4594,4918]) (.leaf [5470,5515,5998,6040,6175,6208,6625,6670,6673,6748,6820,7024])) (.node 9565 (.leaf [7210,7393,7873,7954,7969,7993,8125,8290,8374,8383,9064,9199]) (.leaf [9565,9808,10135,10210,10270,10345,10384,10393,10534,11008,11089,11113]))) (.node 16450 (.node 13570 (.leaf [11368,11479,11608,11899,12163,12415,12499,12520,12568,12673,13060,13405]) (.leaf [13570,13645,13678,14098,14410,14554,14944,15244,15364,15658,15943,16384])) (.node 17605 (.leaf [16450,16555,16600,16693,16729,16810,16828,16945,17344,17473,17485,17584]) (.node 19114 (.leaf [17605,17788,17893,17980,18013,18445,18538,18544,18634,18694,18829,19015]) (.leaf [19114,19123,19279,21760,21943,22003,22069,22165,22798,22819,23035,23119]))))) (.node 32503 (.node 26428 (.node 25045 (.leaf [23314,23374,23413,23920,24040,24085,24214,24400,24559,24859,24883,24898]) (.leaf [25045,25048,25285,25288,25303,25465,25543,25693,25714,26173,26308,26338])) (.node 29104 (.leaf [26428,26464,26548,26629,26923,27094,27103,27343,27448,27490,27685,28168]) (.leaf [29104,29554,29863,30574,30580,31000,31015,31618,31780,31894,32368,32455]))) (.node 35950 (.node 34303 (.leaf [32503,32548,32650,32803,32965,32968,33385,33388,33625,33883,34045,34294]) (.leaf [34303,34540,34588,34744,34870,34963,35023,35053,35278,35530,35794,35938])) (.node 37288 (.leaf [35950,35968,36118,36328,36358,36658,36673,36703,36730,37018,37078,37198]) (.node 39955 (.leaf [37288,37678,37729,37744,38488,39100,39124,39133,39220,39268,39343,39598]) (.leaf [39955,39958,40054,40168,40279,40573,40615]))))))

set_option maxRecDepth 100000 in
private def t21 : Tree :=
  (.leaf [3725,4124,8249,16499,25610,32999,34745,35270,36686])

set_option maxRecDepth 100000 in
private def t22 : Tree :=
  (.node 22180 (.node 9115 (.node 6079 (.leaf [2380,2590,2689,3463,3505,3625,3985,4810,4834,4945,5185,5578]) (.leaf [6079,6085,6235,6313,7315,7699,7738,7873,7960,7969,8569,8770])) (.node 14260 (.leaf [9115,9400,9505,10465,11188,11905,11929,12043,12175,12469,14044,14089]) (.node 16189 (.leaf [14260,14395,14500,14545,14548,14554,14710,14800,15010,15583,15748,15910]) (.leaf [16189,16633,16759,16864,16930,17089,17479,18415,18448,19015,19270,22069])))) (.node 28243 (.node 25144 (.leaf [22180,22294,22639,22870,23074,23425,23470,23863,23965,24145,24235,24910]) (.leaf [25144,25513,25570,25924,26305,26608,26914,27085,27283,27439,27595,27874])) (.node 32395 (.leaf [28243,29818,30598,30688,30895,31015,31285,31330,31585,31639,31879,31915]) (.node 38845 (.leaf [32395,32398,32500,34114,34888,35863,36229,36238,36394,37108,37759,38830]) (.leaf [38845,38920,39160,39469,39994,40120,40525])))))

set_option maxRecDepth 100000 in
private def t23 : Tree :=
  (.node 22391 (.node 11570 (.node 5969 (.leaf [2369,3044,3086,3914,3944,4154,4475,4721,5060,5135,5540,5756]) (.leaf [5969,6419,6629,7049,7829,8399,8474,8864,10175,10595,11276,11510])) (.node 16244 (.leaf [11570,12005,12281,12596,12845,13094,13199,13229,14375,14570,14984,15500]) (.leaf [16244,16799,16865,17114,17726,18389,18479,18539,19004,19094,19184,22304]))) (.node 31949 (.node 27869 (.leaf [22391,22730,23165,23504,24026,24380,25466,25706,26015,26606,26699,27296]) (.leaf [27869,28160,28310,28499,28544,28769,29270,29564,29969,30326,30410,31610])) (.node 35879 (.leaf [31949,32129,32141,32600,32654,32945,33599,34229,34709,35045,35279,35309]) (.node 38189 (.leaf [35879,36191,36359,36440,36944,36959,37244,37310,37340,37646,37649,38174]) (.leaf [38189,38474,39590])))))

set_option maxRecDepth 100000 in
private def t24 : Tree :=
  (.node 22934 (.node 12085 (.node 6881 (.node 3820 (.node 2848 (.leaf [2339,2360,2380,2429,2531,2570,2600,2695,2771,2825,2831,2834]) (.leaf [2848,2929,3089,3329,3350,3418,3424,3494,3650,3700,3755,3775])) (.node 5185 (.leaf [3820,3866,4100,4244,4289,4474,4676,4810,4856,4945,4949,5060]) (.node 6134 (.leaf [5185,5246,5270,5539,5545,5578,5816,5884,5935,5999,6079,6080]) (.leaf [6134,6244,6259,6269,6290,6305,6341,6628,6670,6734,6760,6824])))) (.node 8579 (.node 7804 (.leaf [6881,6959,7004,7123,7124,7154,7198,7301,7315,7715,7745,7795]) (.leaf [7804,7805,7850,7873,7960,7976,7979,8045,8216,8324,8444,8489])) (.node 9895 (.leaf [8579,8816,9055,9115,9193,9268,9311,9335,9400,9559,9836,9880]) (.node 11245 (.leaf [9895,10030,10105,10135,10136,10931,10960,10964,10984,11000,11045,11050]) (.leaf [11245,11315,11539,11548,11605,11614,11690,11905,11914,11929,11945,12040]))))) (.node 16984 (.node 13766 (.node 13340 (.leaf [12085,12164,12200,12281,12539,12635,12734,12761,12778,12859,13093,13229]) (.leaf [13340,13420,13423,13490,13520,13529,13555,13570,13640,13723,13736,13754])) (.node 14834 (.leaf [13766,14089,14165,14174,14260,14324,14374,14509,14518,14639,14710,14729]) (.node 15860 (.leaf [14834,14899,14999,15010,15014,15208,15319,15440,15446,15506,15716,15739]) (.leaf [15860,15959,16229,16270,16303,16319,16375,16385,16654,16804,16814,16930])))) (.node 18514 (.node 17680 (.leaf [16984,17023,17054,17134,17135,17144,17159,17375,17489,17515,17540,17654]) (.leaf [17680,17846,17860,17930,17951,17980,18044,18085,18089,18095,18118,18415])) (.node 19034 (.leaf [18514,18520,18584,18634,18689,18739,18830,18835,18884,18920,18965,19000]) (.node 21905 (.leaf [19034,19160,19234,19244,19250,19270,21649,21724,21725,21776,21779,21890]) (.leaf [21905,21920,22069,22205,22294,22439,22625,22648,22705,22765,22870,22873])))))) (.node 31721 (.node 27884 (.node 25240 (.node 24161 (.leaf [22934,23173,23294,23359,23473,23494,23540,23794,23824,23834,23861,23965]) (.leaf [24161,24215,24365,24415,24439,24791,25015,25025,25063,25079,25135,25150])) (.node 26165 (.leaf [25240,25271,25286,25541,25570,25634,25648,26009,26036,26069,26099,26111]) (.node 26954 (.leaf [26165,26180,26233,26275,26305,26309,26338,26458,26560,26639,26665,26669]) (.leaf [26954,27265,27539,27595,27614,27694,27794,27824,27845,27850,27859,27883])))) (.node 29728 (.node 28739 (.leaf [27884,28144,28214,28243,28244,28310,28346,28349,28375,28408,28504,28649]) (.leaf [28739,28825,28841,29141,29201,29204,29300,29345,29441,29530,29554,29669])) (.node 30595 (.leaf [29728,29819,29960,29999,30029,30229,30236,30265,30403,30523,30524,30565]) (.node 31286 (.leaf [30595,30596,30664,30688,30710,30785,30839,30874,30895,31015,31235,31258]) (.leaf [31286,31310,31316,31370,31499,31571,31580,31610,31619,31639,31700,31705]))))) (.node 37444 (.node 34129 (.node 32699 (.leaf [31721,31750,31780,31819,31844,31915,32398,32459,32500,32624,32639,32698]) (.leaf [32699,33029,33133,33364,33425,33560,33625,33694,33845,33895,33973,34064])) (.node 35114 (.leaf [34129,34210,34274,34286,34289,34319,34555,34595,34870,34940,34955,35000]) (.node 36229 (.leaf [35114,35119,35128,35245,35539,35639,35714,35936,36035,36044,36133,36206]) (.leaf [36229,36230,36260,36299,36325,36674,36679,36695,37124,37169,37265,37400])))) (.node 39823 (.node 38383 (.leaf [37444,37454,37655,37820,37841,37934,38015,38021,38179,38215,38234,38314]) (.node 39014 (.leaf [38383,38399,38489,38501,38510,38569,38804,38833,38879,38923,38969,38990]) (.leaf [39014,39149,39160,39164,39245,39295,39310,39344,39494,39535,39538,39551]))) (.node 40334 (.leaf [39823,39884,39896,39955,39994,40000,40049,40115,40120,40130,40145,40319]) (.node 40724 (.leaf [40334,40454,40465,40495,40544,40619,40631,40645,40649,40664,40685,40709]) (.leaf [40724,40739,40744])))))))

set_option maxRecDepth 100000 in
private def t25 : Tree :=
  (.node 22753 (.node 11189 (.node 5714 (.node 3919 (.leaf [2455,2459,2534,2570,2600,2621,2773,2780,2833,2875,2969,3463]) (.node 4849 (.leaf [3919,4034,4079,4250,4265,4490,4511,4649,4655,4724,4810,4825]) (.leaf [4849,4985,5150,5189,5210,5264,5480,5485,5515,5594,5605,5645]))) (.node 7721 (.node 6164 (.leaf [5714,5755,5771,5810,5825,5920,5975,5980,6089,6140,6145,6148]) (.leaf [6164,6206,6236,6269,6305,6659,6749,7064,7093,7120,7379,7415])) (.node 9404 (.leaf [7721,7949,8158,8230,8234,8275,8375,8390,8398,8849,8890,9100]) (.leaf [9404,10159,10183,10204,10294,10331,10454,10654,10960,11005,11009,11024])))) (.node 16213 (.node 13555 (.node 12680 (.leaf [11189,11518,11695,11710,11975,12160,12179,12494,12499,12539,12581,12674]) (.leaf [12680,12689,12760,13070,13144,13154,13190,13195,13364,13465,13481,13525])) (.node 14516 (.leaf [13555,13829,13840,14068,14074,14170,14186,14219,14248,14290,14353,14455]) (.leaf [14516,14710,14720,14839,14909,15344,15415,15440,15553,15629,15650,15994]))) (.node 18790 (.node 17474 (.leaf [16213,16274,16460,16469,16660,16766,16790,16930,16978,17381,17435,17470]) (.leaf [17474,17489,17630,17674,17765,17945,17983,18139,18374,18464,18505,18769])) (.node 21899 (.leaf [18790,18880,18949,18995,19025,19031,19045,19214,21688,21808,21854,21890]) (.leaf [21899,22019,22255,22304,22331,22400,22415,22439,22631,22663,22669,22739]))))) (.node 32939 (.node 28409 (.node 25240 (.node 24359 (.leaf [22753,22840,23038,23234,23255,23339,23404,23464,23474,23561,23809,24220]) (.leaf [24359,24415,24449,24460,24520,24524,24905,24985,24989,25048,25060,25079])) (.node 25955 (.leaf [25240,25271,25376,25378,25379,25439,25453,25460,25535,25570,25705,25729]) (.leaf [25955,26219,26294,26390,26555,27059,27269,27343,27595,27694,27749,27865]))) (.node 30971 (.node 30314 (.leaf [28409,28454,28543,28708,28730,28738,28813,29069,29300,29413,29984,30265]) (.leaf [30314,30334,30356,30380,30404,30524,30550,30574,30670,30674,30739,30910])) (.node 32036 (.leaf [30971,30974,31240,31244,31304,31390,31580,31750,31888,31889,31915,31994]) (.leaf [32036,32114,32120,32150,32369,32404,32410,32471,32489,32549,32834,32936])))) (.node 37444 (.node 34999 (.node 33935 (.leaf [32939,32983,33058,33358,33394,33404,33461,33529,33694,33784,33898,33925]) (.leaf [33935,34048,34114,34559,34700,34709,34766,34795,34813,34844,34874,34948])) (.node 36760 (.leaf [34999,35020,35165,35219,35249,35534,35579,35639,36100,36434,36659,36724]) (.leaf [36760,36763,36790,36914,36929,36955,36989,37094,37124,37168,37183,37421]))) (.node 39824 (.node 38510 (.leaf [37444,37649,37670,37675,37691,37828,38050,38051,38104,38155,38171,38473]) (.leaf [38510,38594,38815,38914,38935,38936,38969,39011,39133,39134,39415,39505])) (.node 40744 (.leaf [39824,39830,39875,39910,39985,40003,40039,40145,40255,40285,40585,40639]) (.leaf [40744]))))))

set_option maxRecDepth 100000 in
private def t26 : Tree :=
  (.node 24245 (.node 11684 (.node 4904 (.leaf [2369,2534,2639,2785,3005,3044,3329,3374,3793,4064,4769,4886]) (.node 7820 (.leaf [4904,4994,5104,5846,6179,6419,6824,6830,6914,6956,7049,7379]) (.leaf [7820,8399,8864,9793,10124,10175,10274,10916,11045,11270,11410,11540]))) (.node 16799 (.node 14099 (.leaf [11684,12524,12775,12815,13195,13229,13394,13514,13595,13634,13640,13796]) (.leaf [14099,14324,14456,14570,14909,15320,15724,15821,15959,16225,16244,16795])) (.node 21740 (.leaf [16799,16865,16904,17399,17609,18110,18119,18539,19004,19094,19250,21674]) (.leaf [21740,22061,22220,22304,22349,22394,22415,22679,22819,22874,23248,23504])))) (.node 32414 (.node 27194 (.leaf [24245,24284,24866,25049,25241,25514,25979,26195,26354,26525,26699,27101]) (.node 29441 (.leaf [27194,27530,27539,27584,27749,27793,28310,28364,28649,28769,29099,29335]) (.leaf [29441,29516,29564,30245,30419,30479,30644,31370,31814,31841,32129,32399]))) (.node 37244 (.node 35609 (.leaf [32414,32654,33599,33820,33920,33974,34064,34544,35045,35201,35504,35534]) (.leaf [35609,35660,35879,36284,36290,36359,36731,36815,36905,36910,36989,37109])) (.node 40730 (.leaf [37244,37340,37364,37811,38000,38015,38174,38189,38381,38474,39305,40721]) (.leaf [40730])))))

set_option maxRecDepth 100000 in
private def t27 : Tree :=
  (.node 24109 (.node 12260 (.node 7220 (.leaf [3335,3746,4001,4685,5024,5114,5803,6419,6425,6764,6890,6920]) (.leaf [7220,8279,8795,9431,9455,9800,10000,10369,10660,10964,11173,11696])) (.node 14623 (.leaf [12260,12374,12866,13154,13184,13190,13319,13529,13640,13859,14054,14249]) (.node 18044 (.leaf [14623,14711,14915,14969,15475,15674,15740,15815,15890,17150,17555,17654]) (.leaf [18044,18104,18133,18464,18974,19025,19124,22214,22639,22889,22934,23504])))) (.node 35249 (.node 28274 (.leaf [24109,24239,25450,26069,26234,26350,26954,27170,27419,27575,27779,28244]) (.node 31739 (.leaf [28274,28454,28784,29204,29864,29929,29939,30265,30290,30479,31226,31484]) (.leaf [31739,31844,31889,32129,32156,32699,33385,33494,33791,34184,34544,34910]))) (.node 36989 (.leaf [35249,35534,35744,36044,36119,36164,36230,36299,36359,36365,36749,36929]) (.node 39050 (.leaf [36989,37435,37454,38231,38249,38354,38399,38474,38510,38840,38894,38900]) (.leaf [39050,39074,39179,39206,39251,39295,39506,39914,40040,40153,40405])))))

set_option maxRecDepth 100000 in
private def t28 : Tree :=
  (.node 26008 (.node 11509 (.leaf [2713,2788,2938,3010,3580,3595,4234,6079,6619,9460,10174,11383]) (.leaf [11509,12445,13255,13519,14503,14674,15484,16234,17863,19075,21835,23560])) (.node 34153 (.leaf [26008,27385,27508,27790,28348,28768,29353,30979,32080,32773,32875,33589]) (.leaf [34153,34540,34978,36199,37813,38140,38464,40480,40639,40753])))

set_option maxRecDepth 100000 in
private def t29 : Tree :=
  (.node 27043 (.node 15013 (.leaf [6640,7225,8038,9094,9964,10933,11620,11650,12070,12349,14380,14965]) (.leaf [15013,16429,18994,19294,21928,21994,22798,23224,24889,24955,25375,25615])) (.node 40624 (.leaf [27043,27880,29668,30745,32599,32884,34129,34948,35203,38224,38809,40498]) (.leaf [40624])))

set_option maxRecDepth 100000 in
private def t30 : Tree :=
  (.node 23053 (.leaf [4015,4585,5008,7858,10159,10354,10525,11599,13645,18469,21979,22663]) (.leaf [23053,23380,25624,27853,28708,32404,37729,39289]))

set_option maxRecDepth 100000 in
private def t31 : Tree :=
  (.node 31828 (.leaf [6010,8074,9169,12499,13174,13669,14515,16204,21934,22828,27739,30838]) (.leaf [31828,34918]))

set_option maxRecDepth 100000 in
private def t32 : Tree :=
  (.node 22976 (.leaf [4229,6890,7625,8459,8795,13385,14756,14915,16970,17369,17756,22865]) (.leaf [22976,26675,28175,29096,30785,33956]))

set_option maxRecDepth 100000 in
private def t33 : Tree :=
  (.node 36914 (.leaf [4970,8375,11690,12266,16766,18374,25541,26636,28409,32615,35636,36785]) (.leaf [36914,37115]))

set_option maxRecDepth 100000 in
private def t34 : Tree :=
  (.node 21634 (.node 11624 (.leaf [2474,2996,4739,6206,6763,7094,7168,8074,9169,10364,10616,10909]) (.leaf [11624,13519,13669,13819,13826,14516,14849,15448,16204,16334,16925,18644])) (.node 26555 (.leaf [21634,22400,22664,22828,23089,23336,25271,25559,25595,26051,26210,26473]) (.node 34519 (.leaf [26555,26729,27739,29699,30554,30965,30971,31828,32128,32500,32669,32728]) (.leaf [34519,34700,34918,35569,35869,35969,37018,37289,37714]))))

set_option maxRecDepth 100000 in
private def t35 : Tree :=
  (.node 26636 (.leaf [4841,4970,5914,8375,11690,12266,13265,15199,16766,21635,24545,25541]) (.leaf [26636,28856,32456,32615,35636,37115,37820,38389,39559]))

set_option maxRecDepth 100000 in
private def t36 : Tree :=
  (.node 22739 (.node 11539 (.node 6380 (.node 4258 (.node 3329 (.node 2750 (.node 2429 (.leaf [2329,2330,2335,2339,2359,2366,2369,2375,2380,2381,2420,2426]) (.node 2591 (.leaf [2429,2434,2444,2449,2450,2458,2459,2474,2495,2504,2539,2545]) (.leaf [2591,2600,2606,2609,2615,2624,2639,2659,2699,2704,2711,2713]))) (.node 2966 (.node 2861 (.leaf [2750,2759,2779,2780,2789,2804,2824,2825,2845,2848,2855,2860]) (.leaf [2861,2875,2876,2899,2900,2908,2915,2929,2930,2936,2951,2959])) (.node 3101 (.leaf [2966,2968,2989,2999,3010,3025,3029,3065,3070,3071,3080,3089]) (.leaf [3101,3103,3104,3115,3119,3124,3131,3134,3320,3325,3326,3328])))) (.node 3785 (.node 3505 (.node 3433 (.leaf [3329,3334,3344,3349,3365,3370,3394,3400,3401,3419,3424,3425]) (.leaf [3433,3439,3445,3448,3454,3460,3461,3463,3464,3490,3493,3494])) (.node 3625 (.leaf [3505,3506,3509,3521,3536,3538,3539,3565,3566,3595,3619,3620]) (.leaf [3625,3649,3680,3695,3701,3703,3731,3740,3745,3761,3763,3775]))) (.node 4054 (.node 3910 (.leaf [3785,3790,3791,3815,3820,3835,3836,3844,3854,3869,3889,3905]) (.leaf [3910,3914,3920,3926,3956,3979,3980,3986,3989,4009,4024,4030])) (.node 4150 (.leaf [4054,4055,4085,4091,4094,4100,4105,4109,4114,4120,4123,4145]) (.leaf [4150,4151,4154,4159,4165,4174,4184,4198,4219,4235,4240,4256]))))) (.node 5219 (.node 4775 (.node 4525 (.leaf [4258,4264,4265,4279,4288,4480,4481,4489,4496,4505,4514,4519]) (.node 4649 (.leaf [4525,4526,4529,4556,4558,4574,4580,4585,4603,4604,4615,4645]) (.leaf [4649,4654,4660,4670,4679,4691,4694,4736,4745,4760,4769,4774]))) (.node 4994 (.node 4879 (.leaf [4775,4781,4784,4804,4805,4810,4814,4825,4835,4840,4841,4859]) (.leaf [4879,4880,4885,4910,4915,4916,4925,4931,4948,4949,4975,4979])) (.node 5105 (.leaf [4994,5020,5021,5044,5045,5050,5051,5054,5060,5084,5095,5096]) (.leaf [5105,5110,5143,5149,5155,5159,5173,5185,5188,5189,5216,5218])))) (.node 5915 (.node 5683 (.node 5519 (.leaf [5219,5246,5470,5471,5473,5480,5485,5488,5489,5510,5516,5518]) (.leaf [5519,5540,5590,5591,5594,5609,5629,5630,5645,5650,5669,5675])) (.node 5800 (.leaf [5683,5684,5704,5705,5714,5729,5741,5744,5764,5770,5771,5794]) (.leaf [5800,5801,5816,5830,5845,5849,5875,5878,5893,5900,5906,5908]))) (.node 6139 (.node 6050 (.leaf [5915,5920,5935,5959,5966,5981,5990,5995,6010,6011,6014,6044]) (.leaf [6050,6064,6065,6071,6074,6085,6095,6100,6101,6103,6104,6125])) (.node 6239 (.leaf [6139,6140,6145,6146,6148,6179,6205,6215,6220,6221,6230,6236]) (.leaf [6239,6250,6254,6259,6269,6289,6304,6319,6320,6364,6365,6373])))))) (.node 8849 (.node 7663 (.node 7001 (.node 6716 (.leaf [6380,6385,6389,6409,6416,6419,6431,6634,6656,6670,6674,6701]) (.node 6824 (.leaf [6716,6719,6725,6730,6745,6746,6755,6760,6764,6794,6815,6821]) (.leaf [6824,6829,6835,6839,6866,6911,6920,6929,6985,6986,6989,7000]))) (.node 7309 (.node 7135 (.leaf [7001,7004,7034,7040,7049,7064,7094,7120,7121,7123,7124,7129]) (.leaf [7135,7154,7190,7205,7219,7244,7250,7255,7279,7280,7294,7300])) (.node 7415 (.leaf [7309,7310,7316,7319,7360,7361,7364,7370,7375,7385,7391,7394]) (.leaf [7415,7420,7423,7424,7610,7615,7616,7619,7630,7639,7645,7661])))) (.node 8186 (.node 7900 (.node 7784 (.leaf [7663,7664,7700,7709,7715,7720,7721,7723,7730,7754,7780,7781]) (.leaf [7784,7805,7811,7829,7849,7850,7855,7856,7858,7865,7874,7894])) (.node 8014 (.leaf [7900,7904,7909,7910,7945,7949,7954,7961,7970,7976,7978,7991]) (.leaf [8014,8015,8021,8030,8036,8074,8120,8125,8126,8141,8144,8158]))) (.node 8390 (.node 8291 (.leaf [8186,8189,8194,8195,8219,8224,8230,8269,8275,8279,8284,8290]) (.leaf [8291,8309,8320,8321,8323,8324,8344,8354,8360,8369,8380,8384])) (.node 8534 (.leaf [8390,8395,8414,8443,8444,8458,8465,8471,8474,8486,8509,8510]) (.leaf [8534,8539,8546,8548,8563,8569,8570,8785,8788,8809,8818,8819]))))) (.node 10175 (.node 9350 (.node 9071 (.leaf [8849,8861,8878,8890,8905,8906,8936,8966,8975,9014,9028,9070]) (.node 9179 (.leaf [9071,9094,9100,9101,9116,9130,9133,9134,9145,9146,9169,9178]) (.leaf [9179,9194,9208,9209,9220,9223,9235,9236,9266,9281,9299,9344]))) (.node 9880 (.node 9509 (.leaf [9350,9365,9373,9388,9394,9430,9448,9460,9461,9469,9479,9505]) (.leaf [9509,9514,9520,9521,9566,9770,9779,9791,9806,9808,9839,9875])) (.node 10054 (.leaf [9880,9889,9925,9926,9941,9943,9964,9970,9973,10001,10004,10048]) (.leaf [10054,10063,10084,10093,10105,10114,10121,10123,10124,10135,10165,10169])))) (.node 11039 (.node 10519 (.node 10334 (.leaf [10175,10198,10204,10220,10226,10270,10273,10279,10286,10288,10324,10330]) (.leaf [10334,10355,10360,10369,10390,10391,10430,10445,10451,10459,10489,10499])) (.node 10691 (.leaf [10519,10528,10540,10555,10579,10588,10601,10615,10616,10633,10670,10690]) (.leaf [10691,10705,10721,10931,10933,10939,10960,10961,10984,11024,11035,11038]))) (.node 11354 (.node 11204 (.leaf [11039,11044,11045,11050,11051,11096,11113,11120,11150,11180,11189,11201]) (.leaf [11204,11210,11239,11240,11246,11260,11294,11315,11320,11339,11345,11350])) (.node 11440 (.leaf [11354,11359,11369,11374,11375,11380,11405,11410,11414,11419,11426,11429]) (.leaf [11440,11441,11480,11485,11489,11504,11510,11515,11524,11530,11531,11533]))))))) (.node 16004 (.node 13769 (.node 12560 (.node 12071 (.node 11683 (.leaf [11539,11540,11545,11548,11569,11620,11644,11651,11660,11666,11669,11675]) (.node 11974 (.leaf [11683,11690,11699,11704,11711,11714,11906,11920,11921,11923,11938,11939]) (.leaf [11974,11975,11981,11983,11996,12011,12020,12029,12034,12040,12065,12070]))) (.node 12269 (.node 12193 (.leaf [12071,12079,12088,12089,12095,12115,12116,12146,12149,12155,12170,12190]) (.leaf [12193,12194,12205,12209,12229,12230,12235,12250,12251,12253,12254,12259])) (.node 12415 (.leaf [12269,12274,12280,12281,12283,12340,12355,12371,12395,12400,12404,12409]) (.leaf [12415,12433,12439,12448,12470,12478,12485,12493,12508,12523,12524,12539])))) (.node 13220 (.node 12821 (.node 12673 (.leaf [12560,12565,12566,12568,12569,12589,12604,12613,12635,12643,12650,12665]) (.leaf [12673,12679,12688,12689,12700,12724,12739,12746,12748,12776,12799,12815])) (.node 13085 (.leaf [12821,12830,12838,12839,12844,12865,13054,13064,13069,13075,13076,13079]) (.leaf [13085,13105,13108,13109,13136,13139,13150,13159,13166,13168,13180,13181]))) (.node 13484 (.node 13309 (.leaf [13220,13226,13229,13241,13243,13259,13265,13274,13295,13301,13303,13304]) (.leaf [13309,13315,13361,13364,13390,13394,13409,13415,13429,13435,13439,13465])) (.node 13646 (.leaf [13484,13499,13510,13514,13529,13555,13556,13565,13586,13600,13633,13645]) (.leaf [13646,13664,13669,13670,13676,13690,13694,13723,13724,13736,13751,13760]))))) (.node 14906 (.node 14284 (.node 14089 (.leaf [13769,13789,13805,13820,13828,13835,14044,14050,14059,14065,14080,14081]) (.node 14159 (.leaf [14089,14095,14098,14099,14120,14126,14135,14141,14144,14150,14155,14156]) (.leaf [14159,14165,14170,14185,14189,14209,14215,14231,14234,14249,14254,14260]))) (.node 14575 (.node 14419 (.leaf [14284,14290,14305,14321,14336,14338,14339,14390,14395,14396,14399,14411]) (.leaf [14419,14425,14428,14473,14479,14485,14486,14500,14515,14539,14555,14560])) (.node 14714 (.leaf [14575,14578,14590,14594,14614,14615,14630,14636,14660,14669,14680,14710]) (.leaf [14714,14728,14785,14788,14789,14816,14830,14839,14849,14875,14879,14891])))) (.node 15580 (.node 15280 (.node 14989 (.leaf [14906,14909,14914,14921,14924,14944,14950,14953,14954,14969,14981,14984]) (.leaf [14989,14990,14996,15004,15005,15199,15209,15235,15238,15245,15254,15274])) (.node 15416 (.leaf [15280,15290,15299,15319,15343,15344,15365,15374,15385,15394,15401,15404]) (.leaf [15416,15419,15439,15440,15455,15463,15476,15485,15509,15539,15560,15574]))) (.node 15791 (.node 15710 (.leaf [15580,15583,15611,15620,15635,15655,15659,15671,15695,15700,15703,15709]) (.leaf [15710,15715,15716,15724,15734,15740,15745,15749,15769,15784,15785,15790])) (.node 15890 (.leaf [15791,15793,15809,15814,15824,15829,15830,15835,15836,15859,15874,15880]) (.leaf [15890,15895,15899,15904,15910,15935,15950,15959,15973,15988,15989,16001])))))) (.node 18335 (.node 17111 (.node 16610 (.node 16309 (.leaf [16004,16189,16198,16214,16225,16234,16243,16244,16274,16289,16294,16303]) (.node 16429 (.leaf [16309,16310,16319,16334,16364,16369,16375,16379,16384,16399,16400,16405]) (.leaf [16429,16430,16445,16454,16460,16474,16480,16528,16540,16541,16564,16571]))) (.node 16820 (.node 16724 (.leaf [16610,16619,16624,16634,16645,16655,16661,16685,16690,16705,16709,16714]) (.leaf [16724,16736,16759,16765,16768,16774,16775,16784,16796,16805,16810,16814])) (.node 16994 (.leaf [16820,16829,16864,16874,16901,16925,16934,16940,16946,16949,16963,16990]) (.leaf [16994,17024,17029,17036,17044,17054,17059,17065,17069,17090,17095,17105])))) (.node 17726 (.node 17470 (.node 17381 (.leaf [17111,17114,17140,17149,17155,17156,17344,17350,17354,17360,17368,17380]) (.leaf [17381,17383,17396,17398,17419,17420,17425,17429,17444,17450,17459,17465])) (.node 17605 (.leaf [17470,17471,17479,17480,17485,17489,17519,17549,17560,17585,17593,17600]) (.leaf [17605,17609,17630,17638,17639,17644,17651,17680,17684,17699,17704,17714]))) (.node 17974 (.node 17861 (.leaf [17726,17729,17750,17755,17765,17770,17785,17788,17794,17804,17819,17839]) (.leaf [17861,17863,17870,17915,17923,17924,17930,17944,17951,17954,17965,17968])) (.node 18050 (.leaf [17974,17981,18004,18010,18014,18020,18026,18028,18029,18040,18043,18044]) (.leaf [18050,18055,18056,18080,18086,18109,18116,18130,18131,18134,18140,18149]))))) (.node 19159 (.node 18640 (.node 18410 (.leaf [18335,18340,18344,18349,18364,18373,18374,18379,18380,18385,18386,18409]) (.node 18539 (.leaf [18410,18418,18425,18448,18449,18461,18470,18476,18505,18514,18530,18535]) (.leaf [18539,18545,18575,18590,18599,18605,18610,18611,18613,18619,18626,18634]))) (.node 18929 (.node 18799 (.leaf [18640,18679,18686,18694,18716,18745,18746,18749,18769,18784,18790,18793]) (.leaf [18799,18839,18845,18850,18860,18866,18869,18874,18880,18881,18905,18910])) (.node 19040 (.leaf [18929,18935,18941,18944,18949,18971,18994,18995,19001,19031,19033,19034]) (.leaf [19040,19045,19046,19048,19049,19070,19075,19091,19109,19120,19135,19139])))) (.node 21980 (.node 21686 (.node 19243 (.leaf [19159,19169,19174,19180,19184,19195,19199,19213,19214,19234,19235,19240]) (.leaf [19243,19250,19259,19264,19273,19295,19300,21634,21635,21664,21680,21685])) (.node 21829 (.leaf [21686,21710,21734,21740,21748,21755,21764,21775,21779,21806,21815,21821]) (.leaf [21829,21835,21884,21896,21899,21905,21914,21920,21929,21940,21941,21979]))) (.node 22325 (.node 22168 (.leaf [21980,21985,22010,22019,22049,22055,22064,22084,22090,22099,22109,22129]) (.leaf [22168,22205,22229,22235,22244,22249,22250,22255,22271,22273,22318,22324])) (.node 22439 (.leaf [22325,22346,22349,22369,22370,22394,22406,22414,22415,22421,22424,22438]) (.leaf [22439,22625,22630,22634,22655,22660,22676,22678,22679,22705,22715,22724])))))))) (.node 32105 (.node 27116 (.node 24964 (.node 23810 (.node 23126 (.node 22880 (.leaf [22739,22744,22753,22760,22765,22769,22810,22828,22835,22840,22843,22874]) (.node 22984 (.leaf [22880,22888,22895,22900,22904,22910,22915,22919,22930,22954,22961,22964]) (.leaf [22984,22990,22993,23006,23009,23029,23035,23036,23050,23060,23066,23083]))) (.node 23410 (.node 23290 (.leaf [23126,23129,23143,23159,23210,23216,23219,23234,23240,23249,23255,23284]) (.leaf [23290,23300,23306,23308,23321,23336,23360,23375,23383,23384,23399,23405])) (.node 23494 (.leaf [23410,23414,23420,23428,23429,23449,23465,23471,23474,23485,23486,23489]) (.leaf [23494,23495,23500,23504,23524,23531,23584,23585,23593,23788,23789,23800])))) (.node 24311 (.node 24056 (.node 23905 (.leaf [23810,23815,23819,23824,23830,23855,23860,23863,23864,23869,23870,23894]) (.leaf [23905,23909,23915,23923,23945,23954,23960,23968,23975,23995,24019,24044])) (.node 24224 (.leaf [24056,24059,24080,24085,24110,24115,24133,24148,24194,24200,24215,24223]) (.leaf [24224,24229,24235,24244,24274,24275,24280,24283,24284,24289,24299,24304]))) (.node 24554 (.node 24440 (.leaf [24311,24313,24326,24328,24349,24371,24379,24389,24394,24410,24418,24419]) (.leaf [24440,24446,24449,24455,24461,24469,24490,24515,24521,24530,24544,24545])) (.node 24820 (.leaf [24554,24560,24566,24574,24580,24770,24778,24790,24791,24793,24805,24806]) (.leaf [24820,24844,24851,24854,24874,24883,24884,24898,24905,24935,24940,24944]))))) (.node 25975 (.node 25340 (.node 25069 (.leaf [24964,24970,24971,24973,24988,25010,25018,25030,25039,25048,25049,25063]) (.node 25234 (.leaf [25069,25075,25108,25114,25120,25124,25139,25150,25154,25174,25180,25181]) (.leaf [25234,25235,25240,25241,25264,25265,25270,25286,25295,25300,25304,25316]))) (.node 25555 (.node 25459 (.leaf [25340,25348,25370,25379,25385,25390,25399,25429,25430,25436,25444,25445]) (.leaf [25459,25468,25475,25480,25481,25483,25511,25534,25540,25541,25544,25549])) (.node 25705 (.leaf [25555,25565,25594,25595,25601,25603,25609,25630,25639,25646,25670,25679]) (.leaf [25705,25714,25715,25730,25735,25930,25931,25940,25949,25961,25963,25964])))) (.node 26434 (.node 26179 (.node 26060 (.leaf [25975,25979,26009,26015,26023,26024,26029,26035,26036,26044,26053,26054]) (.leaf [26060,26069,26090,26098,26111,26143,26164,26165,26170,26171,26173,26174])) (.node 26294 (.leaf [26179,26186,26189,26194,26195,26231,26255,26260,26261,26275,26276,26285]) (.leaf [26294,26309,26354,26360,26366,26374,26375,26384,26389,26399,26420,26426]))) (.node 26914 (.node 26590 (.leaf [26434,26440,26495,26504,26509,26510,26531,26533,26540,26545,26560,26564]) (.leaf [26590,26591,26600,26635,26668,26696,26699,26705,26710,26711,26725,26729])) (.node 27040 (.leaf [26914,26920,26921,26924,26938,26968,26990,27010,27014,27020,27028,27029]) (.leaf [27040,27044,27049,27050,27055,27058,27059,27080,27085,27109,27110,27115])))))) (.node 29860 (.node 28175 (.node 27530 (.node 27245 (.leaf [27116,27125,27131,27133,27160,27161,27185,27209,27214,27221,27224,27244]) (.node 27415 (.leaf [27245,27251,27274,27295,27325,27328,27334,27340,27365,27374,27388,27410]) (.leaf [27415,27416,27419,27431,27446,27455,27460,27464,27485,27493,27494,27520]))) (.node 27748 (.node 27625 (.leaf [27530,27535,27538,27544,27545,27554,27581,27596,27598,27605,27611,27619]) (.leaf [27625,27629,27656,27674,27680,27688,27689,27700,27703,27718,27740,27746])) (.node 27854 (.leaf [27748,27749,27754,27760,27778,27779,27785,27793,27814,27815,27830,27839]) (.leaf [27854,27860,27866,27868,27869,27880,28076,28079,28124,28154,28160,28169])))) (.node 28820 (.node 28430 (.node 28309 (.leaf [28175,28195,28198,28204,28214,28234,28244,28256,28270,28280,28286,28289]) (.leaf [28309,28310,28318,28319,28325,28340,28346,28355,28379,28409,28414,28415])) (.node 28640 (.leaf [28430,28439,28445,28490,28495,28496,28520,28529,28534,28535,28580,28609]) (.leaf [28640,28655,28660,28664,28670,28679,28730,28739,28754,28760,28775,28804]))) (.node 29434 (.node 29195 (.leaf [28820,28829,28856,28859,28874,29060,29069,29099,29114,29174,29189,29194]) (.leaf [29195,29246,29276,29300,29323,29336,29339,29345,29350,29354,29360,29368])) (.node 29675 (.leaf [29434,29474,29509,29524,29534,29561,29564,29578,29594,29600,29608,29659]) (.leaf [29675,29699,29720,29729,29759,29794,29810,29831,29840,29846,29849,29855]))))) (.node 30926 (.node 30491 (.node 30250 (.leaf [29860,29894,29908,29924,29968,29969,29983,29984,30214,30221,30230,30238]) (.node 30356 (.leaf [30250,30254,30259,30289,30290,30305,30310,30314,30325,30329,30349,30355]) (.leaf [30356,30359,30380,30389,30403,30416,30419,30425,30434,30460,30470,30479]))) (.node 30724 (.node 30598 (.leaf [30491,30493,30494,30500,30514,30521,30524,30544,30568,30574,30584,30595]) (.leaf [30598,30619,30625,30628,30635,30644,30655,30664,30670,30674,30679,30689])) (.node 30835 (.leaf [30724,30731,30746,30755,30763,30784,30790,30800,30809,30815,30821,30830]) (.leaf [30835,30850,30854,30875,30883,30884,30896,30910,30911,30914,30920,30925])))) (.node 31645 (.node 31334 (.node 31234 (.leaf [30926,30929,30950,30959,30965,30971,31004,31009,31015,31019,31214,31225]) (.leaf [31234,31235,31241,31244,31250,31259,31279,31280,31295,31319,31330,31333])) (.node 31499 (.leaf [31334,31340,31348,31375,31376,31394,31409,31420,31424,31444,31474,31495]) (.leaf [31499,31504,31505,31540,31544,31558,31564,31588,31589,31615,31625,31640]))) (.node 31865 (.node 31750 (.leaf [31645,31654,31661,31669,31675,31676,31700,31705,31715,31720,31721,31745]) (.leaf [31750,31751,31754,31811,31814,31820,31828,31829,31834,31840,31841,31864])) (.node 31984 (.leaf [31865,31870,31874,31895,31900,31904,31916,31919,31939,31946,31955,31961]) (.leaf [31984,31990,31993,31994,31999,32029,32030,32038,32039,32068,32081,32084]))))))) (.node 36899 (.node 34850 (.node 33538 (.node 32729 (.node 32459 (.leaf [32105,32113,32114,32126,32129,32134,32135,32369,32389,32399,32414,32435]) (.node 32549 (.leaf [32459,32470,32480,32485,32489,32494,32495,32504,32531,32534,32539,32548]) (.leaf [32549,32555,32570,32579,32639,32645,32654,32660,32669,32696,32713,32728]))) (.node 33059 (.node 32876 (.leaf [32729,32734,32744,32764,32794,32815,32819,32833,32834,32854,32861,32864]) (.leaf [32876,32905,32909,32935,32938,32990,33020,33025,33034,33035,33041,33043])) (.node 33403 (.leaf [33059,33095,33119,33124,33125,33149,33155,33163,33373,33380,33388,33389]) (.leaf [33403,33425,33431,33448,33455,33460,33463,33464,33485,33493,33520,33535])))) (.node 34154 (.node 33851 (.node 33700 (.leaf [33538,33551,33566,33598,33620,33626,33628,33629,33635,33643,33656,33659]) (.leaf [33700,33703,33715,33733,33784,33794,33806,33809,33815,33820,33821,33845])) (.node 34030 (.leaf [33851,33866,33869,33899,33935,33950,33979,33980,33989,34010,34016,34019]) (.leaf [34030,34033,34055,34060,34063,34085,34093,34099,34108,34109,34124,34153]))) (.node 34631 (.node 34505 (.leaf [34154,34174,34180,34183,34184,34196,34214,34220,34229,34274,34288,34304]) (.leaf [34505,34510,34514,34519,34525,34529,34535,34541,34543,34544,34559,34616])) (.node 34754 (.leaf [34631,34646,34649,34670,34679,34700,34705,34708,34709,34724,34745,34751]) (.leaf [34754,34760,34768,34769,34774,34784,34790,34804,34814,34835,34844,34849]))))) (.node 35834 (.node 35219 (.node 35015 (.leaf [34850,34864,34879,34888,34889,34924,34934,34945,34954,34955,34963,34964]) (.node 35134 (.leaf [35015,35021,35023,35030,35036,35045,35053,35075,35081,35099,35105,35120]) (.leaf [35134,35135,35170,35173,35174,35185,35186,35189,35194,35195,35201,35210]))) (.node 35620 (.node 35495 (.leaf [35219,35240,35255,35261,35263,35264,35270,35278,35291,35299,35308,35494]) (.leaf [35495,35503,35504,35531,35534,35569,35575,35593,35594,35606,35614,35615])) (.node 35735 (.leaf [35620,35623,35624,35630,35639,35659,35660,35665,35680,35684,35699,35704]) (.leaf [35735,35756,35765,35771,35774,35780,35794,35795,35803,35804,35824,35833])))) (.node 36259 (.node 36070 (.node 35938 (.leaf [35834,35845,35854,35860,35861,35863,35864,35869,35875,35899,35929,35936]) (.leaf [35938,35950,35959,35966,35989,35998,35999,36004,36028,36034,36040,36044])) (.node 36170 (.leaf [36070,36073,36074,36089,36103,36118,36130,36134,36154,36160,36161,36169]) (.leaf [36170,36176,36178,36194,36199,36209,36229,36230,36235,36238,36245,36254]))) (.node 36658 (.node 36394 (.leaf [36259,36275,36281,36284,36290,36296,36334,36350,36359,36370,36371,36374]) (.leaf [36394,36403,36410,36419,36430,36431,36434,36454,36455,36460,36463,36655])) (.node 36761 (.leaf [36658,36670,36671,36685,36688,36689,36700,36704,36724,36730,36731,36749]) (.leaf [36761,36763,36775,36790,36815,36836,36845,36851,36853,36854,36860,36890])))))) (.node 38795 (.node 37744 (.node 37199 (.node 37004 (.leaf [36899,36904,36914,36919,36941,36943,36950,36956,36980,36988,36989,37001]) (.node 37100 (.leaf [37004,37018,37019,37030,37034,37060,37061,37064,37078,37084,37091,37093]) (.leaf [37100,37114,37121,37123,37124,37145,37150,37154,37159,37166,37195,37196]))) (.node 37393 (.node 37310 (.leaf [37199,37219,37225,37241,37244,37255,37264,37265,37270,37271,37280,37285]) (.leaf [37310,37315,37319,37331,37333,37339,37349,37355,37361,37364,37384,37385])) (.node 37660 (.leaf [37393,37400,37408,37409,37415,37420,37421,37424,37445,37645,37649,37654]) (.leaf [37660,37661,37669,37670,37679,37684,37691,37714,37720,37730,37738,37739])))) (.node 38185 (.node 37969 (.node 37840 (.leaf [37744,37745,37753,37754,37765,37768,37769,37784,37805,37811,37819,37826]) (.leaf [37840,37844,37859,37880,37886,37889,37894,37895,37901,37909,37910,37939])) (.node 38090 (.leaf [37969,37985,37990,37991,37994,37999,38008,38014,38050,38054,38074,38089]) (.leaf [38090,38095,38104,38113,38135,38144,38155,38156,38165,38171,38173,38179]))) (.node 38413 (.node 38305 (.leaf [38185,38209,38218,38219,38255,38260,38264,38269,38275,38279,38299,38300]) (.leaf [38305,38308,38314,38321,38329,38338,38339,38344,38374,38383,38390,38399])) (.node 38504 (.leaf [38413,38414,38419,38428,38434,38441,38443,38444,38474,38479,38486,38503]) (.leaf [38504,38515,38539,38555,38560,38564,38569,38578,38585,38594,38599,38794]))))) (.node 39824 (.node 39224 (.node 38969 (.node 38879 (.leaf [38795,38800,38804,38809,38815,38830,38833,38834,38839,38840,38849,38876]) (.leaf [38879,38891,38894,38908,38914,38920,38921,38929,38930,38936,38938,38939])) (.node 39089 (.leaf [38969,38999,39005,39011,39014,39035,39041,39058,39059,39074,39080,39086]) (.leaf [39089,39095,39104,39124,39134,39154,39155,39164,39175,39179,39208,39215]))) (.node 39403 (.node 39299 (.leaf [39224,39230,39238,39251,39254,39259,39260,39265,39266,39268,39269,39295]) (.leaf [39299,39305,39310,39320,39328,39340,39341,39380,39386,39394,39400,39401])) (.node 39538 (.leaf [39403,39404,39410,39415,39424,39434,39454,39455,39463,39476,39494,39508]) (.leaf [39538,39539,39545,39566,39569,39574,39584,39596,39599,39790,39794,39800])))) (.node 40199 (.node 39980 (.node 39899 (.leaf [39824,39830,39836,39839,39866,39868,39874,39875,39881,39884,39890,39898]) (.leaf [39899,39910,39913,39914,39929,39950,39955,39958,39959,39971,39974,39979])) (.node 40079 (.leaf [39980,39985,40000,40024,40039,40040,40045,40046,40055,40061,40070,40078]) (.leaf [40079,40084,40094,40129,40130,40135,40138,40150,40154,40166,40189,40195]))) (.node 40534 (.node 40384 (.leaf [40199,40226,40255,40258,40279,40285,40301,40310,40334,40354,40355,40364]) (.leaf [40384,40399,40400,40405,40421,40424,40468,40469,40480,40496,40520,40529])) (.node 40649 (.leaf [40534,40544,40559,40570,40580,40585,40589,40618,40619,40631,40639,40648]) (.leaf [40649,40660,40663,40684,40685,40708,40709,40720,40729,40735,40745,40750])))))))))

set_option maxRecDepth 100000 in
private def t37 : Tree :=
  (.node 23066 (.node 11525 (.node 6014 (.node 3944 (.node 2920 (.node 2756 (.leaf [2405,2464,2495,2516,2531,2594,2639,2699,2704,2711,2714,2744]) (.leaf [2756,2765,2770,2786,2789,2834,2846,2861,2876,2879,2900,2915])) (.node 3095 (.leaf [2920,2945,2954,2959,2996,2999,3011,3029,3065,3080,3086,3089]) (.node 3506 (.leaf [3095,3104,3110,3125,3134,3328,3329,3374,3395,3425,3449,3484]) (.leaf [3506,3569,3599,3629,3656,3689,3761,3821,3839,3860,3914,3929])))) (.node 4904 (.node 4499 (.leaf [3944,3980,4010,4016,4025,4115,4184,4220,4289,4484,4489,4490]) (.leaf [4499,4514,4529,4556,4616,4640,4715,4736,4751,4754,4826,4859])) (.node 5144 (.leaf [4904,4924,4934,4949,4975,5006,5069,5075,5089,5099,5110,5135]) (.node 5639 (.leaf [5144,5171,5225,5231,5234,5279,5516,5519,5555,5576,5606,5609]) (.leaf [5639,5669,5729,5774,5810,5831,5849,5921,5936,5969,5996,6011]))))) (.node 8309 (.node 6971 (.node 6656 (.leaf [6014,6035,6074,6134,6176,6179,6215,6329,6386,6431,6641,6650]) (.leaf [6656,6671,6719,6764,6785,6791,6806,6824,6866,6899,6914,6920])) (.node 7691 (.leaf [6971,6995,7040,7115,7160,7199,7259,7316,7334,7369,7424,7634]) (.node 7978 (.leaf [7691,7709,7715,7724,7739,7745,7784,7805,7889,7901,7945,7961]) (.leaf [7978,7979,7991,8051,8054,8135,8141,8150,8246,8270,8279,8291])))) (.node 10136 (.node 8480 (.leaf [8309,8321,8324,8351,8354,8369,8375,8381,8411,8414,8450,8465]) (.node 9259 (.leaf [8480,8534,8579,8789,8854,8966,9029,9056,9094,9095,9139,9206]) (.leaf [9259,9281,9449,9461,9845,9934,9965,9971,10016,10039,10046,10091]))) (.node 10619 (.leaf [10136,10198,10204,10271,10361,10376,10391,10430,10445,10496,10540,10559]) (.node 11315 (.leaf [10619,10910,10955,10991,11006,11081,11089,11204,11219,11246,11249,11279]) (.leaf [11315,11330,11339,11345,11360,11369,11375,11434,11449,11450,11480,11504])))))) (.node 16430 (.node 13654 (.node 12470 (.node 12104 (.leaf [11525,11549,11570,11654,11705,11909,11954,11975,12005,12014,12044,12095]) (.leaf [12104,12149,12185,12205,12236,12245,12311,12335,12344,12425,12446,12448])) (.node 13085 (.leaf [12470,12589,12590,12596,12611,12614,12745,12769,12824,12845,13064,13076]) (.node 13409 (.leaf [13085,13136,13151,13184,13199,13316,13319,13334,13345,13349,13394,13405]) (.leaf [13409,13424,13439,13466,13475,13514,13529,13556,13586,13595,13630,13649])))) (.node 14681 (.node 14261 (.leaf [13654,13724,13736,13766,13826,14044,14059,14090,14150,14189,14216,14245]) (.leaf [14261,14321,14399,14450,14455,14456,14486,14504,14579,14615,14624,14630])) (.node 15254 (.leaf [14681,14744,14780,14801,14804,14924,14954,14969,14996,15014,15220,15239]) (.node 15694 (.leaf [15254,15299,15364,15419,15440,15449,15479,15506,15530,15584,15626,15674]) (.leaf [15694,15695,15725,15734,15740,15779,15785,15791,15800,15869,15896,15974]))))) (.node 18506 (.node 17444 (.node 16979 (.leaf [16430,16490,16529,16556,16709,16721,16724,16739,16784,16814,16940,16969]) (.leaf [16979,16994,17015,17024,17069,17111,17141,17159,17354,17369,17384,17396])) (.node 17624 (.leaf [17444,17464,17486,17510,17519,17531,17548,17561,17564,17594,17609,17620]) (.node 18041 (.leaf [17624,17654,17684,17714,17729,17789,17885,17894,17915,17945,17975,18014]) (.leaf [18041,18133,18149,18335,18350,18374,18386,18388,18419,18431,18434,18479])))) (.node 21974 (.node 18865 (.leaf [18506,18536,18611,18620,18629,18686,18688,18701,18710,18746,18776,18785]) (.node 21674 (.leaf [18865,18881,18920,19004,19019,19091,19124,19205,19279,19289,19303,19304]) (.leaf [21674,21689,21710,21734,21779,21800,21824,21830,21839,21845,21875,21944]))) (.node 22249 (.leaf [21974,22049,22055,22064,22085,22100,22105,22109,22130,22151,22175,22229]) (.node 22655 (.leaf [22249,22255,22265,22346,22349,22376,22385,22394,22406,22421,22634,22646]) (.leaf [22655,22736,22745,22754,22790,22811,22829,22844,22880,22895,22954,23051]))))))) (.node 31445 (.node 27029 (.node 25150 (.node 23789 (.node 23384 (.leaf [23066,23075,23084,23129,23159,23171,23239,23246,23261,23264,23285,23375]) (.leaf [23384,23399,23414,23456,23459,23471,23480,23486,23495,23525,23561,23585])) (.node 24050 (.leaf [23789,23860,23900,23909,23945,23959,23975,23989,24020,24026,24029,24034]) (.node 24770 (.leaf [24050,24160,24236,24299,24364,24365,24371,24373,24380,24386,24545,24584]) (.leaf [24770,24809,24815,24821,24824,24881,24884,24911,24985,25010,25031,25145])))) (.node 26009 (.node 25571 (.leaf [25150,25211,25226,25295,25310,25355,25361,25466,25475,25505,25550,25565]) (.leaf [25571,25594,25604,25610,25625,25639,25649,25706,25714,25934,25960,25979])) (.node 26234 (.leaf [26009,26015,26024,26030,26050,26069,26165,26180,26209,26210,26224,26231]) (.node 26540 (.leaf [26234,26345,26366,26380,26399,26435,26456,26474,26504,26518,26525,26531]) (.leaf [26540,26549,26594,26615,26624,26660,26666,26696,26705,26945,26954,26969]))))) (.node 29189 (.node 28079 (.node 27500 (.leaf [27029,27044,27080,27089,27094,27119,27161,27164,27224,27259,27296,27430]) (.leaf [27500,27530,27584,27596,27599,27689,27710,27779,27785,27839,27854,27884])) (.node 28430 (.leaf [28079,28109,28169,28199,28214,28235,28240,28279,28316,28361,28379,28409]) (.node 28708 (.leaf [28430,28439,28490,28514,28544,28565,28574,28579,28640,28670,28685,28700]) (.leaf [28708,28760,28784,28814,28844,29074,29099,29111,29135,29150,29159,29174])))) (.node 30479 (.node 29654 (.leaf [29189,29204,29246,29249,29324,29344,29444,29480,29516,29555,29564,29609]) (.node 30299 (.leaf [29654,29660,29675,29759,29810,29909,29939,30014,30029,30244,30254,30265]) (.leaf [30299,30311,30326,30329,30344,30359,30386,30419,30425,30431,30434,30470]))) (.node 30710 (.leaf [30479,30485,30500,30545,30559,30581,30599,30620,30626,30649,30665,30680]) (.node 31004 (.leaf [30710,30716,30740,30761,30764,30793,30830,30914,30926,30929,30959,31001]) (.leaf [31004,31016,31205,31214,31250,31259,31289,31295,31316,31349,31409,31421])))))) (.node 36281 (.node 33776 (.node 32534 (.node 31955 (.leaf [31445,31469,31709,31736,31775,31781,31799,31810,31841,31874,31886,31910]) (.leaf [31955,31991,32000,32009,32030,32069,32105,32150,32165,32405,32480,32504])) (.node 32980 (.leaf [32534,32615,32630,32645,32699,32744,32789,32819,32861,32870,32876,32945]) (.node 33515 (.leaf [32980,33041,33044,33095,33103,33104,33149,33386,33478,33479,33485,33494]) (.leaf [33515,33569,33590,33610,33614,33629,33635,33644,33689,33704,33716,33731])))) (.node 34949 (.node 34094 (.leaf [33776,33779,33799,33814,33820,33854,33889,33934,33950,33959,33989,34049]) (.node 34610 (.leaf [34094,34175,34184,34211,34214,34280,34304,34319,34505,34535,34595,34604]) (.leaf [34610,34631,34679,34706,34715,34724,34745,34760,34769,34784,34805,34934]))) (.node 35534 (.leaf [34949,34955,34979,35000,35081,35110,35210,35240,35261,35270,35309,35504]) (.node 35876 (.leaf [35534,35585,35594,35624,35635,35666,35699,35744,35750,35759,35834,35864]) (.leaf [35876,35906,35999,36029,36080,36155,36179,36194,36230,36245,36260,36269]))))) (.node 38834 (.node 37250 (.node 36779 (.leaf [36281,36290,36320,36329,36404,36410,36425,36460,36464,36650,36689,36700]) (.leaf [36779,36794,36845,36869,36914,36959,36989,37019,37034,37154,37234,37235])) (.node 37720 (.leaf [37250,37256,37309,37319,37355,37394,37430,37439,37454,37640,37679,37685]) (.node 38144 (.leaf [37720,37724,37739,37769,37811,37825,37910,38015,38051,38096,38099,38111]) (.leaf [38144,38174,38249,38275,38309,38444,38579,38591,38609,38801,38804,38815])))) (.node 39839 (.node 39095 (.leaf [38834,38876,38879,38894,38924,38939,38975,39014,39035,39050,39056,39089]) (.node 39394 (.leaf [39095,39134,39164,39179,39224,39230,39245,39269,39305,39311,39371,39380]) (.leaf [39394,39410,39463,39470,39476,39485,39506,39530,39560,39584,39596,39815]))) (.node 40076 (.leaf [39839,39866,39884,39890,39914,39929,39959,39974,40001,40025,40055,40061]) (.node 40616 (.leaf [40076,40219,40226,40295,40325,40331,40364,40370,40400,40466,40535,40559]) (.leaf [40616,40631,40640,40685,40715,40721,40730,40745,40751]))))))))

set_option maxRecDepth 100000 in
private def t38 : Tree :=
  (.leaf [3448,10123,36253,37315,38515])

set_option maxRecDepth 100000 in
private def t39 : Tree :=
  (.leaf [3130,6865,39958])

set_option maxRecDepth 100000 in
private def t40 : Tree :=
  (.leaf [3584,7169,16649])

set_option maxRecDepth 100000 in
private def t41 : Tree :=
  (.node 22258 (.node 10708 (.node 5968 (.node 4168 (.leaf [2695,2704,2788,2839,2875,2965,3109,3445,3619,3823,3943,4150]) (.leaf [4168,4174,4570,4618,4750,4765,4813,4834,4858,4909,4915,5149])) (.node 7645 (.leaf [5968,5989,6178,6640,6808,6925,7189,7225,7249,7255,7330,7384]) (.node 9220 (.leaf [7645,7723,7864,7894,8068,8080,8308,8398,8470,8485,8983,9133]) (.leaf [9220,9259,9349,9754,9760,9793,9928,10063,10330,10390,10699,10705])))) (.node 15820 (.node 12154 (.leaf [10708,11053,11173,11290,11293,11353,11368,11458,11683,11905,12025,12079]) (.node 14290 (.leaf [12154,12283,12358,12559,12643,12733,12859,13228,13414,13624,13714,14254]) (.leaf [14290,14308,14488,14914,14953,15235,15304,15319,15493,15550,15649,15655]))) (.node 17155 (.leaf [15820,16234,16243,16318,16330,16483,16519,16663,16870,17053,17110,17113]) (.node 18994 (.leaf [17155,17389,17443,17533,17545,17680,17854,17965,18013,18424,18829,18868]) (.leaf [18994,19003,19075,19078,19240,19258,19300,21655,21658,21670,21685,22183]))))) (.node 32893 (.node 26059 (.node 24124 (.leaf [22258,22300,22624,22990,23170,23239,23308,23359,23404,23779,23785,23983]) (.node 24889 (.leaf [24124,24130,24223,24280,24283,24313,24370,24388,24415,24484,24769,24775]) (.leaf [24889,25225,25264,25270,25294,25378,25444,25603,25639,25645,25723,26050]))) (.node 27844 (.leaf [26059,26233,26374,26383,26443,26659,26668,26695,27040,27454,27505,27628]) (.node 30910 (.leaf [27844,28249,28273,28405,28660,29260,29698,29743,29914,30415,30628,30739]) (.leaf [30910,30994,31018,31483,31825,31993,32158,32440,32770,32773,32785,32860])))) (.node 37354 (.node 34933 (.leaf [32893,33445,33598,33703,33865,33973,34108,34288,34579,34645,34849,34873]) (.node 36115 (.leaf [34933,34978,35098,35119,35203,35284,35509,35569,35605,35668,35740,35788]) (.leaf [36115,36235,36439,36655,36694,36859,36988,37015,37060,37063,37195,37288]))) (.node 38923 (.leaf [37354,37444,37660,37690,37915,37975,38020,38275,38335,38398,38473,38608]) (.node 40540 (.leaf [38923,39073,39499,39913,39925,39955,40024,40153,40288,40480,40498,40519]) (.leaf [40540,40558]))))))

set_option maxRecDepth 100000 in
private def t42 : Tree :=
  (.node 21679 (.node 11383 (.node 5734 (.leaf [2698,3133,3460,3619,4009,4120,4195,4564,5278,5494,5653,5680]) (.leaf [5734,5935,6259,6265,7258,7360,7723,8350,8479,10528,10624,10924])) (.node 13813 (.leaf [11383,11503,11599,11605,11710,12235,12250,12688,12694,12853,13105,13195]) (.node 16324 (.leaf [13813,13855,14050,14239,14890,15238,15250,15283,15565,15670,15910,16228]) (.leaf [16324,16363,16564,17119,17149,17440,18340,18409,18619,19009,19030,19195])))) (.node 30874 (.node 24463 (.leaf [21679,22219,22810,22984,23239,23305,23449,23878,23884,24163,24244,24328]) (.node 27739 (.leaf [24463,24559,24814,24985,25015,25315,25510,25549,26965,26995,27085,27319]) (.leaf [27739,27850,27853,28255,28813,29323,30214,30550,30565,30595,30715,30850]))) (.node 35794 (.leaf [30874,30883,31204,31885,32149,32794,33040,33529,33553,34909,35140,35638]) (.node 39295 (.leaf [35794,35929,36460,37174,38083,38164,38248,38374,38824,38968,39163,39175]) (.leaf [39295,39334,39583,39979,40450,40528,40555])))))

set_option maxRecDepth 100000 in
private def t43 : Tree :=
  (.node 24209 (.node 11021 (.node 6341 (.leaf [2864,3089,3905,4061,4220,4244,4745,4970,4991,5174,5249,5969]) (.leaf [6341,7145,8039,8324,8456,8489,9305,10139,10331,10370,10430,10949])) (.node 14744 (.leaf [11021,11105,11495,11651,11660,12104,12266,12401,12659,13130,13394,14615]) (.node 18845 (.leaf [14744,14786,14879,14981,15230,15440,15695,16616,16814,17144,17609,18554]) (.leaf [18845,18869,18956,19250,19259,21809,21929,22865,22874,23540,23591,23831])))) (.node 31676 (.node 27860 (.leaf [24209,24374,24536,25151,25319,25355,25535,26504,26594,26690,27545,27824]) (.leaf [27860,29099,29585,29654,29729,29765,29924,30230,30581,30905,31259,31505])) (.node 35165 (.leaf [31676,31739,31814,31901,32165,32786,33629,34289,34505,34844,34934,35135]) (.node 38981 (.leaf [35165,36035,36164,36284,36449,36689,36749,37319,37364,38060,38516,38519]) (.leaf [38981,39200,39860])))))

set_option maxRecDepth 100000 in
private def t44 : Tree :=
  (.node 19129 (.node 10106 (.node 5680 (.node 4100 (.node 3374 (.leaf [2351,2359,2420,2534,2665,2699,2750,2915,2939,3004,3043,3100]) (.leaf [3374,3394,3530,3581,3760,3865,3890,3929,4001,4034,4055,4099])) (.node 4834 (.leaf [4100,4109,4145,4219,4225,4480,4559,4580,4600,4670,4684,4738]) (.leaf [4834,4855,4919,4924,4931,4991,5044,5095,5170,5275,5470,5605]))) (.node 7285 (.node 6269 (.leaf [5680,5794,5810,5815,5906,5959,5965,6034,6124,6134,6160,6236]) (.leaf [6269,6371,6431,6659,6701,6785,6914,6959,6970,7090,7114,7159])) (.node 8024 (.leaf [7285,7288,7379,7405,7408,7661,7709,7753,7780,7796,7859,7990]) (.node 8471 (.leaf [8024,8080,8125,8126,8158,8188,8219,8234,8404,8410,8443,8458]) (.leaf [8471,8905,8951,9101,9118,9133,9265,9536,9829,9850,9970,10090]))))) (.node 14578 (.node 12236 (.node 11449 (.leaf [10106,10225,10340,10361,10420,10663,10675,11240,11264,11290,11365,11368]) (.leaf [11449,11569,11585,11689,11900,11920,11929,11984,12025,12035,12085,12139])) (.node 13229 (.leaf [12236,12343,12395,12400,12439,12500,12574,12640,12760,12770,12865,13129]) (.node 13744 (.leaf [13229,13259,13348,13435,13489,13510,13594,13600,13604,13634,13675,13685]) (.leaf [13744,13759,13829,13855,14090,14125,14231,14323,14350,14374,14425,14569])))) (.node 16234 (.node 15629 (.leaf [14578,14665,14744,14758,14834,14846,14980,14989,15005,15388,15419,15613]) (.leaf [15629,15650,15701,15710,15715,15800,15896,15898,15910,15974,15985,16229])) (.node 16859 (.leaf [16234,16354,16399,16439,16469,16480,16483,16525,16558,16594,16759,16849]) (.node 17870 (.leaf [16859,16904,16993,17050,17120,17345,17395,17426,17489,17729,17810,17815]) (.leaf [17870,18055,18334,18356,18475,18580,18635,18745,18800,18883,18973,19094])))))) (.node 31345 (.node 26374 (.node 22999 (.node 22144 (.leaf [19129,19130,19210,19241,19249,19285,21643,21658,21680,21764,21814,22003]) (.leaf [22144,22151,22250,22316,22415,22435,22439,22634,22675,22865,22909,22955])) (.node 24350 (.leaf [22999,23125,23156,23170,23254,23330,23335,23389,23555,23585,23969,24065]) (.node 25294 (.leaf [24350,24446,24490,24520,24775,24845,24889,24895,24950,24971,25016,25225]) (.leaf [25294,25438,25450,25550,25558,25721,26024,26038,26219,26270,26335,26368])))) (.node 27619 (.node 27179 (.leaf [26374,26380,26426,26594,26623,26639,26665,26720,26924,27041,27079,27154]) (.leaf [27179,27194,27205,27220,27266,27269,27335,27356,27388,27434,27484,27485])) (.node 28570 (.leaf [27619,27658,27689,27746,27760,27791,27853,28169,28181,28361,28444,28475]) (.node 30230 (.leaf [28570,28580,28769,29075,29231,29299,29405,29654,29683,29915,29990,30025]) (.leaf [30230,30320,30455,30524,30566,30568,30748,30905,30950,31258,31280,31339]))))) (.node 36340 (.node 32735 (.node 31840 (.leaf [31345,31375,31390,31414,31445,31510,31631,31660,31736,31744,31825,31834]) (.leaf [31840,31843,31865,31964,31984,32104,32143,32164,32173,32389,32624,32638])) (.node 33884 (.leaf [32735,32879,32930,32939,32974,32975,33070,33149,33155,33404,33493,33859]) (.node 35030 (.leaf [33884,33943,33974,34094,34256,34265,34580,34700,34784,34874,34978,35023]) (.leaf [35030,35204,35218,35533,35639,35665,35750,35789,35863,35869,36155,36208])))) (.node 38969 (.node 37769 (.leaf [36340,36349,36364,36445,36460,36659,36755,36761,36824,37124,37265,37345]) (.leaf [37769,37825,37909,38075,38189,38240,38254,38575,38815,38816,38840,38924])) (.node 39329 (.leaf [38969,38984,39040,39065,39095,39101,39134,39145,39154,39178,39239,39251]) (.node 40079 (.leaf [39329,39404,39430,39454,39460,39475,39494,39820,39824,39869,39920,39959]) (.leaf [40079,40214,40285,40334,40400,40465,40544,40633,40684])))))))

set_option maxRecDepth 100000 in
private def t45 : Tree :=
  (.node 18679 (.node 9289 (.node 5660 (.node 3740 (.leaf [2339,2474,2740,2833,2915,3374,3404,3410,3508,3539,3650,3703]) (.node 4670 (.leaf [3740,3779,3980,4034,4060,4124,4195,4289,4480,4505,4514,4616]) (.leaf [4670,4738,4835,4934,5000,5020,5053,5165,5170,5189,5489,5495]))) (.node 6320 (.leaf [5660,5825,5875,5935,5990,6010,6080,6130,6236,6250,6269,6296]) (.node 7954 (.leaf [6320,6335,6364,6718,6809,6838,6875,6989,7003,7094,7120,7880]) (.leaf [7954,8080,8141,8180,8234,8249,8579,8774,8839,8884,9059,9265])))) (.node 13325 (.node 11240 (.leaf [9289,9364,9434,9889,10039,10586,10714,10915,10919,10924,10954,11215]) (.node 12505 (.leaf [11240,11339,11425,11668,11695,11920,12014,12070,12176,12250,12425,12493]) (.leaf [12505,12514,12539,12568,12730,12734,12851,13078,13105,13108,13174,13304]))) (.node 15805 (.node 14515 (.leaf [13325,13334,13408,13600,14080,14180,14284,14299,14411,14414,14449,14494]) (.leaf [14515,14719,14755,14899,14969,14980,15254,15284,15299,15329,15440,15565])) (.node 17155 (.leaf [15805,15911,15935,15980,16289,16334,16376,16469,16499,16555,16693,17014]) (.leaf [17155,17159,17399,17434,17470,17485,17489,17789,18028,18050,18418,18544]))))) (.node 32413 (.node 25109 (.node 22258 (.leaf [18679,18880,18949,19019,19025,19166,19294,21656,21689,21899,22049,22168]) (.node 23875 (.leaf [22258,22406,22415,22439,22624,22736,22969,23051,23170,23218,23233,23323]) (.leaf [23875,23893,24029,24149,24310,24328,24379,24515,24824,24958,25031,25039]))) (.node 29728 (.node 26635 (.leaf [25109,25634,25960,26039,26291,26335,26366,26420,26429,26501,26503,26563]) (.leaf [26635,26960,26995,27029,27044,27490,27779,28199,28738,28814,29075,29278])) (.node 30749 (.leaf [29728,29968,30214,30260,30295,30329,30340,30341,30500,30524,30665,30740]) (.leaf [30749,30838,30850,31244,31639,31834,31840,31865,31948,32005,32035,32360])))) (.node 35629 (.node 32999 (.leaf [32413,32434,32473,32480,32669,32689,32704,32713,32744,32804,32819,32939]) (.node 34319 (.leaf [32999,33034,33041,33154,33553,33620,33793,34031,34093,34121,34184,34249]) (.leaf [34319,34528,34580,34630,34634,34766,34810,34844,35008,35141,35143,35605]))) (.node 38075 (.node 37333 (.leaf [35629,35639,35669,35840,35878,36169,36655,36671,36823,37093,37124,37195]) (.leaf [37333,37408,37420,37649,37669,37670,37724,37840,37909,37940,37978,38053])) (.node 39869 (.leaf [38075,38225,38314,38383,38426,38924,38984,39145,39199,39239,39416,39868]) (.leaf [39869,39995,40120,40219,40243,40255,40286,40324,40450]))))))

set_option maxRecDepth 100000 in
private def t46 : Tree :=
  (.node 23570 (.node 14210 (.node 6959 (.node 5840 (.leaf [2519,2930,3035,3095,3359,3508,3604,3989,4496,4529,5569,5744]) (.leaf [5840,6059,6065,6104,6146,6260,6269,6320,6401,6719,6794,6884])) (.node 12103 (.leaf [6959,7160,7385,8144,8351,8396,8444,9229,9959,11180,11600,12005]) (.leaf [12103,12119,12209,12395,12536,12670,12724,13184,13484,13655,13799,14054]))) (.node 17639 (.node 15650 (.leaf [14210,14218,14741,14759,14780,14834,14921,14999,15206,15325,15395,15584]) (.leaf [15650,15899,15914,16199,16229,16400,16454,16819,16931,17054,17354,17489])) (.node 19160 (.leaf [17639,17780,17819,18014,18104,18344,18584,18598,18800,18869,19034,19070]) (.leaf [19160,22214,22370,22424,22439,22655,22843,23224,23249,23324,23426,23429])))) (.node 32624 (.node 28214 (.node 26639 (.leaf [23570,23975,24026,24235,24305,24350,24521,25175,25274,25964,26204,26585]) (.leaf [26639,26684,26951,27011,27125,27374,27464,27673,27791,27794,27830,28121])) (.node 30434 (.leaf [28214,28274,28580,28601,28739,29114,29149,29405,29669,29729,29999,30431]) (.leaf [30434,30524,30884,31010,31019,31280,31409,31484,31586,31919,32158,32564]))) (.node 35966 (.node 33854 (.leaf [32624,32690,32720,32909,32981,33116,33385,33479,33520,33524,33658,33805]) (.leaf [33854,34109,34139,34265,34274,34814,35090,35255,35264,35585,35594,35639])) (.node 37280 (.leaf [35966,35999,36089,36119,36280,36455,36755,36815,36854,37009,37019,37124]) (.leaf [37280,37721,37784,37835,37880,37904,38156,38339,38354,38501,40033])))))

set_option maxRecDepth 100000 in
private def t47 : Tree :=
  (.node 25975 (.node 12236 (.node 7205 (.leaf [2531,2666,2864,4558,4901,5249,5579,5669,6724,6959,6965,7025]) (.leaf [7205,7370,8039,8801,8950,10010,10040,10414,10541,10691,11159,11906])) (.node 16229 (.leaf [12236,12268,13229,13235,13319,13439,14255,14480,14810,14834,14878,15860]) (.node 21665 (.leaf [16229,16520,16526,17095,17354,17608,17624,17786,17945,18374,18584,19169]) (.leaf [21665,21754,21929,22094,22424,23129,23456,23980,24205,24485,24529,25715])))) (.node 32699 (.node 29669 (.leaf [25975,26024,26209,26639,26696,26954,27050,28079,28190,28409,29189,29404]) (.leaf [29669,30269,30434,30559,30581,30629,31259,31574,31715,31825,32624,32645])) (.node 36689 (.leaf [32699,33805,33889,34046,34505,34619,34934,35009,35585,35594,36419,36431]) (.node 40076 (.leaf [36689,36776,36785,36914,37019,37220,38504,38585,38804,38966,39070,39530]) (.leaf [40076,40295,40325,40363,40466,40721,40730])))))

set_option maxRecDepth 100000 in
private def t48 : Tree :=
  (.node 25384 (.node 12358 (.leaf [2665,3460,3523,4033,4603,4855,6709,6829,8035,8899,10438,12280]) (.leaf [12358,12478,13564,15739,16309,16429,17959,19270,22204,23095,24364,25210])) (.node 34963 (.leaf [25384,25930,27250,29848,30343,31645,32119,32854,33715,33850,34129,34135]) (.leaf [34963,35008,35020,35134,35203,35593,35788,36763,37174,40333,40450])))

set_option maxRecDepth 100000 in
private def t49 : Tree :=
  (.node 24349 (.node 12433 (.leaf [5185,7723,7945,8323,8530,9289,9859,10489,11530,11950,12085,12328]) (.leaf [12433,12850,14383,15010,16309,18454,21874,22258,23233,23284,23800,23905])) (.node 34543 (.leaf [24349,24385,24565,25213,25354,25369,26665,27085,27703,33844,33955,34189]) (.leaf [34543,34963,35035,36454,37009,37318,39088,40255])))

set_option maxRecDepth 100000 in
private def t50 : Tree :=
  (.node 28738 (.leaf [3895,5875,10120,10714,10963,11704,12499,14080,17485,22735,26443,27343]) (.leaf [28738,31339]))

set_option maxRecDepth 100000 in
private def t51 : Tree :=
  (.node 27379 (.leaf [6430,7024,9379,11704,12235,13429,15670,17014,18538,23248,24193,26965]) (.leaf [27379,29965,30358,30400,30649,31219,31513,33040,39955]))

set_option maxRecDepth 100000 in
private def t52 : Tree :=
  (.node 29189 (.leaf [3434,5021,6869,7205,13439,14480,17624,21671,21680,22640,22880,26024]) (.leaf [29189,35255]))

set_option maxRecDepth 100000 in
private def t53 : Tree :=
  (.node 25319 (.leaf [4730,5174,7085,10049,11405,11621,12659,14549,16331,17939,21809,25136]) (.leaf [25319,27491,29264,31976,34115,34601,35285,38024,38330]))

set_option maxRecDepth 100000 in
private def t54 : Tree :=
  (.node 17728 (.leaf [2681,3928,4228,7609,7903,10714,13714,14179,14449,14966,15860,16933]) (.node 36229 (.leaf [17728,21634,22084,27191,27589,27770,31243,32083,32695,33965,35239,35660]) (.leaf [36229,36289,38434])))

set_option maxRecDepth 100000 in
private def t55 : Tree :=
  (.node 36920 (.leaf [2936,3340,6410,7205,12836,16571,16985,25685,27611,33020,33986,35246]) (.leaf [36920,37400,37804,40699]))

set_option maxRecDepth 100000 in
private def t56 : Tree :=
  (.node 22294 (.node 10534 (.node 5564 (.node 3130 (.leaf [2335,2374,2380,2465,2600,2714,2744,2804,2845,2915,2939,3080]) (.node 4189 (.leaf [3130,3341,3350,3679,3763,3866,3914,4034,4150,4154,4165,4169]) (.leaf [4189,4250,4558,4564,4663,4679,4814,4904,5009,5075,5171,5485]))) (.node 7634 (.leaf [5564,5713,5905,5999,6155,6625,6629,6865,6881,6949,7361,7630]) (.node 8894 (.leaf [7634,7739,7754,7829,7991,8233,8300,8389,8474,8488,8578,8786]) (.leaf [8894,9070,9394,9403,9793,9799,9836,10106,10129,10250,10349,10454])))) (.node 15479 (.node 12311 (.leaf [10534,11129,11245,11360,11495,11579,11660,11669,11900,11939,12164,12169]) (.node 14179 (.leaf [12311,12329,12401,12538,12700,12820,13064,13250,13405,13465,13844,14140]) (.leaf [14179,14249,14381,14515,14666,14744,14759,14885,15199,15236,15335,15395]))) (.node 17846 (.node 16558 (.leaf [15479,15559,15569,15580,15739,15824,15868,16199,16235,16273,16369,16460]) (.leaf [16558,16654,16690,16759,16781,17114,17119,17360,17365,17384,17759,17845])) (.node 21674 (.leaf [17846,17890,18014,18124,18343,18514,18553,18554,18695,18719,19123,19280]) (.leaf [21674,21746,21776,21800,21884,21911,22004,22076,22108,22226,22241,22249]))))) (.node 32066 (.node 26683 (.node 23396 (.leaf [22294,22339,22385,22406,22634,22736,22768,22799,23066,23195,23231,23294]) (.node 24449 (.leaf [23396,23413,23561,23879,23981,24020,24044,24215,24244,24319,24350,24415]) (.leaf [24449,24475,24550,24569,24881,25469,25480,25481,25484,25639,26144,26594]))) (.node 30025 (.node 27620 (.leaf [26683,26684,26726,26920,26938,27026,27089,27259,27419,27484,27514,27544]) (.leaf [27620,27785,28165,28184,28439,28664,28826,29500,29654,29684,29905,29938])) (.node 31325 (.leaf [30025,30224,30253,30265,30335,30454,30500,30665,30725,30830,30995,31319]) (.leaf [31325,31340,31345,31400,31405,31450,31490,31775,31870,31873,31985,32029])))) (.node 36289 (.node 33116 (.leaf [32066,32150,32564,32623,32660,32810,32824,32936,33019,33070,33094,33104]) (.node 35501 (.leaf [33116,33403,33449,33490,33718,34229,34721,34751,34880,34964,35045,35248]) (.leaf [35501,35665,35773,35800,35824,35833,35863,35875,35939,36064,36089,36194]))) (.node 39134 (.node 37730 (.leaf [36289,36320,36343,36359,36679,36704,36830,37159,37258,37274,37319,37678]) (.leaf [37730,37745,37774,37828,38044,38113,38179,38339,38464,38474,38831,39059])) (.node 40330 (.leaf [39134,39200,39250,39334,39370,39433,39470,39509,39806,39824,39830,40120]) (.leaf [40330,40354,40420,40610,40619,40646,40649,40664,40709,40738]))))))

set_option maxRecDepth 100000 in
private def t57 : Tree :=
  (.node 21845 (.node 12005 (.node 7169 (.leaf [2360,2516,2855,3584,3689,4760,5144,5555,5570,6815,7040,7046]) (.leaf [7169,7310,8570,9010,9011,9919,9959,9974,11126,11165,11681,11909])) (.node 15665 (.leaf [12005,12110,12515,12599,12635,13229,13499,14084,14144,14149,14375,15418]) (.leaf [15665,15956,16241,16355,16385,16649,16946,17156,17455,17534,18059,18134]))) (.node 29840 (.node 26054 (.leaf [21845,23135,23549,23945,23984,24026,24491,24875,25115,25274,25364,25684]) (.leaf [26054,26264,26294,27214,27446,27881,28289,28334,28585,29144,29350,29434])) (.node 34586 (.leaf [29840,30575,30740,31394,31571,32069,32369,32891,32951,34010,34310,34544]) (.node 39146 (.leaf [34586,35000,36074,36104,36206,36325,36329,37400,38414,38429,38870,39065]) (.leaf [39146,39290,39545,39815,40406,40490,40496])))))

set_option maxRecDepth 100000 in
private def t58 : Tree :=
  (.leaf [10693,13738,14323,34813,36940])

set_option maxRecDepth 100000 in
private def t59 : Tree :=
  (.leaf [7135,18874,40258])

set_option maxRecDepth 100000 in
private def t60 : Tree :=
  (.node 29599 (.leaf [2953,3508,10420,16480,16600,18115,21688,23335,25543,25708,26380,28168]) (.leaf [29599,30484,31894,31948,35698,39304]))

set_option maxRecDepth 100000 in
private def t61 : Tree :=
  (.leaf [15254,26945])

set_option maxRecDepth 100000 in
private def t62 : Tree :=
  (.leaf [6268,8443,13504,15235,25345,30730,36394])

set_option maxRecDepth 100000 in
private def t63 : Tree :=
  (.leaf [29915,34964,36704])

set_option maxRecDepth 100000 in
private def t64 : Tree :=
  (.node 24889 (.node 11126 (.leaf [2803,4084,4189,4586,4969,5173,5473,5555,5875,5936,8240,10430]) (.node 15539 (.leaf [11126,11368,12328,12589,13145,13274,13439,13769,13811,14080,14593,15209]) (.leaf [15539,15643,16496,17485,17624,18364,18514,18944,19018,19109,22265,23816]))) (.node 30389 (.leaf [24889,25030,25369,26024,26120,26189,26501,27014,27688,28859,29189,29849]) (.node 36749 (.leaf [30389,30655,31316,31706,32729,33389,33620,34048,34931,34955,36229,36680]) (.leaf [36749,37394,37775,38015,38323,38884,39238,39538,40138,40460,40661,40700]))))

set_option maxRecDepth 100000 in
private def t65 : Tree :=
  (.node 26531 (.node 13769 (.leaf [2765,3761,5110,5548,7691,8105,9049,9461,11275,11410,11575,13511]) (.leaf [13769,15539,16391,16660,17486,21919,21979,23171,23945,24850,25970,26189])) (.node 36979 (.leaf [26531,27190,27460,27790,29743,31496,31555,31955,33389,33635,34309,36035]) (.node 40424 (.leaf [36979,37858,38939,39056,39104,39269,39434,39599,39815,39929,40094,40259]) (.leaf [40424,40589]))))

set_option maxRecDepth 100000 in
private def t66 : Tree :=
  (.node 23525 (.leaf [2855,6311,8036,10661,12580,13439,14726,17624,17674,18011,18580,23426]) (.node 40655 (.leaf [23525,25700,26024,26660,26960,27529,29189,31010,31219,34219,36179,37394]) (.leaf [40655,40736])))

set_option maxRecDepth 100000 in
private def t67 : Tree :=
  (.node 37694 (.leaf [5504,9350,10625,17774,18116,21974,22799,23369,28109,28355,30989,34799]) (.leaf [37694,40316,40445]))

set_option maxRecDepth 100000 in
private def t68 : Tree :=
  (.leaf [8455,17023,24358,24778,30229,36673])

set_option maxRecDepth 100000 in
private def t69 : Tree :=
  (.leaf [5515,9454,13525,15694,21838,23563])

set_option maxRecDepth 100000 in
private def t70 : Tree :=
  (.leaf [11410,16660,27460,32983,34624])

set_option maxRecDepth 100000 in
private def t71 : Tree :=
  (.leaf [7849,18043])

set_option maxRecDepth 100000 in
private def t72 : Tree :=
  (.leaf [5504,11174,21974,23915])

set_option maxRecDepth 100000 in
private def t73 : Tree :=
  (.leaf [33950])

set_option maxRecDepth 100000 in
private def t74 : Tree :=
  (.leaf [10585,11405,29629,34180])

set_option maxRecDepth 100000 in
private def t75 : Tree :=
  (.node 22679 (.node 11915 (.node 6434 (.node 4288 (.node 3343 (.node 2803 (.node 2605 (.node 2470 (.leaf [2351,2375,2380,2384,2404,2411,2420,2434,2435,2443,2455,2458]) (.leaf [2470,2474,2500,2504,2510,2516,2525,2531,2539,2540,2599,2600])) (.node 2684 (.leaf [2605,2606,2609,2615,2623,2660,2665,2666,2668,2669,2674,2675]) (.leaf [2684,2690,2696,2699,2705,2714,2735,2764,2771,2774,2779,2785]))) (.node 3005 (.node 2915 (.leaf [2803,2804,2825,2855,2860,2863,2870,2875,2878,2899,2905,2908]) (.leaf [2915,2924,2929,2935,2939,2950,2965,2968,2969,2998,2999,3004])) (.node 3110 (.leaf [3005,3013,3014,3029,3035,3044,3065,3074,3088,3089,3101,3109]) (.leaf [3110,3119,3124,3130,3131,3133,3319,3325,3326,3329,3334,3335])))) (.node 3794 (.node 3583 (.node 3433 (.leaf [3343,3358,3359,3373,3395,3400,3404,3410,3418,3425,3430,3431]) (.leaf [3433,3439,3440,3446,3464,3484,3485,3490,3559,3566,3575,3581])) (.node 3680 (.leaf [3583,3596,3598,3604,3625,3628,3629,3658,3664,3665,3671,3674]) (.leaf [3680,3685,3700,3701,3724,3733,3734,3754,3761,3775,3778,3779]))) (.node 4030 (.node 3920 (.leaf [3794,3815,3820,3821,3824,3835,3845,3850,3860,3869,3890,3919]) (.leaf [3920,3944,3949,3950,3959,3980,3985,4009,4010,4015,4018,4024])) (.node 4168 (.leaf [4030,4034,4054,4055,4060,4070,4106,4115,4123,4124,4145,4150]) (.leaf [4168,4180,4183,4190,4199,4220,4235,4243,4244,4250,4270,4273]))))) (.node 5269 (.node 4849 (.node 4646 (.node 4565 (.leaf [4288,4289,4474,4489,4490,4495,4496,4513,4519,4520,4555,4559]) (.leaf [4565,4579,4580,4585,4588,4589,4595,4600,4604,4610,4615,4619])) (.node 4751 (.leaf [4646,4649,4655,4664,4678,4679,4684,4685,4693,4730,4736,4739]) (.leaf [4751,4765,4768,4769,4775,4804,4811,4814,4825,4834,4841,4844]))) (.node 5105 (.node 5000 (.leaf [4849,4859,4879,4901,4903,4909,4918,4945,4970,4975,4985,4999]) (.leaf [5000,5008,5015,5020,5024,5044,5065,5075,5080,5084,5095,5104])) (.node 5189 (.leaf [5105,5110,5111,5114,5150,5156,5173,5174,5179,5180,5185,5188]) (.leaf [5189,5225,5233,5234,5239,5240,5246,5248,5255,5260,5263,5264])))) (.node 5935 (.node 5660 (.node 5546 (.leaf [5269,5278,5464,5465,5470,5479,5480,5486,5504,5509,5519,5540]) (.leaf [5546,5549,5555,5576,5590,5591,5605,5629,5630,5636,5645,5651])) (.node 5773 (.leaf [5660,5666,5668,5674,5675,5729,5740,5741,5749,5759,5764,5770]) (.leaf [5773,5800,5801,5803,5810,5833,5846,5869,5875,5885,5891,5921]))) (.node 6223 (.node 6065 (.leaf [5935,5938,5969,5975,6004,6010,6035,6040,6043,6055,6056,6058]) (.leaf [6065,6074,6085,6089,6095,6101,6133,6140,6148,6155,6209,6215])) (.node 6344 (.leaf [6223,6230,6244,6253,6260,6295,6298,6305,6310,6311,6313,6329]) (.leaf [6344,6364,6373,6374,6388,6389,6395,6401,6410,6419,6424,6425])))))) (.node 8905 (.node 7783 (.node 7079 (.node 6809 (.node 6719 (.leaf [6434,6620,6626,6629,6640,6655,6659,6665,6670,6673,6674,6710]) (.leaf [6719,6725,6734,6745,6749,6754,6755,6764,6791,6794,6806,6808])) (.node 6929 (.leaf [6809,6824,6830,6836,6859,6860,6865,6866,6884,6889,6890,6896]) (.leaf [6929,6949,6950,6955,6959,6964,6988,7001,7003,7060,7063,7069]))) (.node 7364 (.node 7205 (.leaf [7079,7094,7114,7120,7130,7138,7153,7159,7160,7165,7168,7195]) (.leaf [7205,7235,7259,7280,7286,7288,7289,7310,7319,7330,7354,7361])) (.node 7649 (.leaf [7364,7378,7391,7399,7400,7408,7610,7618,7631,7633,7639,7646]) (.leaf [7649,7655,7685,7693,7694,7709,7735,7739,7744,7753,7754,7774])))) (.node 8291 (.node 8023 (.node 7900 (.leaf [7783,7796,7804,7811,7814,7850,7856,7871,7879,7880,7888,7889]) (.leaf [7900,7904,7918,7919,7939,7948,7955,7963,7969,7985,7994,8020])) (.node 8128 (.leaf [8023,8024,8030,8036,8038,8044,8065,8066,8084,8119,8120,8125]) (.leaf [8128,8150,8156,8195,8203,8234,8240,8246,8249,8270,8279,8290]))) (.node 8510 (.node 8381 (.leaf [8291,8293,8294,8299,8300,8305,8309,8314,8324,8360,8369,8375]) (.leaf [8381,8384,8398,8399,8405,8444,8456,8465,8485,8488,8489,8509])) (.node 8771 (.leaf [8510,8518,8525,8540,8548,8554,8563,8564,8570,8578,8579,8764]) (.leaf [8771,8789,8800,8803,8810,8815,8840,8849,8854,8863,8875,8876]))))) (.node 10345 (.node 9553 (.node 9199 (.node 9049 (.leaf [8905,8906,8930,8945,8950,8954,8974,9005,9013,9028,9034,9041]) (.leaf [9049,9073,9074,9094,9115,9119,9145,9146,9148,9176,9178,9191])) (.node 9379 (.leaf [9199,9200,9209,9239,9265,9290,9298,9335,9341,9350,9356,9371]) (.leaf [9379,9385,9395,9400,9430,9461,9463,9469,9475,9478,9521,9544]))) (.node 10024 (.node 9881 (.leaf [9553,9554,9778,9779,9793,9800,9808,9809,9836,9838,9865,9880]) (.leaf [9881,9920,9926,9929,9941,9944,9949,9956,9959,9965,9970,9971])) (.node 10129 (.leaf [10024,10039,10045,10048,10054,10055,10084,10093,10094,10106,10108,10124]) (.leaf [10129,10135,10159,10165,10183,10226,10249,10250,10271,10280,10286,10288])))) (.node 11150 (.node 10670 (.node 10465 (.leaf [10345,10348,10355,10375,10376,10390,10391,10421,10423,10435,10453,10459]) (.leaf [10465,10525,10528,10550,10555,10558,10601,10603,10604,10609,10624,10663])) (.node 11023 (.leaf [10670,10699,10700,10708,10715,10909,10919,10925,10930,10949,10955,10994]) (.leaf [11023,11024,11029,11030,11035,11039,11050,11080,11090,11110,11111,11126]))) (.node 11405 (.node 11290 (.leaf [11150,11165,11174,11239,11248,11255,11260,11264,11269,11270,11284,11285]) (.leaf [11290,11293,11324,11330,11344,11345,11354,11360,11366,11381,11383,11384])) (.node 11515 (.leaf [11405,11410,11419,11420,11435,11441,11450,11455,11459,11479,11503,11510]) (.node 11609 (.leaf [11515,11518,11519,11525,11530,11531,11533,11579,11584,11585,11600,11605]) (.leaf [11609,11624,11645,11669,11689,11696,11704,11710,11711,11900,11908,11909])))))))) (.node 15973 (.node 13850 (.node 13070 (.node 12430 (.node 12206 (.node 12095 (.leaf [11915,11923,11938,11939,11950,11974,11975,11990,11999,12029,12040,12080]) (.leaf [12095,12103,12104,12109,12115,12118,12140,12149,12155,12163,12170,12190])) (.node 12355 (.leaf [12206,12235,12244,12245,12250,12253,12268,12274,12280,12311,12326,12343]) (.leaf [12355,12359,12364,12370,12373,12374,12394,12395,12404,12410,12415,12424]))) (.node 12658 (.node 12500 (.leaf [12430,12433,12439,12440,12445,12469,12470,12475,12478,12485,12490,12491]) (.leaf [12500,12530,12538,12559,12575,12583,12589,12590,12598,12635,12641,12649])) (.node 12755 (.leaf [12658,12674,12680,12703,12725,12730,12733,12734,12740,12745,12748,12749]) (.leaf [12755,12760,12763,12779,12799,12800,12806,12838,12839,12850,13060,13069])))) (.node 13519 (.node 13301 (.node 13183 (.leaf [13070,13078,13084,13099,13105,13109,13159,13160,13165,13166,13174,13180]) (.leaf [13183,13190,13195,13196,13199,13220,13229,13244,13256,13259,13271,13295])) (.node 13435 (.leaf [13301,13303,13316,13319,13339,13340,13348,13349,13391,13414,13415,13429]) (.leaf [13435,13438,13459,13460,13468,13469,13481,13489,13496,13499,13510,13514]))) (.node 13675 (.node 13594 (.leaf [13519,13520,13528,13529,13555,13556,13559,13564,13571,13580,13585,13589]) (.leaf [13594,13595,13603,13624,13630,13633,13646,13648,13649,13655,13660,13664])) (.node 13766 (.leaf [13675,13685,13693,13720,13724,13729,13736,13738,13739,13745,13753,13759]) (.leaf [13766,13768,13769,13790,13804,13810,13820,13829,13834,13835,13843,13844]))))) (.node 14969 (.node 14501 (.node 14231 (.node 14084 (.leaf [13850,13856,13858,13859,14044,14054,14059,14065,14068,14075,14080,14083]) (.leaf [14084,14089,14099,14120,14125,14126,14129,14164,14174,14179,14189,14224])) (.node 14344 (.leaf [14231,14233,14254,14264,14291,14300,14308,14323,14324,14329,14330,14339]) (.leaf [14344,14351,14354,14374,14389,14396,14398,14404,14429,14465,14474,14500]))) (.node 14759 (.node 14615 (.leaf [14501,14510,14515,14518,14545,14549,14569,14578,14584,14590,14591,14594]) (.leaf [14615,14645,14653,14665,14674,14675,14680,14684,14704,14710,14741,14749])) (.node 14890 (.leaf [14759,14779,14780,14801,14804,14810,14825,14833,14839,14849,14878,14879]) (.leaf [14890,14891,14893,14900,14906,14909,14914,14944,14951,14959,14966,14968])))) (.node 15545 (.node 15325 (.node 15236 (.leaf [14969,14974,14975,14999,15004,15010,15013,15014,15199,15200,15205,15209]) (.leaf [15236,15238,15239,15245,15275,15280,15289,15296,15299,15311,15313,15319])) (.node 15439 (.leaf [15325,15329,15335,15340,15341,15343,15374,15389,15401,15409,15410,15419]) (.leaf [15439,15440,15464,15470,15478,15479,15485,15490,15500,15509,15539,15544]))) (.node 15785 (.node 15655 (.leaf [15545,15550,15559,15568,15569,15574,15584,15614,15629,15634,15635,15644]) (.leaf [15655,15656,15659,15674,15700,15715,15716,15725,15739,15745,15775,15779])) (.node 15875 (.leaf [15785,15793,15800,15809,15814,15815,15823,15829,15830,15835,15839,15869]) (.leaf [15875,15881,15883,15889,15898,15899,15905,15914,15941,15959,15964,15965])))))) (.node 18116 (.node 17090 (.node 16684 (.node 16370 (.node 16265 (.leaf [15973,15979,15980,15988,16004,16189,16190,16199,16220,16225,16229,16264]) (.leaf [16265,16273,16280,16304,16309,16310,16318,16324,16334,16354,16361,16363])) (.node 16543 (.leaf [16370,16400,16406,16450,16460,16474,16489,16490,16496,16499,16519,16534]) (.leaf [16543,16564,16565,16594,16600,16610,16624,16625,16631,16645,16646,16654]))) (.node 16828 (.node 16760 (.leaf [16684,16685,16694,16699,16705,16715,16721,16724,16729,16730,16735,16739]) (.leaf [16760,16766,16769,16775,16781,16789,16790,16799,16810,16814,16820,16826])) (.node 16970 (.leaf [16828,16858,16859,16873,16880,16894,16900,16924,16930,16949,16955,16961]) (.leaf [16970,17014,17023,17029,17030,17036,17038,17045,17054,17059,17060,17089])))) (.node 17689 (.node 17450 (.node 17351 (.leaf [17090,17096,17105,17111,17120,17134,17135,17143,17144,17159,17345,17350]) (.leaf [17351,17354,17360,17366,17384,17389,17390,17420,17425,17435,17440,17444])) (.node 17545 (.leaf [17450,17456,17464,17474,17485,17510,17516,17519,17525,17533,17534,17540]) (.leaf [17545,17546,17554,17563,17591,17594,17615,17621,17650,17654,17681,17684]))) (.node 17915 (.node 17788 (.leaf [17689,17690,17696,17710,17711,17714,17719,17729,17750,17756,17774,17780]) (.leaf [17788,17794,17795,17809,17810,17845,17849,17854,17860,17861,17863,17869])) (.node 18026 (.leaf [17915,17920,17930,17936,17950,17960,17965,17974,17975,17980,17984,18011]) (.leaf [18026,18041,18044,18059,18079,18086,18088,18089,18094,18095,18101,18104]))))) (.node 19099 (.node 18641 (.node 18506 (.node 18386 (.leaf [18116,18118,18119,18130,18139,18140,18149,18340,18341,18344,18356,18374]) (.leaf [18386,18388,18425,18433,18446,18448,18449,18460,18469,18470,18479,18500])) (.node 18553 (.leaf [18506,18508,18520,18521,18523,18529,18530,18536,18539,18545,18550,18551]) (.leaf [18553,18583,18595,18596,18605,18611,18613,18614,18619,18628,18634,18635]))) (.node 18860 (.node 18769 (.leaf [18641,18671,18679,18685,18688,18689,18703,18709,18745,18748,18754,18755]) (.leaf [18769,18779,18791,18799,18809,18830,18835,18836,18839,18844,18845,18854])) (.node 18974 (.leaf [18860,18865,18866,18875,18880,18883,18905,18914,18920,18941,18964,18971]) (.leaf [18974,19000,19001,19015,19024,19025,19034,19069,19075,19079,19085,19094])))) (.node 21919 (.node 19304 (.node 19214 (.leaf [19099,19108,19124,19129,19130,19138,19181,19183,19190,19198,19199,19205]) (.leaf [19214,19234,19241,19250,19256,19259,19273,19279,19286,19288,19289,19300])) (.node 21778 (.leaf [19304,21634,21635,21640,21644,21655,21665,21688,21709,21734,21740,21760]) (.leaf [21778,21800,21809,21824,21839,21854,21874,21875,21880,21881,21896,21899]))) (.node 22175 (.node 22069 (.leaf [21919,21920,21926,21940,21974,21986,21994,22009,22010,22040,22061,22064]) (.leaf [22069,22070,22079,22084,22085,22090,22145,22151,22159,22160,22166,22168])) (.node 22309 (.leaf [22175,22181,22183,22204,22205,22220,22234,22240,22256,22270,22294,22300]) (.node 22421 (.leaf [22309,22316,22324,22325,22331,22339,22349,22369,22370,22408,22409,22414]) (.leaf [22421,22429,22435,22624,22633,22634,22654,22655,22660,22663,22664,22678]))))))))) (.node 31994 (.node 27125 (.node 24958 (.node 23789 (.node 23224 (.node 22925 (.node 22811 (.leaf [22679,22699,22700,22709,22715,22736,22744,22745,22759,22765,22768,22795]) (.leaf [22811,22826,22841,22843,22844,22870,22889,22894,22903,22909,22916,22919])) (.node 23080 (.leaf [22925,22930,22934,22954,22969,22994,22999,23008,23045,23054,23069,23075]) (.leaf [23080,23089,23096,23120,23126,23134,23140,23156,23159,23164,23174,23195]))) (.node 23456 (.node 23339 (.leaf [23224,23240,23245,23248,23249,23290,23300,23309,23315,23323,23329,23330]) (.leaf [23339,23365,23380,23381,23389,23399,23404,23414,23420,23425,23426,23449])) (.node 23531 (.leaf [23456,23459,23464,23465,23470,23471,23479,23486,23489,23500,23504,23525]) (.leaf [23531,23540,23549,23564,23569,23570,23578,23590,23593,23594,23779,23785])))) (.node 24275 (.node 23975 (.node 23876 (.leaf [23789,23795,23809,23810,23815,23825,23834,23854,23860,23861,23864,23870]) (.leaf [23876,23884,23885,23899,23905,23909,23920,23921,23923,23924,23945,23966])) (.node 24139 (.leaf [23975,23981,23983,23999,24034,24044,24065,24109,24115,24124,24125,24134]) (.leaf [24139,24140,24149,24155,24194,24209,24214,24215,24221,24224,24235,24253]))) (.node 24514 (.node 24355 (.leaf [24275,24280,24284,24289,24290,24295,24296,24313,24319,24328,24349,24350]) (.leaf [24355,24356,24370,24374,24385,24410,24440,24449,24461,24469,24491,24494])) (.node 24851 (.leaf [24514,24520,24544,24545,24565,24575,24769,24775,24785,24794,24814,24850]) (.leaf [24851,24854,24866,24881,24890,24904,24910,24913,24914,24934,24943,24956]))))) (.node 26024 (.node 25399 (.node 25204 (.node 25069 (.leaf [24958,24965,24985,24986,24988,25015,25016,25033,25040,25048,25055,25061]) (.leaf [25069,25070,25105,25106,25115,25130,25150,25174,25181,25184,25189,25195])) (.node 25295 (.leaf [25204,25205,25211,25225,25226,25229,25234,25265,25270,25274,25280,25294]) (.leaf [25295,25309,25315,25339,25340,25349,25355,25361,25370,25376,25378,25390]))) (.node 25631 (.node 25513 (.leaf [25399,25400,25430,25438,25445,25460,25474,25475,25483,25484,25504,25505]) (.leaf [25513,25519,25528,25534,25559,25565,25570,25594,25603,25609,25616,25624])) (.node 25730 (.leaf [25631,25634,25639,25648,25670,25675,25679,25685,25705,25720,25724,25729]) (.leaf [25730,25930,25934,25939,25945,25955,25975,25976,25978,25979,26000,26023])))) (.node 26474 (.node 26224 (.node 26099 (.leaf [26024,26029,26030,26039,26044,26045,26051,26054,26060,26066,26069,26090]) (.leaf [26099,26111,26114,26141,26144,26165,26174,26180,26189,26200,26204,26219])) (.node 26369 (.leaf [26224,26225,26234,26264,26270,26279,26285,26293,26309,26336,26354,26360]) (.leaf [26369,26383,26395,26396,26399,26425,26441,26444,26459,26464,26465,26473]))) (.node 26924 (.node 26630 (.leaf [26474,26495,26500,26504,26519,26525,26534,26545,26584,26585,26615,26624]) (.leaf [26630,26639,26675,26681,26684,26704,26725,26726,26728,26729,26915,26921])) (.node 27020 (.leaf [26924,26930,26944,26945,26954,26969,26989,26998,26999,27005,27014,27019]) (.leaf [27020,27026,27040,27044,27058,27089,27095,27101,27109,27110,27116,27119])))))) (.node 29750 (.node 28265 (.node 27590 (.node 27389 (.node 27254 (.leaf [27125,27131,27133,27154,27155,27176,27193,27199,27206,27209,27220,27223]) (.leaf [27254,27259,27260,27283,27298,27325,27349,27364,27371,27379,27385,27388])) (.node 27515 (.leaf [27389,27416,27418,27419,27424,27430,27455,27464,27485,27491,27493,27509]) (.leaf [27515,27521,27535,27536,27539,27545,27550,27554,27580,27581,27583,27584]))) (.node 27845 (.node 27740 (.leaf [27590,27595,27598,27599,27604,27605,27665,27674,27688,27704,27719,27739]) (.leaf [27740,27749,27755,27770,27779,27784,27785,27794,27815,27821,27823,27830])) (.node 28115 (.leaf [27845,27851,27859,27866,27868,27884,28070,28079,28091,28093,28100,28109]) (.leaf [28115,28144,28145,28169,28175,28195,28235,28241,28243,28244,28256,28259])))) (.node 29084 (.node 28564 (.node 28409 (.leaf [28265,28274,28310,28331,28334,28340,28349,28355,28364,28369,28379,28405]) (.leaf [28409,28414,28415,28430,28474,28475,28481,28490,28520,28529,28535,28544])) (.node 28769 (.leaf [28564,28588,28610,28616,28649,28676,28685,28694,28709,28739,28751,28766]) (.leaf [28769,28784,28820,28829,28841,28844,28849,28865,28873,29060,29080,29081]))) (.node 29369 (.node 29201 (.leaf [29084,29090,29113,29144,29150,29155,29156,29165,29170,29174,29180,29194]) (.leaf [29201,29204,29240,29255,29264,29269,29300,29345,29353,29359,29360,29366])) (.node 29564 (.leaf [29369,29390,29405,29471,29474,29480,29489,29509,29515,29531,29555,29560]) (.leaf [29564,29584,29585,29630,29635,29645,29665,29675,29684,29690,29720,29735]))))) (.node 30853 (.node 30431 (.node 30010 (.node 29894 (.leaf [29750,29758,29801,29804,29831,29834,29840,29849,29855,29860,29864,29891]) (.leaf [29894,29900,29915,29924,29930,29939,29960,29966,29981,29984,29990,29999])) (.node 30314 (.leaf [30010,30020,30029,30214,30230,30235,30238,30245,30250,30254,30289,30290]) (.leaf [30314,30319,30320,30325,30344,30349,30355,30379,30380,30394,30401,30425]))) (.node 30680 (.node 30565 (.leaf [30431,30455,30479,30485,30499,30509,30520,30544,30550,30551,30554,30560]) (.leaf [30565,30569,30581,30596,30598,30626,30644,30655,30656,30659,30665,30679])) (.node 30791 (.leaf [30680,30686,30710,30715,30716,30719,30725,30739,30749,30760,30763,30784]) (.leaf [30791,30793,30799,30800,30808,30823,30829,30835,30838,30839,30845,30850])))) (.node 31460 (.node 31244 (.node 30964 (.leaf [30853,30874,30875,30884,30895,30896,30898,30905,30929,30956,30958,30959]) (.leaf [30964,30965,30974,30986,30994,31003,31004,31009,31010,31214,31228,31235])) (.node 31325 (.leaf [31244,31249,31250,31256,31288,31289,31294,31301,31304,31309,31310,31319]) (.leaf [31325,31330,31334,31370,31376,31384,31385,31390,31406,31415,31445,31451]))) (.node 31675 (.node 31565 (.leaf [31460,31466,31468,31475,31483,31495,31499,31504,31510,31541,31555,31556]) (.leaf [31565,31574,31579,31580,31585,31589,31624,31625,31631,31639,31648,31660])) (.node 31754 (.leaf [31675,31676,31679,31700,31705,31715,31720,31730,31736,31738,31739,31745]) (.node 31873 (.leaf [31754,31775,31781,31783,31790,31799,31805,31810,31825,31844,31864,31865]) (.leaf [31873,31874,31879,31895,31904,31915,31918,31919,31940,31964,31969,31991])))))))) (.node 36725 (.node 34579 (.node 33161 (.node 32564 (.node 32159 (.node 32060 (.leaf [31994,32000,32008,32029,32030,32035,32036,32039,32044,32045,32050,32053]) (.leaf [32060,32069,32074,32105,32113,32126,32129,32134,32135,32141,32144,32158])) (.node 32470 (.leaf [32159,32164,32173,32174,32396,32399,32410,32414,32441,32444,32459,32465]) (.leaf [32470,32471,32480,32489,32495,32500,32504,32524,32534,32546,32555,32561]))) (.node 32816 (.node 32704 (.leaf [32564,32576,32599,32605,32609,32624,32629,32636,32659,32660,32669,32699]) (.leaf [32704,32713,32719,32726,32729,32743,32744,32770,32788,32789,32804,32810])) (.node 32989 (.leaf [32816,32825,32831,32854,32860,32875,32878,32890,32893,32900,32935,32968]) (.leaf [32989,32999,33029,33055,33059,33073,33074,33101,33104,33131,33133,33145])))) (.node 33875 (.node 33614 (.node 33521 (.leaf [33161,33164,33389,33404,33425,33434,33440,33449,33464,33469,33479,33494]) (.leaf [33521,33524,33536,33551,33554,33559,33560,33590,33595,33599,33610,33611])) (.node 33715 (.leaf [33614,33629,33641,33644,33656,33658,33679,33688,33700,33703,33704,33710]) (.leaf [33715,33718,33731,33754,33776,33790,33793,33815,33820,33824,33845,33854]))) (.node 34153 (.node 34060 (.leaf [33875,33890,33899,33920,33935,33956,33970,33985,34015,34018,34049,34055]) (.leaf [34060,34064,34084,34085,34100,34109,34115,34120,34130,34136,34145,34150])) (.node 34294 (.leaf [34153,34154,34181,34183,34184,34220,34226,34258,34264,34273,34274,34280]) (.leaf [34294,34295,34319,34505,34520,34525,34528,34534,34541,34543,34544,34556]))))) (.node 35576 (.node 34964 (.node 34799 (.node 34640 (.leaf [34579,34580,34585,34589,34594,34595,34610,34615,34618,34619,34625,34634]) (.leaf [34640,34646,34649,34709,34724,34745,34769,34775,34781,34784,34790,34796])) (.node 34874 (.leaf [34799,34804,34813,34843,34844,34849,34850,34855,34856,34865,34871,34873]) (.leaf [34874,34879,34886,34888,34889,34909,34925,34940,34945,34949,34955,34963]))) (.node 35195 (.node 35099 (.leaf [34964,34969,35000,35009,35030,35035,35044,35050,35053,35075,35081,35090]) (.leaf [35099,35105,35111,35125,35128,35135,35144,35173,35174,35179,35188,35189])) (.node 35300 (.leaf [35195,35201,35204,35209,35210,35219,35261,35264,35269,35276,35285,35293]) (.leaf [35300,35309,35494,35503,35509,35510,35515,35533,35534,35548,35549,35570])))) (.node 36029 (.node 35773 (.node 35669 (.leaf [35576,35578,35585,35593,35599,35629,35636,35638,35659,35660,35666,35668]) (.leaf [35669,35674,35683,35689,35696,35714,35740,35743,35744,35756,35765,35771])) (.node 35906 (.leaf [35773,35779,35785,35789,35803,35825,35848,35849,35870,35878,35879,35905]) (.leaf [35906,35908,35914,35923,35930,35950,35953,35965,35968,35990,36020,36025]))) (.node 36199 (.node 36130 (.leaf [36029,36034,36040,36041,36044,36070,36080,36086,36095,36116,36118,36119]) (.leaf [36130,36131,36133,36134,36155,36160,36164,36178,36185,36190,36193,36194])) (.node 36359 (.leaf [36199,36236,36254,36260,36274,36295,36298,36299,36329,36334,36343,36350]) (.node 36449 (.leaf [36359,36371,36374,36394,36395,36404,36410,36418,36424,36425,36433,36440]) (.leaf [36449,36464,36650,36655,36658,36659,36665,36685,36694,36700,36704,36724]))))))) (.node 38584 (.node 37774 (.node 37183 (.node 36959 (.node 36824 (.leaf [36725,36730,36740,36746,36748,36749,36760,36775,36779,36790,36815,36820]) (.leaf [36824,36845,36854,36860,36866,36889,36899,36914,36920,36934,36935,36949])) (.node 37055 (.leaf [36959,36979,36986,36988,36989,36994,36995,37001,37010,37016,37030,37034]) (.leaf [37055,37060,37079,37085,37093,37105,37106,37115,37144,37150,37159,37180]))) (.node 37406 (.node 37280 (.leaf [37183,37189,37195,37219,37229,37240,37244,37250,37264,37270,37271,37279]) (.leaf [37280,37285,37288,37319,37333,37334,37346,37348,37349,37354,37390,37391])) (.node 37679 (.leaf [37406,37415,37420,37429,37444,37445,37454,37639,37645,37649,37660,37669]) (.leaf [37679,37685,37693,37694,37714,37721,37739,37751,37753,37760,37765,37769])))) (.node 38218 (.node 37949 (.node 37841 (.leaf [37774,37780,37783,37805,37810,37813,37814,37825,37826,37829,37835,37840]) (.leaf [37841,37844,37850,37879,37888,37910,37925,37930,37931,37933,37940,37945])) (.node 38104 (.leaf [37949,37969,37978,37991,37999,38000,38009,38014,38020,38044,38095,38098]) (.leaf [38104,38110,38111,38135,38140,38150,38165,38173,38185,38188,38189,38209]))) (.node 38399 (.node 38309 (.leaf [38218,38234,38240,38245,38249,38254,38255,38260,38269,38275,38300,38305]) (.leaf [38309,38320,38324,38329,38330,38344,38345,38350,38351,38354,38380,38390])) (.node 38480 (.leaf [38399,38404,38413,38419,38428,38435,38440,38443,38444,38471,38474,38479]) (.leaf [38480,38485,38488,38494,38516,38519,38540,38555,38560,38564,38570,38579]))))) (.node 39785 (.node 39209 (.node 38920 (.node 38831 (.leaf [38584,38591,38593,38594,38608,38609,38800,38818,38819,38824,38825,38830]) (.leaf [38831,38834,38839,38849,38885,38893,38894,38899,38905,38908,38909,38915])) (.node 39050 (.leaf [38920,38923,38924,38939,38969,38984,38996,38998,39005,39011,39035,39049]) (.leaf [39050,39089,39104,39133,39145,39148,39155,39175,39179,39199,39200,39208]))) (.node 39389 (.node 39295 (.leaf [39209,39214,39221,39224,39236,39239,39245,39250,39254,39259,39269,39289]) (.leaf [39295,39304,39310,39311,39313,39319,39325,39326,39329,39340,39344,39364])) (.node 39484 (.leaf [39389,39409,39410,39418,39419,39431,39433,39434,39455,39464,39469,39476]) (.leaf [39484,39494,39499,39506,39559,39568,39569,39575,39581,39583,39595,39599])))) (.node 40229 (.node 39989 (.node 39914 (.leaf [39785,39790,39793,39799,39809,39830,39839,39865,39868,39869,39875,39896]) (.leaf [39914,39919,39920,39928,39929,39949,39950,39959,39965,39973,39979,39986])) (.node 40094 (.leaf [39989,40001,40004,40024,40025,40031,40033,40040,40049,40076,40078,40085]) (.leaf [40094,40114,40120,40123,40129,40144,40165,40169,40198,40204,40214,40225]))) (.node 40454 (.node 40330 (.leaf [40229,40244,40255,40280,40285,40289,40301,40304,40315,40319,40324,40325]) (.leaf [40330,40354,40363,40370,40376,40379,40385,40393,40405,40424,40444,40445])) (.node 40556 (.leaf [40454,40474,40475,40480,40481,40483,40484,40495,40519,40520,40529,40543]) (.node 40753 (.leaf [40556,40589,40609,40619,40624,40648,40649,40664,40700,40709,40735,40739]) (.leaf [40753]))))))))))

set_option maxRecDepth 100000 in
private def t76 : Tree :=
  (.node 24551 (.node 12764 (.node 6824 (.node 4175 (.node 2999 (.node 2684 (.leaf [2368,2429,2435,2474,2540,2579,2600,2606,2615,2636,2639,2674]) (.leaf [2684,2699,2765,2771,2804,2834,2876,2879,2906,2950,2969,2989])) (.node 3584 (.leaf [2999,3011,3026,3044,3110,3329,3335,3365,3449,3490,3530,3575]) (.node 3824 (.leaf [3584,3605,3610,3620,3665,3680,3704,3731,3740,3761,3769,3815]) (.leaf [3824,3836,3911,3914,3920,3950,3989,4031,4076,4114,4124,4154])))) (.node 5081 (.node 4610 (.leaf [4175,4184,4199,4220,4229,4250,4484,4490,4511,4514,4529,4604]) (.leaf [4610,4721,4739,4754,4759,4775,4814,4834,4859,4949,4970,5000])) (.node 5729 (.leaf [5081,5105,5111,5189,5231,5240,5279,5509,5564,5594,5609,5726]) (.node 6224 (.leaf [5729,5765,5870,5939,5981,5996,6004,6035,6059,6064,6065,6095]) (.leaf [6224,6296,6299,6311,6334,6416,6419,6620,6659,6703,6719,6815]))))) (.node 10619 (.node 7916 (.node 7315 (.leaf [6824,6889,6899,6911,7004,7085,7094,7145,7166,7169,7190,7256]) (.leaf [7315,7361,7391,7406,7424,7610,7754,7784,7805,7814,7829,7856])) (.node 8531 (.leaf [7916,7979,8069,8144,8180,8195,8309,8381,8399,8459,8474,8516]) (.node 9185 (.leaf [8531,8534,8564,8810,8864,8929,8954,8984,9014,9116,9176,9179]) (.leaf [9185,9224,9395,9854,9898,9941,9956,10064,10166,10280,10346,10541])))) (.node 11624 (.node 11090 (.leaf [10619,10684,10909,10919,10991,11005,11006,11008,11024,11045,11054,11075]) (.node 11369 (.leaf [11090,11105,11129,11165,11180,11195,11249,11270,11279,11330,11339,11354]) (.leaf [11369,11375,11381,11405,11411,11435,11459,11510,11525,11540,11546,11570]))) (.node 12020 (.leaf [11624,11654,11660,11675,11705,11711,11900,11915,11930,11939,11944,11945]) (.node 12371 (.leaf [12020,12029,12044,12080,12086,12110,12140,12146,12235,12260,12266,12326]) (.leaf [12371,12439,12440,12485,12530,12590,12635,12680,12689,12704,12731,12755])))))) (.node 17360 (.node 14831 (.node 13670 (.node 13295 (.leaf [12764,12770,12830,12839,13063,13079,13085,13139,13199,13229,13244,13264]) (.leaf [13295,13340,13385,13394,13424,13429,13439,13460,13469,13526,13550,13645])) (.node 14084 (.leaf [13670,13694,13721,13724,13760,13766,13805,13811,13826,13829,14054,14075]) (.node 14405 (.leaf [14084,14150,14189,14231,14261,14284,14285,14309,14330,14350,14351,14384]) (.leaf [14405,14429,14495,14540,14585,14615,14645,14680,14744,14756,14795,14815])))) (.node 15944 (.node 15305 (.leaf [14831,14849,14870,14915,14945,14950,14954,14975,15200,15208,15245,15296]) (.node 15629 (.leaf [15305,15329,15401,15410,15455,15485,15509,15544,15566,15575,15584,15610]) (.leaf [15629,15695,15734,15745,15770,15791,15824,15835,15860,15866,15895,15935]))) (.node 16430 (.leaf [15944,15950,15959,15965,16204,16235,16310,16319,16334,16354,16364,16385]) (.node 16820 (.leaf [16430,16445,16474,16489,16541,16564,16570,16649,16694,16699,16720,16784]) (.leaf [16820,16880,16925,16994,17060,17065,17069,17095,17114,17129,17150,17345]))))) (.node 21734 (.node 17849 (.node 17606 (.leaf [17360,17375,17444,17459,17465,17473,17474,17489,17516,17555,17561,17564]) (.leaf [17606,17609,17615,17624,17684,17714,17749,17765,17774,17780,17819,17846])) (.node 18380 (.leaf [17849,17930,17945,17951,18004,18014,18035,18104,18125,18149,18365,18374]) (.node 18829 (.leaf [18380,18479,18515,18530,18539,18545,18554,18581,18590,18641,18784,18800]) (.leaf [18829,18854,18860,18875,18920,18929,18965,19010,19070,19094,19295,21635])))) (.node 23066 (.node 22019 (.leaf [21734,21764,21779,21821,21830,21851,21890,21896,21899,21919,21944,22004]) (.node 22399 (.leaf [22019,22084,22106,22109,22151,22211,22256,22259,22274,22301,22334,22376]) (.leaf [22399,22625,22655,22664,22730,22754,22879,22910,22925,22961,23039,23051]))) (.node 23504 (.leaf [23066,23150,23156,23159,23285,23290,23291,23315,23324,23336,23360,23495]) (.node 24044 (.leaf [23504,23525,23576,23825,23834,23855,23885,23894,23905,23909,23981,24041]) (.leaf [24044,24055,24071,24085,24149,24251,24290,24380,24455,24476,24485,24530]))))))) (.node 32414 (.node 28424 (.node 26381 (.node 25379 (.node 24950 (.leaf [24551,24569,24809,24815,24821,24824,24854,24866,24869,24884,24911,24941]) (.leaf [24950,25055,25061,25106,25136,25196,25211,25229,25265,25286,25340,25376])) (.node 25676 (.leaf [25379,25409,25436,25454,25460,25481,25511,25520,25559,25571,25604,25625]) (.node 26120 (.leaf [25676,25679,25694,25721,25934,25955,25969,25976,25978,26024,26039,26060]) (.leaf [26120,26170,26180,26201,26210,26216,26219,26264,26306,26330,26369,26375])))) (.node 27326 (.node 26729 (.leaf [26381,26399,26440,26501,26519,26555,26594,26606,26621,26630,26638,26675]) (.leaf [26729,26924,26951,26954,26999,27034,27100,27101,27170,27185,27190,27224])) (.node 27596 (.leaf [27326,27350,27386,27446,27449,27484,27485,27500,27521,27535,27545,27550]) (.node 28094 (.leaf [27596,27620,27665,27694,27695,27748,27755,27835,27836,27845,27854,28079]) (.leaf [28094,28109,28154,28175,28214,28274,28316,28331,28334,28379,28409,28414]))))) (.node 30229 (.node 29246 (.node 28745 (.leaf [28424,28496,28520,28544,28571,28586,28595,28619,28655,28676,28685,28736]) (.leaf [28745,28751,28769,28805,29081,29090,29099,29150,29159,29165,29189,29240])) (.node 29534 (.leaf [29246,29261,29270,29306,29320,29345,29351,29390,29426,29495,29501,29525]) (.node 29804 (.leaf [29534,29555,29564,29569,29585,29630,29635,29654,29660,29690,29699,29759]) (.leaf [29804,29809,29846,29891,29900,29906,29921,29930,29966,30011,30020,30224])))) (.node 31250 (.node 30470 (.leaf [30229,30230,30290,30299,30311,30313,30314,30350,30359,30389,30419,30424]) (.node 30800 (.leaf [30470,30485,30554,30569,30575,30599,30626,30650,30659,30665,30674,30740]) (.leaf [30800,30824,30830,30853,30875,30884,30905,30929,30965,31214,31235,31244]))) (.node 31514 (.leaf [31250,31259,31279,31280,31295,31310,31349,31415,31424,31445,31475,31484]) (.node 31874 (.leaf [31514,31586,31631,31649,31706,31720,31736,31739,31751,31790,31814,31865]) (.leaf [31874,31880,32009,32044,32059,32075,32129,32135,32141,32398,32405,32413])))))) (.node 37124 (.node 34691 (.node 33395 (.node 32699 (.leaf [32414,32444,32450,32489,32504,32525,32531,32539,32600,32636,32669,32690]) (.leaf [32699,32771,32804,32816,32894,32906,32960,32990,33071,33095,33131,33146])) (.node 33701 (.leaf [33395,33404,33470,33475,33479,33521,33554,33559,33620,33649,33656,33680]) (.node 34205 (.leaf [33701,33718,33724,33794,33920,33989,34010,34019,34031,34034,34064,34130]) (.leaf [34205,34229,34249,34304,34505,34529,34559,34589,34604,34610,34633,34634])))) (.node 36119 (.node 35015 (.leaf [34691,34700,34709,34721,34769,34844,34870,34910,34934,34976,34979,35000]) (.node 35519 (.leaf [35015,35030,35090,35096,35111,35120,35129,35140,35195,35291,35309,35504]) (.leaf [35519,35639,35660,35711,35786,35789,35876,35906,35915,35930,36011,36089]))) (.node 36658 (.leaf [36119,36134,36155,36164,36200,36245,36284,36320,36335,36356,36359,36440]) (.node 36791 (.leaf [36658,36659,36664,36665,36680,36689,36701,36725,36749,36770,36776,36785]) (.leaf [36791,36794,36859,36860,36934,36941,36959,37016,37034,37064,37085,37099]))))) (.node 38908 (.node 37885 (.node 37400 (.leaf [37124,37151,37160,37175,37190,37235,37241,37250,37310,37364,37391,37394]) (.leaf [37400,37649,37679,37694,37715,37730,37739,37784,37834,37835,37850,37859])) (.node 38189 (.leaf [37885,37901,37925,37930,37931,37939,38009,38059,38095,38155,38156,38180]) (.node 38474 (.leaf [38189,38225,38254,38270,38339,38354,38375,38396,38411,38444,38464,38465]) (.leaf [38474,38494,38495,38554,38801,38804,38819,38825,38834,38894,38899,38900])))) (.node 39929 (.node 39164 (.leaf [38908,38909,38939,38959,38990,38999,39014,39035,39101,39104,39124,39134]) (.node 39464 (.leaf [39164,39206,39209,39230,39245,39269,39386,39410,39416,39418,39425,39431]) (.leaf [39464,39476,39530,39554,39584,39599,39794,39824,39866,39874,39884,39920]))) (.node 40409 (.leaf [39929,39974,39980,39995,40085,40121,40226,40324,40363,40364,40385,40408]) (.node 40664 (.leaf [40409,40451,40466,40484,40499,40559,40564,40589,40619,40631,40639,40649]) (.leaf [40664,40685,40709,40739,40745,40751]))))))))

set_option maxRecDepth 100000 in
private def t77 : Tree :=
  (.node 24205 (.node 11533 (.node 7630 (.node 4153 (.leaf [2458,2578,2923,2953,3013,3325,3445,3493,3529,3664,3898,4075]) (.node 5800 (.leaf [4153,4588,4594,4669,4765,4924,4945,5020,5113,5503,5593,5773]) (.leaf [5800,5929,6199,6298,6790,6913,6928,6970,7138,7228,7300,7309]))) (.node 9220 (.leaf [7630,7654,7798,8065,8188,8218,8233,8314,8410,8443,8458,8548]) (.node 10618 (.leaf [9220,9520,9544,9805,9835,10033,10063,10333,10375,10453,10600,10603]) (.leaf [10618,10663,10918,10924,10963,10993,11029,11275,11320,11365,11413,11425])))) (.node 15895 (.node 12523 (.leaf [11533,11599,11614,11713,11950,12010,12013,12019,12085,12373,12433,12508]) (.node 13678 (.leaf [12523,12538,12688,12808,12838,13189,13195,13315,13390,13429,13465,13558]) (.leaf [13678,13690,13714,14338,14344,14389,14614,14734,15208,15253,15565,15604]))) (.node 19273 (.node 17749 (.leaf [15895,16000,16198,16474,16483,16564,16570,16765,17038,17095,17158,17470]) (.leaf [17749,17755,17848,17944,18004,18388,18523,18553,18919,19024,19099,19243])) (.node 22909 (.leaf [19273,21643,21664,21874,21919,22000,22105,22144,22324,22330,22378,22420]) (.leaf [22909,22918,22933,23029,23080,23245,23290,23293,23389,23554,23578,24040]))))) (.node 32155 (.node 27628 (.node 25675 (.leaf [24205,24250,24295,24304,24319,24469,24535,24550,24850,24895,25105,25549]) (.node 26629 (.leaf [25675,25678,25975,26038,26113,26350,26383,26395,26503,26518,26548,26605]) (.leaf [26629,26665,26674,26719,27100,27115,27283,27289,27490,27538,27574,27595]))) (.node 29278 (.leaf [27628,27664,27718,27775,27853,27883,28273,28324,28453,28525,28810,29098]) (.node 30895 (.leaf [29278,29323,29368,29473,29593,29719,29818,29893,29998,30460,30565,30889]) (.leaf [30895,30955,31000,31255,31315,31333,31405,31513,31573,31723,31984,32083])))) (.node 35293 (.node 33049 (.leaf [32155,32164,32365,32413,32473,32488,32635,32668,32689,32734,32830,32998]) (.node 34303 (.leaf [33049,33349,33358,33475,33613,33679,33754,33859,34009,34174,34189,34210]) (.leaf [34303,34315,34528,34549,34840,34864,34939,35008,35185,35215,35245,35284]))) (.node 38575 (.node 37228 (.leaf [35293,35545,35635,35770,35860,35998,36184,36199,36334,36700,36820,36988]) (.leaf [37228,37330,37429,37444,37765,37810,37813,38185,38389,38398,38404,38473])) (.node 40534 (.leaf [38575,38968,38983,39100,39229,39415,39454,39499,39865,40084,40225,40234]) (.leaf [40534,40648,40663]))))))

set_option maxRecDepth 100000 in
private def t78 : Tree :=
  (.node 22105 (.node 9874 (.node 5053 (.leaf [2800,2830,3133,3430,3529,3610,3655,3730,3820,4495,4720,4945]) (.node 8200 (.leaf [5053,5605,5659,7225,7243,7318,7393,7753,7825,7909,7945,8125]) (.leaf [8200,8515,8800,8905,9034,9190,9259,9379,9424,9430,9568,9805]))) (.node 15649 (.node 11530 (.leaf [9874,9994,10135,10189,10300,10414,10444,10915,10945,11113,11290,11518]) (.leaf [11530,11575,12013,12529,12643,13243,13630,13828,14239,14254,15244,15274])) (.node 17020 (.leaf [15649,15709,15913,16333,16405,16429,16549,16645,16654,16780,16825,16894]) (.leaf [17020,17479,18145,18385,18925,19129,21670,21745,21754,21769,21970,22093])))) (.node 27790 (.node 23173 (.leaf [22105,22150,22240,22315,22318,22333,22429,22765,22819,22864,22999,23095]) (.node 24973 (.leaf [23173,23248,23338,23398,23500,23503,23809,23905,24115,24394,24478,24775]) (.leaf [24973,25048,25069,25129,25444,26068,26260,26470,26530,27079,27289,27535]))) (.node 36739 (.node 33148 (.leaf [27790,28078,28339,28480,28768,30574,30619,30988,31018,31444,32164,32815]) (.leaf [33148,33370,33589,34558,35143,35188,35203,35305,35620,35779,35788,36073])) (.node 40624 (.leaf [36739,36748,37078,37363,37744,37804,38224,38329,38413,39313,40120,40285]) (.leaf [40624])))))

set_option maxRecDepth 100000 in
private def t79 : Tree :=
  (.node 16331 (.node 7775 (.node 5609 (.leaf [2504,2669,3014,3329,3581,3845,4079,4571,4670,4829,4844,5009]) (.leaf [5609,5960,6134,6674,6704,6719,6824,6950,7085,7319,7415,7649])) (.node 11165 (.leaf [7775,7784,7871,8150,8159,8210,8435,8510,9554,10061,10355,10940]) (.node 14054 (.leaf [11165,11219,11360,11999,12101,12329,12434,12440,12500,12695,13229,13604]) (.leaf [14054,14255,15284,15290,15335,15395,15464,15554,15584,15734,15959,16226])))) (.node 28769 (.node 18905 (.leaf [16331,16445,16481,16484,16760,16790,16859,17051,17474,17786,18104,18710]) (.node 25016 (.leaf [18905,21644,21719,21986,22109,22799,22841,23561,23816,23999,24491,24584]) (.leaf [25016,25034,25061,25400,25406,25970,26015,27131,27179,27830,28190,28274]))) (.node 32714 (.leaf [28769,29519,30290,30359,30455,30884,31451,31640,31781,31790,32150,32534]) (.node 36260 (.leaf [32714,32969,33536,33596,33779,33884,33935,35090,35681,35756,36095,36230]) (.leaf [36260,37826,38165,38210,39470,39986,40280,40685])))))

set_option maxRecDepth 100000 in
private def t80 : Tree :=
  (.node 21944 (.node 11600 (.node 7229 (.node 3899 (.node 3011 (.leaf [2336,2444,2450,2546,2579,2585,2605,2624,2680,2705,2785,3005]) (.leaf [3011,3086,3131,3134,3341,3464,3485,3515,3614,3686,3730,3820])) (.node 4580 (.leaf [3899,3944,3979,4085,4093,4115,4160,4165,4220,4495,4555,4559]) (.node 5755 (.leaf [4580,4841,5000,5020,5066,5174,5234,5261,5279,5479,5485,5704]) (.leaf [5755,5800,5845,5899,6058,6074,6625,6674,6734,6929,7061,7138])))) (.node 8545 (.node 8014 (.leaf [7229,7304,7331,7394,7750,7774,7799,7805,7889,7939,7945,7993]) (.leaf [8014,8074,8114,8230,8293,8345,8410,8414,8440,8456,8510,8540])) (.node 9874 (.leaf [8545,8560,8815,8870,8890,8893,9034,9290,9355,9454,9455,9544]) (.node 10985 (.leaf [9874,10000,10045,10064,10085,10099,10135,10255,10420,10468,10945,10964]) (.leaf [10985,11029,11050,11120,11173,11264,11285,11320,11420,11435,11479,11576]))))) (.node 15620 (.node 13169 (.node 12604 (.leaf [11600,11650,11660,11914,12043,12149,12205,12244,12274,12326,12349,12425]) (.leaf [12604,12605,12614,12643,12664,12703,12704,12800,13054,13061,13078,13094])) (.node 13769 (.leaf [13169,13184,13220,13258,13465,13514,13559,13630,13736,13738,13739,13753]) (.node 14810 (.leaf [13769,13826,14185,14240,14330,14389,14404,14456,14680,14705,14714,14788]) (.leaf [14810,14831,14839,14869,14900,15244,15290,15329,15469,15529,15539,15614])))) (.node 17450 (.node 16549 (.leaf [15620,15635,15649,15659,15695,15779,15868,16220,16243,16394,16405,16525]) (.leaf [16549,16600,16654,16706,16780,16858,16865,16888,17036,17096,17350,17381])) (.node 18373 (.leaf [17450,17510,17600,17681,17684,17876,17890,17950,17959,17975,18020,18116]) (.node 19024 (.leaf [18373,18385,18388,18389,18470,18505,18634,18671,18740,18790,18860,18941]) (.leaf [19024,19025,19100,21635,21640,21689,21718,21746,21809,21839,21845,21911])))))) (.node 31249 (.node 26005 (.node 23383 (.node 22736 (.leaf [21944,22076,22093,22150,22166,22241,22255,22330,22406,22420,22436,22706]) (.leaf [22736,22765,22820,22969,23005,23066,23074,23089,23119,23231,23293,23335])) (.node 24160 (.leaf [23383,23396,23414,23548,23561,23563,23578,23789,23795,23920,24125,24140]) (.node 25144 (.leaf [24160,24253,24290,24365,24385,24484,24566,24790,24853,24955,25031,25048]) (.leaf [25144,25189,25273,25391,25409,25430,25444,25474,25616,25700,25714,25979])))) (.node 27881 (.node 26630 (.leaf [26005,26165,26174,26189,26210,26260,26285,26308,26426,26525,26530,26548]) (.leaf [26630,26936,26998,27043,27115,27244,27430,27448,27598,27686,27740,27748])) (.node 29174 (.leaf [27881,28094,28100,28258,28355,28483,28490,28499,28661,28676,28700,28766]) (.node 30515 (.leaf [29174,29225,29570,29591,29636,29840,29849,29899,30224,30250,30335,30500]) (.leaf [30515,30574,30650,30665,30830,30929,30995,31016,31210,31214,31220,31229]))))) (.node 36905 (.node 33464 (.node 31723 (.leaf [31249,31288,31325,31349,31370,31405,31490,31549,31565,31639,31676,31708]) (.leaf [31723,31985,32045,32150,32500,32765,32830,32833,33140,33364,33389,33431])) (.node 34919 (.leaf [33464,33704,33716,33814,34018,34310,34528,34600,34685,34769,34796,34805]) (.node 35546 (.leaf [34919,34940,34955,34963,34979,35135,35143,35188,35216,35285,35539,35545]) (.leaf [35546,35585,35600,35788,35834,35899,36005,36245,36739,36748,36764,36794])))) (.node 38819 (.node 37685 (.leaf [36905,36956,37063,37070,37115,37324,37346,37361,37444,37646,37654,37679]) (.leaf [37685,37714,38014,38089,38111,38141,38210,38434,38509,38540,38548,38815])) (.node 39479 (.leaf [38819,38834,38839,38849,38909,38969,39044,39089,39103,39224,39230,39254]) (.node 40475 (.leaf [39479,39494,39569,39839,39866,39899,39910,39949,39970,40144,40408,40420]) (.leaf [40475,40529,40558,40745,40751])))))))

set_option maxRecDepth 100000 in
private def t81 : Tree :=
  (.node 23201 (.node 12674 (.node 6419 (.node 4855 (.node 3494 (.leaf [2350,2351,2353,2369,2405,2609,2704,2830,3103,3131,3359,3419]) (.leaf [3494,3614,3979,3986,4120,4184,4199,4250,4484,4550,4595,4760])) (.node 5909 (.leaf [4855,4910,4990,5114,5134,5219,5264,5590,5726,5815,5885,5905]) (.leaf [5909,5920,5965,5999,6035,6040,6059,6095,6314,6344,6394,6410]))) (.node 8410 (.node 7318 (.leaf [6419,6694,6745,6791,6839,6971,7069,7070,7090,7249,7258,7289]) (.leaf [7318,7364,7619,7715,7810,7879,8080,8104,8114,8350,8360,8390])) (.node 10420 (.leaf [8410,8509,8554,8564,8785,8984,9265,9340,9775,9944,10214,10300]) (.node 11659 (.leaf [10420,10445,10604,11015,11030,11089,11119,11215,11261,11279,11351,11359]) (.leaf [11659,11681,12071,12085,12086,12119,12164,12206,12304,12319,12374,12415]))))) (.node 16529 (.node 14189 (.node 13229 (.leaf [12674,12730,12731,12740,12770,12829,12836,12838,12839,12854,13054,13175]) (.leaf [13229,13319,13390,13391,13439,13510,13529,13736,14125,14140,14141,14170])) (.node 15341 (.leaf [14189,14293,14350,14410,14425,14620,14669,14734,14759,14831,14879,15214]) (.leaf [15341,15371,15395,15404,15580,15739,15865,15883,16199,16204,16394,16474]))) (.node 17965 (.node 17395 (.leaf [16529,16655,16663,16736,16738,16796,16855,16889,17050,17119,17365,17374]) (.leaf [17395,17455,17470,17615,17624,17654,17680,17855,17860,17878,17924,17930])) (.node 19124 (.leaf [17965,18014,18115,18149,18335,18380,18641,18674,18703,18965,19009,19030]) (.node 22210 (.leaf [19124,19138,19199,19204,19259,19286,21656,21806,21854,21914,22045,22084]) (.leaf [22210,22259,22264,22274,22675,22795,22834,22871,22934,23036,23150,23170])))))) (.node 32074 (.node 26954 (.node 25225 (.node 23864 (.leaf [23201,23239,23294,23305,23324,23335,23389,23458,23464,23504,23534,23549]) (.leaf [23864,24205,24238,24329,24448,24469,24568,24580,24869,24895,25060,25183])) (.node 26024 (.leaf [25225,25349,25558,25594,25615,25679,25708,25714,25721,25975,26008,26014]) (.leaf [26024,26069,26128,26165,26261,26285,26399,26630,26665,26684,26920,26953]))) (.node 29930 (.node 28511 (.leaf [26954,26990,27208,27274,27299,27325,27454,27499,27544,27629,27821,28379]) (.leaf [28511,28669,28784,28835,29189,29204,29339,29569,29684,29690,29894,29924])) (.node 30821 (.leaf [29930,30245,30341,30355,30394,30460,30515,30670,30715,30746,30763,30815]) (.node 31424 (.leaf [30821,30844,30884,30904,31304,31315,31324,31334,31345,31376,31406,31420]) (.leaf [31424,31489,31514,31570,31700,31714,31805,31844,31970,31984,32035,32069]))))) (.node 37255 (.node 34556 (.node 32995 (.leaf [32074,32129,32144,32159,32504,32554,32563,32564,32638,32699,32734,32954]) (.leaf [32995,32998,33116,33119,33944,34015,34150,34189,34280,34511,34549,34555])) (.node 35990 (.leaf [34556,34579,34601,34811,34874,34889,35083,35186,35660,35704,35780,35876]) (.node 36374 (.leaf [35990,36013,36089,36133,36134,36205,36229,36299,36319,36329,36359,36370]) (.leaf [36374,36449,36655,36659,36685,36749,36851,36890,36941,37060,37195,37235])))) (.node 38564 (.node 37994 (.leaf [37255,37420,37454,37660,37690,37775,37783,37840,37939,37946,37970,37975]) (.leaf [37994,38014,38021,38230,38254,38275,38339,38444,38474,38519,38539,38560])) (.node 39403 (.leaf [38564,38804,38849,38885,39044,39145,39176,39254,39260,39335,39370,39385]) (.node 40528 (.leaf [39403,39415,39430,39479,39794,39899,39926,40000,40289,40360,40405,40465]) (.leaf [40528,40555,40744])))))))

set_option maxRecDepth 100000 in
private def t82 : Tree :=
  (.node 21935 (.node 11165 (.node 5594 (.leaf [2954,3329,3701,4109,4124,4145,4165,4640,4829,4976,5276,5593]) (.node 7910 (.leaf [5594,6134,6160,6415,6674,6761,6764,6824,7160,7415,7619,7850]) (.leaf [7910,8219,8249,8444,8471,9545,10130,10511,10514,10585,10940,11084]))) (.node 14540 (.leaf [11165,11606,12071,12439,12695,12731,12805,13085,13295,13859,14144,14261]) (.node 17396 (.leaf [14540,14915,15245,15404,15674,15959,16190,16439,16499,16618,17020,17054]) (.leaf [17396,17474,17549,17714,18134,18701,18770,18875,18935,21719,21770,21919])))) (.node 31211 (.node 25570 (.leaf [21935,22019,22070,22391,23096,23399,23546,23561,23905,24470,24479,25406]) (.node 28160 (.leaf [25570,26234,26294,26390,26621,26666,27275,27371,27500,27629,27815,28079]) (.leaf [28160,28289,28414,28565,29069,29810,29864,30314,30410,30845,30986,31004]))) (.node 35861 (.node 33119 (.leaf [31211,31550,31829,31904,31961,32060,32150,32369,32525,32534,32630,32900]) (.leaf [33119,33494,34274,34300,34589,34724,34790,35174,35195,35276,35501,35620])) (.node 40040 (.leaf [35861,36209,36230,36370,36935,37145,37409,37739,37931,38414,38575,39575]) (.leaf [40040,40070,40700])))))

set_option maxRecDepth 100000 in
private def t83 : Tree :=
  (.node 26069 (.node 13109 (.node 5744 (.leaf [2455,2459,2549,2669,2869,3505,4244,4586,5144,5216,5495,5555]) (.node 10184 (.leaf [5744,6005,6101,6749,6959,7409,7946,8444,8489,9191,9194,9379]) (.leaf [10184,11030,11126,11171,11270,11285,11419,11489,11935,12074,12191,12734]))) (.node 19034 (.node 16229 (.leaf [13109,13406,13484,13499,13529,13639,14189,14579,14981,15700,15815,15898]) (.leaf [16229,16964,17054,17144,17534,17639,17654,17804,17894,18149,18344,18449])) (.node 24221 (.leaf [19034,21905,22139,22144,22151,22754,22991,23060,23249,23420,23810,23819]) (.leaf [24221,24274,24314,24866,24896,25175,25205,25634,25948,25964,26000,26054])))) (.node 35009 (.node 30710 (.node 28124 (.leaf [26069,26170,26336,26383,26399,26449,26639,27584,27794,27824,27835,27860]) (.leaf [28124,28379,28529,28609,28684,28739,29114,29144,29204,29324,30491,30599])) (.node 32504 (.leaf [30710,30731,30844,31256,31376,31445,31574,31661,31919,32006,32171,32465]) (.leaf [32504,32624,32959,33400,33791,33929,34225,34274,34289,34604,34871,34925]))) (.node 38969 (.node 36455 (.leaf [35009,35030,35045,35189,35264,35300,35615,35714,35735,36029,36125,36299]) (.leaf [36455,36650,36854,36899,37454,37754,38099,38234,38245,38309,38804,38879])) (.node 40559 (.leaf [38969,38990,39014,39149,39164,39395,39584,39884,39974,40196,40364,40370]) (.leaf [40559])))))

set_option maxRecDepth 100000 in
private def t84 : Tree :=
  (.node 22435 (.node 11053 (.leaf [2464,3070,4264,5170,5635,6664,8479,8764,8803,9544,9970,10585]) (.leaf [11053,11665,12175,12688,12754,13438,13765,14329,14869,14908,15304,17134])) (.node 36154 (.leaf [22435,25045,25549,26029,26548,26680,28489,30385,30883,30895,31003,32908]) (.leaf [36154,37435,37930,38479,38824,39079,39460,40639])))

set_option maxRecDepth 100000 in
private def t85 : Tree :=
  (.node 17728 (.node 11350 (.leaf [2905,4813,5605,6160,6244,7654,8059,8188,8284,8905,9754,10300]) (.leaf [11350,11668,11905,12343,13573,14833,15568,15979,16354,17014,17368,17458])) (.node 29089 (.leaf [17728,17818,18340,18343,22048,22144,23095,23554,26203,26305,26689,27175]) (.node 39130 (.leaf [29089,29233,30349,31219,34948,35218,36448,36655,37348,37879,38590,38980]) (.leaf [39130,39154,39175,39253,39475]))))

set_option maxRecDepth 100000 in
private def t86 : Tree :=
  (.node 35665 (.leaf [2959,4945,8143,11539,17884,18838,22204,23143,29668,31723,32164,32884]) (.leaf [35665,37144,38188,38269,39409,40120,40423]))

set_option maxRecDepth 100000 in
private def t87 : Tree :=
  (.node 19294 (.leaf [6175,7648,11404,12199,12394,12640,14845,15649,15709,16960,17389,19000]) (.node 39433 (.leaf [19294,22303,23029,23308,25450,26593,27298,27463,27610,28273,29998,33049]) (.leaf [39433,40384,40495])))

set_option maxRecDepth 100000 in
private def t88 : Tree :=
  (.leaf [3866,6995,9170,13229,13520,15635,22055,26285,28769,37025,39125,39875])

set_option maxRecDepth 100000 in
private def t89 : Tree :=
  (.node 22625 (.leaf [3731,4676,5636,6374,8480,9995,10190,14060,14909,15470,19199,21965]) (.leaf [22625,23210,23564,25955,26510,27749,29894,32159,36374,38564]))

set_option maxRecDepth 100000 in
private def t90 : Tree :=
  (.node 27463 (.node 11404 (.leaf [2930,2960,3820,5876,7070,8081,8479,9175,9445,9860,9965,11015]) (.node 21838 (.leaf [11404,12589,12604,13349,13571,14099,14876,15239,16655,17855,18119,19294]) (.leaf [21838,22235,22303,22631,22825,23530,24148,24358,26354,26969,26990,27155]))) (.node 34931 (.leaf [27463,27688,27718,28273,28364,29203,30229,31279,31700,32399,32789,33724]) (.node 39949 (.leaf [34931,36680,37429,38384,38593,38939,39104,39269,39319,39434,39599,39929]) (.leaf [39949,40094,40259,40384,40424,40444,40589]))))

set_option maxRecDepth 100000 in
private def t91 : Tree :=
  (.node 26510 (.leaf [6386,7903,8045,8383,8960,10190,13100,14060,18670,21965,23480,23525]) (.leaf [26510,27341,29485,32885,34625,35270,40085]))

set_option maxRecDepth 100000 in
private def t92 : Tree :=
  (.node 22150 (.node 11240 (.node 6074 (.node 3950 (.node 2804 (.leaf [2384,2429,2435,2470,2525,2539,2594,2666,2695,2699,2759,2789]) (.leaf [2804,2834,2845,2878,3329,3359,3529,3566,3655,3790,3905,3944])) (.node 4933 (.leaf [3950,4115,4289,4498,4526,4580,4805,4810,4813,4835,4844,4919]) (.leaf [4933,5084,5104,5155,5210,5480,5518,5590,5594,5635,5704,5968]))) (.node 7660 (.node 6884 (.leaf [6074,6125,6329,6370,6404,6625,6695,6745,6760,6764,6824,6860]) (.leaf [6884,6958,7004,7031,7079,7120,7204,7249,7285,7334,7370,7376])) (.node 8374 (.leaf [7660,7709,7754,7781,7889,7963,7979,8020,8119,8180,8269,8276]) (.node 9895 (.leaf [8374,8389,8579,8774,8891,9140,9430,9754,9805,9829,9868,9884]) (.leaf [9895,10030,10084,10100,10196,10420,10489,10709,10715,11009,11015,11189]))))) (.node 15779 (.node 13354 (.node 12431 (.leaf [11240,11321,11440,11530,11936,11984,12094,12139,12149,12260,12313,12314]) (.leaf [12431,12500,12568,12581,12680,12731,12748,12754,12824,13199,13229,13274])) (.node 14681 (.leaf [13354,13753,13765,13814,13859,14260,14300,14324,14374,14464,14545,14570]) (.leaf [14681,14684,14780,15004,15014,15209,15239,15419,15509,15604,15674,15704]))) (.node 17840 (.node 17159 (.leaf [15779,15881,15914,15950,15959,16303,16304,16319,16460,16550,16645,16855]) (.leaf [17159,17354,17380,17399,17449,17458,17519,17546,17554,17684,17720,17815])) (.node 18476 (.leaf [17840,17849,17855,17885,17890,17915,17965,17984,18010,18025,18095,18370]) (.node 19165 (.leaf [18476,18479,18689,18748,18959,18974,19034,19070,19093,19094,19109,19123]) (.leaf [19165,19169,19181,19190,19210,19304,21644,21764,21821,22018,22019,22105])))))) (.node 32609 (.node 26501 (.node 23969 (.node 23336 (.leaf [22150,22175,22315,22333,22678,22919,22960,23051,23140,23201,23203,23323]) (.leaf [23336,23414,23459,23473,23500,23579,23788,23860,23863,23878,23893,23905])) (.node 25280 (.leaf [23969,24164,24355,24395,24410,24524,24559,24806,24820,24941,25016,25279]) (.leaf [25280,25339,25649,25700,26009,26126,26129,26135,26218,26234,26369,26450]))) (.node 29864 (.node 28363 (.leaf [26501,26660,26698,26969,27014,27274,27535,27539,27689,27710,27719,27884]) (.leaf [28363,28535,28544,28649,28739,28769,28859,29060,29338,29369,29576,29774])) (.node 30644 (.leaf [29864,29960,30028,30029,30235,30238,30314,30349,30434,30490,30521,30626]) (.node 31559 (.leaf [30644,30730,30731,30740,30929,30965,30994,31015,31258,31280,31483,31540]) (.leaf [31559,31661,31754,31904,31970,32039,32084,32174,32383,32488,32489,32545]))))) (.node 36686 (.node 34085 (.node 33620 (.leaf [32609,32719,32729,32789,32935,32936,33064,33149,33164,33350,33359,33494]) (.leaf [33620,33658,33694,33704,33719,33814,33973,34018,34024,34025,34061,34064])) (.node 35084 (.leaf [34085,34139,34198,34205,34318,34319,34525,34544,34610,34769,34879,35045]) (.node 35824 (.leaf [35084,35174,35179,35204,35209,35594,35620,35630,35666,35684,35705,35735]) (.leaf [35824,35921,35936,36034,36131,36161,36169,36254,36350,36416,36419,36464])))) (.node 38219 (.node 37310 (.leaf [36686,36824,36844,36935,36959,36988,37019,37109,37165,37175,37195,37265]) (.leaf [37310,37349,37679,37895,37919,37949,37991,37993,38005,38096,38156,38215])) (.node 39014 (.leaf [38219,38224,38234,38275,38435,38495,38504,38609,38804,38819,38839,38849]) (.node 40325 (.leaf [39014,39164,39235,39254,39400,39469,39530,39884,39979,40138,40249,40300]) (.leaf [40325,40405,40420,40421,40549,40580,40585,40619,40649,40660,40690])))))))

set_option maxRecDepth 100000 in
private def t93 : Tree :=
  (.node 24979 (.node 13310 (.node 7784 (.leaf [2429,2504,2696,2876,4064,4715,5609,6785,7004,7280,7319,7378]) (.leaf [7784,8158,8540,8906,9020,9895,9950,10220,10490,11219,11591,13085])) (.node 14884 (.leaf [13310,13346,13409,13589,14189,14254,14330,14474,14510,14594,14615,14729]) (.node 18341 (.leaf [14884,15374,15896,16235,16300,16319,16435,16886,16949,17470,17954,18041]) (.leaf [18341,18839,18935,19001,19004,22109,22205,22256,23090,23195,23909,24965])))) (.node 30359 (.node 27209 (.leaf [24979,25153,25460,25946,26009,26294,26309,26399,26459,26669,26960,27089]) (.leaf [27209,27674,28235,28379,28496,28676,28736,29354,29608,30221,30236,30329])) (.node 33524 (.leaf [30359,30764,31324,31415,32369,32459,32504,32639,32651,32780,33059,33469]) (.node 38054 (.leaf [33524,33899,34016,34189,34310,34634,34678,35201,35759,36010,36704,36815]) (.leaf [38054,38174,38849,39086,39163,39254,39830,39899])))))

set_option maxRecDepth 100000 in
private def t94 : Tree :=
  (.leaf [2758,4579,5089,8380,10618,19090,24118])

set_option maxRecDepth 100000 in
private def t95 : Tree :=
  (.leaf [34198])

set_option maxRecDepth 100000 in
private def t96 : Tree :=
  (.node 30403 (.node 22075 (.leaf [2539,4684,5554,8293,11284,13129,14665,16483,17350,17680,18034,18628]) (.leaf [22075,22399,22984,23788,24310,24448,25558,26230,28108,28648,28843,29740])) (.node 37663 (.leaf [30403,31465,31660,31699,31984,32374,33544,33565,33973,34513,34840,36118]) (.leaf [37663,38920,39994,40000,40549,40723])))

set_option maxRecDepth 100000 in
private def t97 : Tree :=
  (.leaf [9386,24980])

set_option maxRecDepth 100000 in
private def t98 : Tree :=
  (.node 30220 (.leaf [8884,10324,11455,12535,14569,22993,23785,24325,25438,27154,27550,27583]) (.leaf [30220,31375,36454,37783,38014]))

set_option maxRecDepth 100000 in
private def t99 : Tree :=
  (.leaf [7715,10136,15446,22004,24365,30224,30584,34514,38990,39551])

set_option maxRecDepth 100000 in
private def t100 : Tree :=
  (.node 17630 (.node 9883 (.leaf [3089,3524,3769,3838,4526,5774,6100,6418,7160,8324,8869,9500]) (.node 14180 (.leaf [9883,10189,10324,10984,11150,11998,12100,13199,13318,13393,13646,14120]) (.leaf [14180,14399,14704,14816,16355,16444,16460,16814,16903,17021,17110,17480]))) (.node 31796 (.node 26504 (.leaf [17630,18479,18673,22723,22993,23044,23264,23375,24190,25204,26126,26458]) (.leaf [26504,26695,26705,27110,27440,27574,28256,28544,29435,30251,31225,31661])) (.node 36454 (.leaf [31796,31918,32009,32120,32638,32936,33350,33629,34780,35045,35309,36185]) (.leaf [36454,36959,37421,37783,38008,38014,38569,38800,39058,40421,40580]))))

set_option maxRecDepth 100000 in
private def t101 : Tree :=
  (.node 17149 (.node 9859 (.leaf [2330,2771,2779,2950,3530,3895,5929,6433,7294,8209,9229,9530]) (.leaf [9859,10120,10129,11570,11653,14075,14224,14291,14309,14779,14944,16564])) (.node 28169 (.leaf [17149,17729,17839,18581,18763,18794,23974,24400,24949,25625,27449,27515]) (.node 33850 (.leaf [28169,28619,28655,29660,30340,30431,30881,30958,30959,31453,31903,31985]) (.leaf [33850,34019,34610,34784,35585,35638,36784,37769,38270,38969,39494,40333]))))

set_option maxRecDepth 100000 in
private def t102 : Tree :=
  (.node 18680 (.leaf [2630,5654,6290,6799,7715,10136,12313,12761,13064,15446,17981,18434]) (.node 38305 (.leaf [18680,21740,23204,24365,25175,26096,28439,29360,30395,31979,35294,36869]) (.leaf [38305,38465,38990,39040,39551])))

set_option maxRecDepth 100000 in
private def t103 : Tree :=
  (.node 35771 (.leaf [3434,11105,11495,14914,17599,24536,25151,26254,29255,31819,33364,34648]) (.leaf [35771,38255,38570]))

set_option maxRecDepth 100000 in
private def t104 : Tree :=
  (.leaf [5155,8113,8785,9274,14950,22210,23203,25078,25933,37054])

set_option maxRecDepth 100000 in
private def t105 : Tree :=
  (.leaf [13720,13819,14080,28285,30655,30823,31999,32128,36328])

set_option maxRecDepth 100000 in
private def t106 : Tree :=
  (.leaf [6748,7069,18628,28450,33355])

set_option maxRecDepth 100000 in
private def t107 : Tree :=
  (.leaf [12445,24280,27385,34855,37393,37819])

set_option maxRecDepth 100000 in
private def t108 : Tree :=
  (.leaf [9434,27551,34145])

set_option maxRecDepth 100000 in
private def t109 : Tree :=
  (.leaf [4739,11624,22664,30554,40061,40400])

set_option maxRecDepth 100000 in
private def t110 : Tree :=
  (.node 28169 (.leaf [2440,6659,7286,11285,12445,17729,23309,24280,24896,25099,25483,27385]) (.leaf [28169,30959,33595,34784,34855,37769,40114]))

set_option maxRecDepth 100000 in
private def t111 : Tree :=
  (.leaf [4739,11624,22664,25559,30554,32065])

set_option maxRecDepth 100000 in
private def t112 : Tree :=
  (.node 22765 (.node 11345 (.node 6133 (.node 4195 (.node 2959 (.leaf [2339,2414,2504,2549,2575,2620,2635,2660,2669,2863,2875,2938]) (.node 3704 (.leaf [2959,2999,3115,3328,3341,3355,3374,3403,3449,3485,3599,3685]) (.leaf [3704,3760,3770,3775,3794,3820,3850,3929,4034,4061,4109,4154]))) (.node 4993 (.leaf [4195,4280,4289,4495,4661,4765,4775,4825,4859,4879,4889,4949]) (.node 5650 (.leaf [4993,5008,5075,5110,5113,5140,5164,5210,5215,5219,5605,5630]) (.leaf [5650,5684,5741,5833,5894,5921,5969,5999,6010,6055,6086,6130])))) (.node 8219 (.node 6910 (.leaf [6133,6299,6325,6328,6340,6373,6629,6659,6739,6764,6859,6899]) (.node 7630 (.leaf [6910,6914,6949,6980,6989,7120,7138,7199,7234,7240,7255,7319]) (.leaf [7630,7646,7649,7660,7744,7774,7825,7900,7945,7990,8110,8120]))) (.node 9185 (.leaf [8219,8234,8309,8323,8435,8444,8458,8474,8569,8576,8579,8959]) (.node 10195 (.leaf [9185,9283,9304,9509,9551,9779,9850,9865,9880,10040,10085,10135]) (.leaf [10195,10214,10390,10429,10615,10634,10705,11008,11024,11074,11105,11120]))))) (.node 15629 (.node 13580 (.node 12043 (.leaf [11345,11441,11455,11534,11540,11584,11674,11711,11906,11924,12004,12029]) (.node 12748 (.leaf [12043,12044,12074,12140,12145,12164,12311,12403,12485,12580,12581,12584]) (.leaf [12748,12764,12769,13054,13159,13175,13199,13229,13349,13364,13408,13496]))) (.node 14309 (.leaf [13580,13630,13664,13795,13844,13859,14054,14144,14180,14216,14254,14290]) (.node 14920 (.leaf [14309,14380,14515,14654,14710,14755,14759,14804,14819,14905,14909,14915]) (.leaf [14920,14983,14999,15011,15014,15239,15295,15344,15374,15464,15536,15569])))) (.node 18134 (.node 16949 (.leaf [15629,15674,15944,15974,16199,16286,16289,16439,16469,16760,16784,16885]) (.node 17801 (.leaf [16949,17014,17051,17054,17095,17114,17149,17159,17368,17458,17684,17755]) (.leaf [17801,17815,17819,17864,17968,18014,18034,18035,18058,18104,18125,18130]))) (.node 19214 (.node 18776 (.leaf [18134,18145,18344,18385,18409,18475,18479,18520,18553,18614,18629,18715]) (.leaf [18776,18800,18830,18860,18880,18914,18955,18958,18964,18974,19079,19094])) (.node 21970 (.leaf [19214,19304,21658,21685,21734,21749,21760,21779,21820,21880,21911,21914]) (.leaf [21970,22040,22090,22093,22169,22175,22271,22400,22429,22649,22700,22720])))))) (.node 32579 (.node 27884 (.node 25405 (.node 23965 (.leaf [22765,22766,22960,22985,23125,23219,23240,23249,23284,23294,23330,23785]) (.node 24364 (.leaf [23965,23990,24040,24059,24089,24118,24125,24130,24194,24250,24314,24329]) (.leaf [24364,24418,24536,24559,24850,24851,24883,24965,24973,25144,25214,25399]))) (.node 26606 (.leaf [25405,25694,26045,26144,26171,26234,26294,26345,26503,26525,26549,26605]) (.node 27583 (.leaf [26606,26624,26684,26714,26969,27059,27103,27154,27209,27269,27449,27550]) (.leaf [27583,27655,27674,27704,27749,27761,27794,27815,27823,27838,27869,27875])))) (.node 30760 (.node 28844 (.leaf [27884,28115,28211,28214,28274,28289,28511,28544,28618,28619,28685,28769]) (.node 29923 (.leaf [28844,29309,29398,29474,29486,29609,29639,29684,29773,29834,29864,29908]) (.leaf [29923,29984,30011,30029,30425,30430,30490,30599,30619,30629,30680,30749]))) (.node 31394 (.leaf [30760,30763,30809,30824,30974,31018,31019,31255,31259,31325,31334,31379]) (.node 32005 (.leaf [31394,31414,31451,31505,31541,31555,31699,31751,31783,31886,31904,31919]) (.leaf [32005,32009,32053,32059,32065,32359,32369,32389,32399,32458,32534,32564]))))) (.node 36424 (.node 34604 (.node 33059 (.leaf [32579,32600,32635,32645,32789,32834,32863,32879,32908,32939,32968,33026]) (.node 34034 (.leaf [33059,33074,33094,33449,33455,33494,33569,33785,33883,33899,34009,34019]) (.leaf [34034,34105,34108,34229,34250,34274,34294,34319,34504,34534,34579,34601]))) (.node 35126 (.leaf [34604,34619,34709,34814,34865,34889,34934,34978,35008,35009,35021,35074]) (.node 35789 (.leaf [35126,35174,35240,35264,35309,35600,35666,35669,35699,35704,35764,35773]) (.leaf [35789,35966,36074,36095,36124,36245,36259,36265,36325,36340,36349,36371])))) (.node 38839 (.node 37649 (.leaf [36424,36464,36689,36701,36749,36854,36959,37114,37259,37280,37324,37415]) (.node 38383 (.leaf [37649,37679,37780,37784,37841,37850,37880,37949,38059,38144,38189,38354]) (.leaf [38383,38414,38470,38510,38540,38555,38609,38794,38800,38815,38816,38830]))) (.node 40079 (.node 39494 (.leaf [38839,38939,38965,38969,39010,39049,39104,39269,39364,39389,39404,39434]) (.leaf [39494,39530,39535,39574,39599,39904,39925,39929,39985,39989,40024,40070])) (.node 40424 (.leaf [40079,40094,40135,40159,40169,40240,40255,40259,40285,40289,40294,40334]) (.leaf [40424,40466,40519,40544,40589,40625,40723,40729,40735])))))))

set_option maxRecDepth 100000 in
private def t113 : Tree :=
  (.node 23330 (.node 13814 (.node 8030 (.node 3629 (.leaf [2375,2519,2579,2639,2681,2699,2740,2864,2996,3101,3329,3404]) (.leaf [3629,4915,5759,6404,6809,6824,7076,7198,7259,7424,7709,7993])) (.node 13055 (.leaf [8030,8765,9100,9131,9395,9964,10025,10579,11405,11495,11519,12809]) (.leaf [13055,13064,13085,13139,13184,13250,13319,13364,13490,13571,13685,13694]))) (.node 17474 (.node 15325 (.leaf [13814,13850,14054,14164,14384,14594,14624,14644,14759,14975,15239,15245]) (.leaf [15325,15344,15374,15419,15959,16199,16400,16445,16664,16859,16994,17015])) (.node 18614 (.leaf [17474,17756,17771,17774,17800,17879,17920,17951,18050,18374,18509,18575]) (.leaf [18614,18959,19124,19169,21851,22004,22175,22180,22631,22805,22909,23174])))) (.node 29966 (.node 27446 (.node 25525 (.leaf [23330,23579,23780,23855,24116,24215,24290,24403,24859,25151,25184,25285]) (.leaf [25525,25609,25619,26129,26396,26684,26954,26969,27059,27155,27179,27224])) (.node 28424 (.leaf [27446,27539,27626,27674,27689,28100,28106,28109,28175,28274,28409,28420]) (.leaf [28424,28685,28784,28826,29165,29234,29338,29345,29534,29684,29774,29861]))) (.node 33359 (.node 32533 (.leaf [29966,30224,30409,30640,31295,31415,31781,31871,31964,31994,32084,32495]) (.leaf [32533,32564,32699,32789,32816,32824,32834,32906,32981,33059,33110,33149])) (.node 35219 (.leaf [33359,33844,33884,33989,34010,34064,34211,34799,34870,34873,35075,35204]) (.node 37979 (.leaf [35219,35605,35849,36260,36419,36824,36914,37166,37184,37229,37694,37919]) (.leaf [37979,38069,38165,38426,38504,39553]))))))

set_option maxRecDepth 100000 in
private def t114 : Tree :=
  (.leaf [11029,19234,22930])

set_option maxRecDepth 100000 in
private def t115 : Tree :=
  (.leaf [16783,26524])

set_option maxRecDepth 100000 in
private def t116 : Tree :=
  (.leaf [4820])

set_option maxRecDepth 100000 in
private def t117 : Tree :=
  (.node 18580 (.node 12184 (.leaf [2929,3673,3844,4849,5704,5974,6823,6970,10198,11008,11098,12160]) (.leaf [12184,13495,14239,14458,14554,14614,14710,15325,15868,16408,16738,17923])) (.node 30520 (.leaf [18580,18934,22714,23899,25018,25048,25228,25930,26053,26254,28600,29848]) (.node 35713 (.leaf [30520,30559,30988,31564,31573,31819,31885,33460,33538,33805,33979,34129]) (.leaf [35713,35788,35860,35989,36115,38563,38803,38914,39295,40213,40360]))))

set_option maxRecDepth 100000 in
private def t118 : Tree :=
  (.node 25180 (.leaf [3394,4615,6124,9844,10714,11935,12070,13060,14758,18454,24028,24913]) (.node 38209 (.leaf [25180,25405,26365,26929,30760,31579,31720,34138,35629,36274,37744,38008]) (.leaf [38209])))

set_option maxRecDepth 100000 in
private def t119 : Tree :=
  (.node 35624 (.leaf [7205,10721,16571,17444,19160,22379,25730,30494,30971,31304,34700,34874]) (.leaf [35624,35945,36659,37034,38501,39041,39890]))

set_option maxRecDepth 100000 in
private def t120 : Tree :=
  (.node 18530 (.node 10595 (.node 6094 (.leaf [2804,3118,3764,3959,4144,4154,4480,4519,4811,4918,5474,6071]) (.leaf [6094,6364,6409,6794,7385,7754,7919,8449,8474,8569,8944,9050])) (.node 14869 (.leaf [10595,10624,11420,11920,12025,12274,13600,13693,14210,14339,14413,14684]) (.leaf [14869,15221,15310,15509,15620,15839,15899,16265,16390,17114,17399,17984]))) (.node 31840 (.node 26375 (.leaf [18530,18830,19294,21935,22009,22319,23405,24941,25594,25639,26065,26335]) (.leaf [26375,27058,27464,27719,27869,28175,28601,29369,30464,30493,31511,31670])) (.node 35275 (.leaf [31840,32938,32953,33164,33388,33760,34109,34229,34270,34519,34609,35095]) (.node 38479 (.leaf [35275,35609,35899,36010,36125,36394,36770,36821,36859,37109,37339,38114]) (.leaf [38479,38578,39433,40714])))))

set_option maxRecDepth 100000 in
private def t121 : Tree :=
  (.node 17684 (.node 10046 (.leaf [3040,3395,3425,4076,4085,5803,6215,6806,6904,7789,8770,8869]) (.leaf [10046,10670,12446,12448,12583,12800,13093,13409,13549,13834,15374,16969])) (.node 30251 (.leaf [17684,18026,18088,18799,22964,24274,24490,25174,25310,26009,28310,28865]) (.node 34910 (.leaf [30251,30425,31226,31228,31375,31753,31978,32905,34033,34510,34588,34909]) (.leaf [34910,36080,36283,37393,37805,37819,38819,39560,40384]))))

set_option maxRecDepth 100000 in
private def t122 : Tree :=
  (.node 24380 (.node 17375 (.leaf [2825,4574,6239,7144,9206,9506,10166,10933,11294,12479,13564,17354]) (.leaf [17375,17944,18425,18671,19016,21830,22424,23081,23795,23900,24050,24319])) (.node 35594 (.leaf [24380,24899,24959,26509,27296,28805,30434,30709,30740,30755,32945,32974]) (.leaf [35594,35861,36866,36895,37019,37145,38045,39311,39410,40025,40226])))

set_option maxRecDepth 100000 in
private def t123 : Tree :=
  (.node 35998 (.leaf [12860,14059,23576,23789,23891,25639,25736,26179,30544,32075,33964,35531]) (.leaf [35998,36340,36980,38060,40061,40400]))

set_option maxRecDepth 100000 in
private def t124 : Tree :=
  (.node 30583 (.leaf [5470,7003,11419,11689,13435,15658,21970,22078,23803,24118,27493,27868]) (.leaf [30583,38314]))

set_option maxRecDepth 100000 in
private def t125 : Tree :=
  (.leaf [12559,14335,14950,22243,25603,28540,30379,30913,31000])

set_option maxRecDepth 100000 in
private def t126 : Tree :=
  (.leaf [12700,16870,18013,22084,22924,25480,29830,31870,34045,36235])

set_option maxRecDepth 100000 in
private def t127 : Tree :=
  (.leaf [12370,15550,25315,30715,35740,37189,38278])

set_option maxRecDepth 100000 in
private def t128 : Tree :=
  (.leaf [6344,10664,12854,16775,23549,25709,27086,32069,36329])

set_option maxRecDepth 100000 in
private def t129 : Tree :=
  (.leaf [5189,12689,21899,31244,34844,39155,39881])

set_option maxRecDepth 100000 in
private def t130 : Tree :=
  (.node 38044 (.leaf [4150,4250,4496,8516,10915,11150,16825,23854,24461,25213,26470,33370]) (.leaf [38044,38869]))

set_option maxRecDepth 100000 in
private def t131 : Tree :=
  (.leaf [4844,11999,21644,23999,30400])

set_option maxRecDepth 100000 in
private def t132 : Tree :=
  (.node 22429 (.node 7355 (.leaf [2330,2471,2989,3089,4124,4189,4769,4804,5645,5876,6134,6986]) (.node 15220 (.leaf [7355,8324,8861,11344,11684,12235,12434,13316,13384,14399,14569,14795]) (.leaf [15220,15670,15775,15905,16003,16814,16871,17090,17728,18026,19286,22235]))) (.node 28310 (.leaf [22429,22679,23816,24776,25034,25384,25514,25945,26504,26945,26965,27124]) (.node 34285 (.leaf [28310,28654,29069,29606,29930,30424,30644,31648,32074,33629,34136,34196]) (.leaf [34285,34544,36275,39169,39454,40519,40639]))))

set_option maxRecDepth 100000 in
private def t133 : Tree :=
  (.node 29966 (.leaf [2855,4604,5174,5989,8036,9283,12659,13625,14735,14975,21809,27610]) (.leaf [29966,34691,37715]))

set_option maxRecDepth 100000 in
private def t134 : Tree :=
  (.leaf [8560,12439,22420,40303])

set_option maxRecDepth 100000 in
private def t135 : Tree :=
  (.leaf [16498,26299])

set_option maxRecDepth 100000 in
private def t136 : Tree :=
  (.leaf [4903,6658,10534,16405,26260,31675,36739])

set_option maxRecDepth 100000 in
private def t137 : Tree :=
  (.leaf [6155])

set_option maxRecDepth 100000 in
private def t138 : Tree :=
  (.leaf [3760,6133,34768])

set_option maxRecDepth 100000 in
private def t139 : Tree :=
  (.leaf [12245,19166])

set_option maxRecDepth 100000 in
private def t140 : Tree :=
  (.node 23905 (.leaf [4600,5024,8185,11530,12359,13154,13675,17539,18464,18700,22150,22889]) (.node 40033 (.leaf [23905,26389,26591,28454,31739,35249,35741,36164,36929,38240,39011,39875]) (.leaf [40033,40565])))

set_option maxRecDepth 100000 in
private def t141 : Tree :=
  (.node 34064 (.leaf [3329,4979,6824,8899,10654,14324,15959,17605,18670,18689,27539,28649]) (.leaf [34064,39835]))

set_option maxRecDepth 100000 in
private def t142 : Tree :=
  (.leaf [6674,15659,17489,30358,33464])

set_option maxRecDepth 100000 in
private def t143 : Tree :=
  (.leaf [6710,7220,15581,26099])

set_option maxRecDepth 100000 in
private def t144 : Tree :=
  (.leaf [16225,33025,34273,34945,35269,40579])

set_option maxRecDepth 100000 in
private def t145 : Tree :=
  (.leaf [8104,18718])

set_option maxRecDepth 100000 in
private def t146 : Tree :=
  (.leaf [11653,24949])

set_option maxRecDepth 100000 in
private def t147 : Tree :=
  (.leaf [33349])

set_option maxRecDepth 100000 in
private def t148 : Tree :=
  (.leaf [22901,31820])

set_option maxRecDepth 100000 in
private def t149 : Tree :=
  (.leaf [32059])

set_option maxRecDepth 100000 in
private def t150 : Tree :=
  (.leaf [3671,35074])

set_option maxRecDepth 100000 in
private def t151 : Tree :=
  (.leaf [13408])

set_option maxRecDepth 100000 in
private def t152 : Tree :=
  (.leaf [38425])

set_option maxRecDepth 100000 in
private def t153 : Tree :=
  (.leaf [40754])

set_option maxRecDepth 100000 in
private def tree (r : ℕ) : Tree :=
  if r < 1430812239265571946770224446694951991810286143027 then
    if r < 177369700234688561 then
      if r < 8579513139 then
        if r < 764867 then
          if r < 3739 then
            if r < 537 then
              if r < 179 then
                if r = 3 then t0 else .nil
              else
                if r = 179 then t1 else .nil
            else
              if r < 1611 then
                if r = 537 then t2 else .nil
              else
                if r = 1611 then t3 else .nil
          else
            if r < 11217 then
              if r < 4273 then
                if r = 3739 then t4 else .nil
              else
                if r = 4273 then t5 else .nil
            else
              if r < 12819 then
                if r = 11217 then t6 else .nil
              else
                if r < 669281 then
                  if r = 12819 then t7 else .nil
                else
                  if r = 669281 then t8 else .nil
        else
          if r < 15976747 then
            if r < 2294601 then
              if r < 2007843 then
                if r = 764867 then t9 else .nil
              else
                if r = 2007843 then t10 else .nil
            else
              if r < 6023529 then
                if r = 2294601 then t11 else .nil
              else
                if r < 6883803 then
                  if r = 6023529 then t12 else .nil
                else
                  if r = 6883803 then t13 else .nil
          else
            if r < 62020897 then
              if r < 47930241 then
                if r = 15976747 then t14 else .nil
              else
                if r = 47930241 then t15 else .nil
            else
              if r < 186062691 then
                if r = 62020897 then t16 else .nil
              else
                if r < 2859837713 then
                  if r = 186062691 then t17 else .nil
                else
                  if r = 2859837713 then t18 else .nil
      else
        if r < 41509407965057 then
          if r < 99915665067 then
            if r < 25738539417 then
              if r < 11101740563 then
                if r = 8579513139 then t19 else .nil
              else
                if r = 11101740563 then t20 else .nil
            else
              if r < 33305221689 then
                if r = 25738539417 then t21 else .nil
              else
                if r = 33305221689 then t22 else .nil
          else
            if r < 265015292881 then
              if r < 231896133883 then
                if r = 99915665067 then t23 else .nil
              else
                if r = 231896133883 then t24 else .nil
            else
              if r < 695688401649 then
                if r = 265015292881 then t25 else .nil
              else
                if r < 795045878643 then
                  if r = 695688401649 then t26 else .nil
                else
                  if r = 795045878643 then t27 else .nil
        else
          if r < 426939636831291 then
            if r < 124528223895171 then
              if r < 47437737425699 then
                if r = 41509407965057 then t28 else .nil
              else
                if r = 47437737425699 then t29 else .nil
            else
              if r < 142313212277097 then
                if r = 124528223895171 then t30 else .nil
              else
                if r < 373584671685513 then
                  if r = 142313212277097 then t31 else .nil
                else
                  if r = 373584671685513 then t32 else .nil
          else
            if r < 2972676540246177 then
              if r < 990892180082059 then
                if r = 426939636831291 then t33 else .nil
              else
                if r = 990892180082059 then t34 else .nil
            else
              if r < 18584774046020617 then
                if r = 2972676540246177 then t35 else .nil
              else
                if r < 55754322138061851 then
                  if r = 18584774046020617 then t36 else .nil
                else
                  if r = 55754322138061851 then t37 else .nil
    else
      if r < 3457933070629553840500347 then
        if r < 238238218495938289323 then
          if r < 9980023662713071329 then
            if r < 1596327302112197049 then
              if r < 532109100704065683 then
                if r = 177369700234688561 then t38 else .nil
              else
                if r = 532109100704065683 then t39 else .nil
            else
              if r < 3326674554237690443 then
                if r = 1596327302112197049 then t40 else .nil
              else
                if r = 3326674554237690443 then t41 else .nil
          else
            if r < 69488470158071086963 then
              if r < 29940070988139213987 then
                if r = 9980023662713071329 then t42 else .nil
              else
                if r = 29940070988139213987 then t43 else .nil
            else
              if r < 79412739498646096441 then
                if r = 69488470158071086963 then t44 else .nil
              else
                if r < 208465410474213260889 then
                  if r = 79412739498646096441 then t45 else .nil
                else
                  if r = 208465410474213260889 then t46 else .nil
        else
          if r < 111945925424652521097393 then
            if r < 14214880370257651262939 then
              if r < 12438436158294724566377 then
                if r = 238238218495938289323 then t47 else .nil
              else
                if r = 12438436158294724566377 then t48 else .nil
            else
              if r < 37315308474884173699131 then
                if r = 14214880370257651262939 then t49 else .nil
              else
                if r < 42644641110772953788817 then
                  if r = 37315308474884173699131 then t50 else .nil
                else
                  if r = 42644641110772953788817 then t51 else .nil
          else
            if r < 296924232985437754592899 then
              if r < 127933923332318861366451 then
                if r = 111945925424652521097393 then t52 else .nil
              else
                if r = 127933923332318861366451 then t53 else .nil
            else
              if r < 890772698956313263778697 then
                if r = 296924232985437754592899 then t54 else .nil
              else
                if r < 1152644356876517946833449 then
                  if r = 890772698956313263778697 then t55 else .nil
                else
                  if r = 1152644356876517946833449 then t56 else .nil
      else
        if r < 14775748010800083560457982731 then
          if r < 618970019642690137449562113 then
            if r < 159448313113180074216386763 then
              if r < 53149437704393358072128921 then
                if r = 3457933070629553840500347 then t57 else .nil
              else
                if r = 53149437704393358072128921 then t58 else .nil
            else
              if r < 206323339880896712483187371 then
                if r = 159448313113180074216386763 then t59 else .nil
              else
                if r < 478344939339540222649160289 then
                  if r = 206323339880896712483187371 then t60 else .nil
                else
                  if r = 478344939339540222649160289 then t61 else .nil
          else
            if r < 4309737250361300603210265811 then
              if r < 1856910058928070412348686339 then
                if r = 618970019642690137449562113 then t62 else .nil
              else
                if r = 1856910058928070412348686339 then t63 else .nil
            else
              if r < 4925249336933361186819327577 then
                if r = 4309737250361300603210265811 then t64 else .nil
              else
                if r < 12929211751083901809630797433 then
                  if r = 4925249336933361186819327577 then t65 else .nil
                else
                  if r = 12929211751083901809630797433 then t66 else .nil
        else
          if r < 6942986710332055271771738221521 then
            if r < 881619631311071652440659636283 then
              if r < 771442967814672807974637580169 then
                if r = 14775748010800083560457982731 then t67 else .nil
              else
                if r = 771442967814672807974637580169 then t68 else .nil
            else
              if r < 2314328903444018423923912740507 then
                if r = 881619631311071652440659636283 then t69 else .nil
              else
                if r < 2644858893933214957321978908849 then
                  if r = 2314328903444018423923912740507 then t70 else .nil
                else
                  if r = 2644858893933214957321978908849 then t71 else .nil
          else
            if r < 18415507270793837477517465810403 then
              if r < 7934576681799644871965936726547 then
                if r = 6942986710332055271771738221521 then t72 else .nil
              else
                if r = 7934576681799644871965936726547 then t73 else .nil
            else
              if r < 7993364465170792998716337691033251350895453313 then
                if r = 18415507270793837477517465810403 then t74 else .nil
              else
                if r < 23980093395512378996149013073099754052686359939 then
                  if r = 7993364465170792998716337691033251350895453313 then t75 else .nil
                else
                  if r = 23980093395512378996149013073099754052686359939 then t76 else .nil
  else
    if r < 4253341977161865620471655688364617866094732944551328298411957779 then
      if r < 88740258517829393356725573075349607904010600417204835219 then
        if r < 16049420887841920526921607618577276492135979666333859 then
          if r < 34155646359674798483514910953785083022376272006449 then
            if r < 12877310153390147520932020020254567926292575287243 then
              if r < 4292436717796715840310673340084855975430858429081 then
                if r = 1430812239265571946770224446694951991810286143027 then t77 else .nil
              else
                if r = 4292436717796715840310673340084855975430858429081 then t78 else .nil
            else
              if r < 29887189735273595022200386626773326800998099937307 then
                if r = 12877310153390147520932020020254567926292575287243 then t79 else .nil
              else
                if r = 29887189735273595022200386626773326800998099937307 then t80 else .nil
          else
            if r < 102466939079024395450544732861355249067128816019347 then
              if r < 89661569205820785066601159880319980402994299811921 then
                if r = 34155646359674798483514910953785083022376272006449 then t81 else .nil
              else
                if r = 89661569205820785066601159880319980402994299811921 then t82 else .nil
            else
              if r < 5349806962613973508973869206192425497378659888777953 then
                if r = 102466939079024395450544732861355249067128816019347 then t83 else .nil
              else
                if r < 6113860698381788928549169060727529861005352689154371 then
                  if r = 5349806962613973508973869206192425497378659888777953 then t84 else .nil
                else
                  if r = 6113860698381788928549169060727529861005352689154371 then t85 else .nil
        else
          if r < 383123885216472214589586756168607276261994643096338433 then
            if r < 48148262663525761580764822855731829476407938999001577 then
              if r < 18341582095145366785647507182182589583016058067463113 then
                if r = 16049420887841920526921607618577276492135979666333859 then t86 else .nil
              else
                if r = 18341582095145366785647507182182589583016058067463113 then t87 else .nil
            else
              if r < 55024746285436100356942521546547768749048174202389339 then
                if r = 48148262663525761580764822855731829476407938999001577 then t88 else .nil
              else
                if r < 127707961738824071529862252056202425420664881032112811 then
                  if r = 55024746285436100356942521546547768749048174202389339 then t89 else .nil
                else
                  if r = 127707961738824071529862252056202425420664881032112811 then t90 else .nil
          else
            if r < 1487266902533453519945121336458373316826993303081645283 then
              if r < 495755634177817839981707112152791105608997767693881761 then
                if r = 383123885216472214589586756168607276261994643096338433 then t91 else .nil
              else
                if r = 495755634177817839981707112152791105608997767693881761 then t92 else .nil
            else
              if r < 22859725151249508803845343118060234150299013704748193169 then
                if r = 1487266902533453519945121336458373316826993303081645283 then t93 else .nil
              else
                if r < 68579175453748526411536029354180702450897041114244579507 then
                  if r = 22859725151249508803845343118060234150299013704748193169 then t94 else .nil
                else
                  if r = 68579175453748526411536029354180702450897041114244579507 then t95 else .nil
      else
        if r < 379187124646684997813288373750968874573837295582716260890787 then
          if r < 1853630316190860903691602892339285943872042653407423904379 then
            if r < 266220775553488180070176719226048823712031801251614505657 then
              if r < 205737526361245579234608088062542107352691123342733738521 then
                if r = 88740258517829393356725573075349607904010600417204835219 then t96 else .nil
              else
                if r = 205737526361245579234608088062542107352691123342733738521 then t97 else .nil
            else
              if r < 798662326660464540210530157678146471136095403754843516971 then
                if r = 266220775553488180070176719226048823712031801251614505657 then t98 else .nil
              else
                if r = 798662326660464540210530157678146471136095403754843516971 then t99 else .nil
          else
            if r < 5560890948572582711074808677017857831616127960222271713137 then
              if r < 2118363824841815630241834490228876394267247461355956764753 then
                if r = 1853630316190860903691602892339285943872042653407423904379 then t100 else .nil
              else
                if r = 2118363824841815630241834490228876394267247461355956764753 then t101 else .nil
            else
              if r < 6355091474525446890725503470686629182801742384067870294259 then
                if r = 5560890948572582711074808677017857831616127960222271713137 then t102 else .nil
              else
                if r < 331799826598164101760796917728732183953095634959928878883841 then
                  if r = 6355091474525446890725503470686629182801742384067870294259 then t103 else .nil
                else
                  if r = 331799826598164101760796917728732183953095634959928878883841 then t104 else .nil
        else
          if r < 7920562341083548641474219158965768838165238258009922343411467 then
            if r < 1137561373940054993439865121252906623721511886748148782672361 then
              if r < 995399479794492305282390753186196551859286904879786636651523 then
                if r = 379187124646684997813288373750968874573837295582716260890787 then t105 else .nil
              else
                if r = 995399479794492305282390753186196551859286904879786636651523 then t106 else .nil
            else
              if r < 2986198439383476915847172259558589655577860714639359909954569 then
                if r = 1137561373940054993439865121252906623721511886748148782672361 then t107 else .nil
              else
                if r < 3412684121820164980319595363758719871164535660244446348017083 then
                  if r = 2986198439383476915847172259558589655577860714639359909954569 then t108 else .nil
                else
                  if r = 3412684121820164980319595363758719871164535660244446348017083 then t109 else .nil
          else
            if r < 148554872452689623874960330275740871363292292133948525958954121 then
              if r < 23761687023250645924422657476897306514495714774029767030234401 then
                if r = 7920562341083548641474219158965768838165238258009922343411467 then t110 else .nil
              else
                if r = 23761687023250645924422657476897306514495714774029767030234401 then t111 else .nil
            else
              if r < 445664617358068871624880990827222614089876876401845577876862363 then
                if r = 148554872452689623874960330275740871363292292133948525958954121 then t112 else .nil
              else
                if r < 1417780659053955206823885229454872622031577648183776099470652593 then
                  if r = 445664617358068871624880990827222614089876876401845577876862363 then t113 else .nil
                else
                  if r = 1417780659053955206823885229454872622031577648183776099470652593 then t114 else .nil
    else
      if r < 424842826690106594641396748901499432940225020886879242138176485272565273 then
        if r < 99424953590008564156657324807278126126895628571701203402334773057001 then
          if r < 239321899521282984062561092074218543766263882627791075319875088931 then
            if r < 26591322169031442673617899119357615974029320291976786146652787659 then
              if r < 12760025931485596861414967065093853598284198833653984895235873337 then
                if r = 4253341977161865620471655688364617866094732944551328298411957779 then t115 else .nil
              else
                if r = 12760025931485596861414967065093853598284198833653984895235873337 then t116 else .nil
            else
              if r < 79773966507094328020853697358072847922087960875930358439958362977 then
                if r = 26591322169031442673617899119357615974029320291976786146652787659 then t117 else .nil
              else
                if r = 79773966507094328020853697358072847922087960875930358439958362977 then t118 else .nil
          else
            if r < 634774969990342762817705491268240743335347964288362051422610959033 then
              if r < 555446668100606503668476674900995118027349880288833538560529458419 then
                if r = 239321899521282984062561092074218543766263882627791075319875088931 then t119 else .nil
              else
                if r = 555446668100606503668476674900995118027349880288833538560529458419 then t120 else .nil
            else
              if r < 1666340004301819511005430024702985354082049640866500615681588375257 then
                if r = 634774969990342762817705491268240743335347964288362051422610959033 then t121 else .nil
              else
                if r < 1904324909971028288453116473804722230006043892865086154267832877099 then
                  if r = 1666340004301819511005430024702985354082049640866500615681588375257 then t122 else .nil
                else
                  if r = 1904324909971028288453116473804722230006043892865086154267832877099 then t123 else .nil
        else
          if r < 1022622476654442190899323546433135837513245570468551264841826255002163 then
            if r < 298274860770025692469971974421834378380686885715103610207004319171003 then
              if r < 113624719628271354544369282937015093057027285607616807204647361666907 then
                if r = 99424953590008564156657324807278126126895628571701203402334773057001 then t124 else .nil
              else
                if r = 113624719628271354544369282937015093057027285607616807204647361666907 then t125 else .nil
            else
              if r < 340874158884814063633107848811045279171081856822850421613942085000721 then
                if r = 298274860770025692469971974421834378380686885715103610207004319171003 then t126 else .nil
              else
                if r < 894824582310077077409915923265503135142060657145310830621012957513009 then
                  if r = 340874158884814063633107848811045279171081856822850421613942085000721 then t127 else .nil
                else
                  if r = 894824582310077077409915923265503135142060657145310830621012957513009 then t128 else .nil
          else
            if r < 7120270838381674770526202495555856417992598115422557130807427127473161 then
              if r < 2373423612793891590175400831851952139330866038474185710269142375824387 then
                if r = 1022622476654442190899323546433135837513245570468551264841826255002163 then t129 else .nil
              else
                if r = 2373423612793891590175400831851952139330866038474185710269142375824387 then t130 else .nil
            else
              if r < 9213506443236400535317655523117706181513000831333531731802119766266537 then
                if r = 7120270838381674770526202495555856417992598115422557130807427127473161 then t131 else .nil
              else
                if r < 27640519329709201605952966569353118544539002494000595195406359298799611 then
                  if r = 9213506443236400535317655523117706181513000831333531731802119766266537 then t132 else .nil
                else
                  if r = 27640519329709201605952966569353118544539002494000595195406359298799611 then t133 else .nil
      else
        if r < 6166424805835701386677935806167741510869202709395737450992254519286634149897 then
          if r < 14842958880053841262396743047742624658417444339278319619933214943455391107 then
            if r < 1649217653339315695821860338638069406490827148808702179992579438161710123 then
              if r < 1274528480070319783924190246704498298820675062660637726414529455817695819 then
                if r = 424842826690106594641396748901499432940225020886879242138176485272565273 then t134 else .nil
              else
                if r = 1274528480070319783924190246704498298820675062660637726414529455817695819 then t135 else .nil
            else
              if r < 3823585440210959351772570740113494896462025187981913179243588367453087457 then
                if r = 1649217653339315695821860338638069406490827148808702179992579438161710123 then t136 else .nil
              else
                if r < 4947652960017947087465581015914208219472481446426106539977738314485130369 then
                  if r = 3823585440210959351772570740113494896462025187981913179243588367453087457 then t137 else .nil
                else
                  if r = 4947652960017947087465581015914208219472481446426106539977738314485130369 then t138 else .nil
          else
            if r < 39369313031949139487412342050281958513605052552288181089990457761256912601 then
              if r < 34449300591260901601552714000937103412677110108356075145208125806070581843 then
                if r = 14842958880053841262396743047742624658417444339278319619933214943455391107 then t139 else .nil
              else
                if r = 34449300591260901601552714000937103412677110108356075145208125806070581843 then t140 else .nil
            else
              if r < 103347901773782704804658142002811310238031330325068225435624377418211745529 then
                if r = 39369313031949139487412342050281958513605052552288181089990457761256912601 then t141 else .nil
              else
                if r < 118107939095847418462237026150845875540815157656864543269971373283770737803 then
                  if r = 103347901773782704804658142002811310238031330325068225435624377418211745529 then t142 else .nil
                else
                  if r = 118107939095847418462237026150845875540815157656864543269971373283770737803 then t143 else .nil
        else
          if r < 147201861426457832543434746926004242882369291493005509095474321569339596215139 then
            if r < 18499274417507104160033807418503224532607608128187212352976763557859902449691 then
              if r < 7047107032718895968246809227000470573935304406859584415108291939264987355579 then
                if r = 6166424805835701386677935806167741510869202709395737450992254519286634149897 then t144 else .nil
              else
                if r = 7047107032718895968246809227000470573935304406859584415108291939264987355579 then t145 else .nil
            else
              if r < 21141321098156687904740427681001411721805913220578753245324875817794962066737 then
                if r = 18499274417507104160033807418503224532607608128187212352976763557859902449691 then t146 else .nil
              else
                if r < 55497823252521312480101422255509673597822824384561637058930290673579707349073 then
                  if r = 21141321098156687904740427681001411721805913220578753245324875817794962066737 then t147 else .nil
                else
                  if r = 55497823252521312480101422255509673597822824384561637058930290673579707349073 then t148 else .nil
          else
            if r < 26349133195335952025274819699754759475944103177247986128089903560911787722509881 then
              if r < 441605584279373497630304240778012728647107874479016527286422964708018788645417 then
                if r = 147201861426457832543434746926004242882369291493005509095474321569339596215139 then t149 else .nil
              else
                if r = 441605584279373497630304240778012728647107874479016527286422964708018788645417 then t150 else .nil
            else
              if r < 79047399586007856075824459099264278427832309531743958384269710682735363167529643 then
                if r = 26349133195335952025274819699754759475944103177247986128089903560911787722509881 then t151 else .nil
              else
                if r < 237142198758023568227473377297792835283496928595231875152809132048206089502588929 then
                  if r = 79047399586007856075824459099264278427832309531743958384269710682735363167529643 then t152 else .nil
                else
                  if r = 237142198758023568227473377297792835283496928595231875152809132048206089502588929 then t153 else .nil

private theorem mem_divisors {ι : Type*} [DecidableEq ι] (pos : Fin primes.length → ι) (i : ι) :
    tokenMultiplier primes pos i ∈ divisors := by
  let flags : Fin 8 → Bool := fun j => decide (pos j = i)
  have enumerated : ∀ b : Fin 8 → Bool,
      (∏ j : Fin 8, if b j then primes[j] else 1) ∈ divisors := by decide +kernel
  simpa [tokenMultiplier, flags] using enumerated flags

/-- A reachable pair: the unused product and the residues.  Once the product is one,
every state other than `base` is allowed. -/
private def allowed (r : ℕ) (s : State) : Prop :=
  r ∣ total ∧ (if r = 1 then s ≠ base else s ∈ (tree r).toList)

private def trans (r d : ℕ) (s : State) : Bool :=
  !live (advance d s) ||
    (if r / d = 1 then decide (advance d s ≠ base) else (tree (r / d)).mem (advance d s))

/-- Every feasible transition from every state of `t`, stored with unused product `r`. -/
private def checkT (r : ℕ) (t : Tree) : Bool :=
  t.toList.isEmpty || divisors.all fun d => !decide (d ∣ r) || t.toList.all (trans r d)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s0 : checkT 3 t0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s1 : checkT 179 t1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s2 : checkT 537 t2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s3 : checkT 1611 t3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : checkT 3739 t4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s5 : checkT 4273 t5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : checkT 11217 t6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s7 : checkT 12819 t7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : checkT 669281 t8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s9 : checkT 764867 t9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : checkT 2007843 t10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s11 : checkT 2294601 t11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : checkT 6023529 t12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s13 : checkT 6883803 t13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : checkT 15976747 t14 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s15 : checkT 47930241 t15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : checkT 62020897 t16 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s17 : checkT 186062691 t17 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : checkT 2859837713 t18 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s19 : checkT 8579513139 t19 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : checkT 11101740563 t20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s21 : checkT 25738539417 t21 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : checkT 33305221689 t22 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s23 : checkT 99915665067 t23 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : checkT 231896133883 t24 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s25 : checkT 265015292881 t25 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : checkT 695688401649 t26 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s27 : checkT 795045878643 t27 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : checkT 41509407965057 t28 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s29 : checkT 47437737425699 t29 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : checkT 124528223895171 t30 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s31 : checkT 142313212277097 t31 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : checkT 373584671685513 t32 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s33 : checkT 426939636831291 t33 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s34 : checkT 990892180082059 t34 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s35 : checkT 2972676540246177 t35 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : checkT 18584774046020617 t36 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s37 : checkT 55754322138061851 t37 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : checkT 177369700234688561 t38 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s39 : checkT 532109100704065683 t39 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : checkT 1596327302112197049 t40 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s41 : checkT 3326674554237690443 t41 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : checkT 9980023662713071329 t42 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s43 : checkT 29940070988139213987 t43 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : checkT 69488470158071086963 t44 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s45 : checkT 79412739498646096441 t45 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s46 : checkT 208465410474213260889 t46 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s47 : checkT 238238218495938289323 t47 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : checkT 12438436158294724566377 t48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s49 : checkT 14214880370257651262939 t49 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : checkT 37315308474884173699131 t50 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s51 : checkT 42644641110772953788817 t51 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s52 : checkT 111945925424652521097393 t52 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s53 : checkT 127933923332318861366451 t53 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s54 : checkT 296924232985437754592899 t54 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s55 : checkT 890772698956313263778697 t55 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : checkT 1152644356876517946833449 t56 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s57 : checkT 3457933070629553840500347 t57 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : checkT 53149437704393358072128921 t58 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s59 : checkT 159448313113180074216386763 t59 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : checkT 206323339880896712483187371 t60 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s61 : checkT 478344939339540222649160289 t61 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s62 : checkT 618970019642690137449562113 t62 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : checkT 1856910058928070412348686339 t63 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s64 : checkT 4309737250361300603210265811 t64 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s65 : checkT 4925249336933361186819327577 t65 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s66 : checkT 12929211751083901809630797433 t66 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s67 : checkT 14775748010800083560457982731 t67 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s68 : checkT 771442967814672807974637580169 t68 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s69 : checkT 881619631311071652440659636283 t69 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s70 : checkT 2314328903444018423923912740507 t70 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s71 : checkT 2644858893933214957321978908849 t71 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s72 : checkT 6942986710332055271771738221521 t72 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s73 : checkT 7934576681799644871965936726547 t73 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s74 : checkT 18415507270793837477517465810403 t74 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s75 : checkT 7993364465170792998716337691033251350895453313 t75 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s76 : checkT 23980093395512378996149013073099754052686359939 t76 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s77 : checkT 1430812239265571946770224446694951991810286143027 t77 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s78 : checkT 4292436717796715840310673340084855975430858429081 t78 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s79 : checkT 12877310153390147520932020020254567926292575287243 t79 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s80 : checkT 29887189735273595022200386626773326800998099937307 t80 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s81 : checkT 34155646359674798483514910953785083022376272006449 t81 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s82 : checkT 89661569205820785066601159880319980402994299811921 t82 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s83 : checkT 102466939079024395450544732861355249067128816019347 t83 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s84 : checkT 5349806962613973508973869206192425497378659888777953 t84 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s85 : checkT 6113860698381788928549169060727529861005352689154371 t85 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s86 : checkT 16049420887841920526921607618577276492135979666333859 t86 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s87 : checkT 18341582095145366785647507182182589583016058067463113 t87 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s88 : checkT 48148262663525761580764822855731829476407938999001577 t88 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s89 : checkT 55024746285436100356942521546547768749048174202389339 t89 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s90 : checkT 127707961738824071529862252056202425420664881032112811 t90 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s91 : checkT 383123885216472214589586756168607276261994643096338433 t91 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s92 : checkT 495755634177817839981707112152791105608997767693881761 t92 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s93 : checkT 1487266902533453519945121336458373316826993303081645283 t93 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s94 : checkT 22859725151249508803845343118060234150299013704748193169 t94 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s95 : checkT 68579175453748526411536029354180702450897041114244579507 t95 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s96 : checkT 88740258517829393356725573075349607904010600417204835219 t96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s97 : checkT 205737526361245579234608088062542107352691123342733738521 t97 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s98 : checkT 266220775553488180070176719226048823712031801251614505657 t98 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s99 : checkT 798662326660464540210530157678146471136095403754843516971 t99 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s100 : checkT 1853630316190860903691602892339285943872042653407423904379 t100 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s101 : checkT 2118363824841815630241834490228876394267247461355956764753 t101 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s102 : checkT 5560890948572582711074808677017857831616127960222271713137 t102 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s103 : checkT 6355091474525446890725503470686629182801742384067870294259 t103 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s104 : checkT 331799826598164101760796917728732183953095634959928878883841 t104 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s105 : checkT 379187124646684997813288373750968874573837295582716260890787 t105 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s106 : checkT 995399479794492305282390753186196551859286904879786636651523 t106 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s107 : checkT 1137561373940054993439865121252906623721511886748148782672361 t107 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s108 : checkT 2986198439383476915847172259558589655577860714639359909954569 t108 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s109 : checkT 3412684121820164980319595363758719871164535660244446348017083 t109 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s110 : checkT 7920562341083548641474219158965768838165238258009922343411467 t110 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s111 : checkT 23761687023250645924422657476897306514495714774029767030234401 t111 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s112 : checkT 148554872452689623874960330275740871363292292133948525958954121 t112 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s113 : checkT 445664617358068871624880990827222614089876876401845577876862363 t113 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s114 : checkT 1417780659053955206823885229454872622031577648183776099470652593 t114 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s115 : checkT 4253341977161865620471655688364617866094732944551328298411957779 t115 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s116 : checkT 12760025931485596861414967065093853598284198833653984895235873337 t116 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s117 : checkT 26591322169031442673617899119357615974029320291976786146652787659 t117 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s118 : checkT 79773966507094328020853697358072847922087960875930358439958362977 t118 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s119 : checkT 239321899521282984062561092074218543766263882627791075319875088931 t119 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s120 : checkT 555446668100606503668476674900995118027349880288833538560529458419 t120 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s121 : checkT 634774969990342762817705491268240743335347964288362051422610959033 t121 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s122 : checkT 1666340004301819511005430024702985354082049640866500615681588375257 t122 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s123 : checkT 1904324909971028288453116473804722230006043892865086154267832877099 t123 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s124 : checkT 99424953590008564156657324807278126126895628571701203402334773057001 t124 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s125 : checkT 113624719628271354544369282937015093057027285607616807204647361666907 t125 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s126 : checkT 298274860770025692469971974421834378380686885715103610207004319171003 t126 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s127 : checkT 340874158884814063633107848811045279171081856822850421613942085000721 t127 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s128 : checkT 894824582310077077409915923265503135142060657145310830621012957513009 t128 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s129 : checkT 1022622476654442190899323546433135837513245570468551264841826255002163 t129 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s130 : checkT 2373423612793891590175400831851952139330866038474185710269142375824387 t130 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s131 : checkT 7120270838381674770526202495555856417992598115422557130807427127473161 t131 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s132 : checkT 9213506443236400535317655523117706181513000831333531731802119766266537 t132 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s133 : checkT 27640519329709201605952966569353118544539002494000595195406359298799611 t133 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s134 : checkT 424842826690106594641396748901499432940225020886879242138176485272565273 t134 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s135 : checkT 1274528480070319783924190246704498298820675062660637726414529455817695819 t135 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s136 : checkT 1649217653339315695821860338638069406490827148808702179992579438161710123 t136 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s137 : checkT 3823585440210959351772570740113494896462025187981913179243588367453087457 t137 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s138 : checkT 4947652960017947087465581015914208219472481446426106539977738314485130369 t138 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s139 : checkT 14842958880053841262396743047742624658417444339278319619933214943455391107 t139 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s140 : checkT 34449300591260901601552714000937103412677110108356075145208125806070581843 t140 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s141 : checkT 39369313031949139487412342050281958513605052552288181089990457761256912601 t141 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s142 : checkT 103347901773782704804658142002811310238031330325068225435624377418211745529 t142 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s143 : checkT 118107939095847418462237026150845875540815157656864543269971373283770737803 t143 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s144 : checkT 6166424805835701386677935806167741510869202709395737450992254519286634149897 t144 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s145 : checkT 7047107032718895968246809227000470573935304406859584415108291939264987355579 t145 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s146 : checkT 18499274417507104160033807418503224532607608128187212352976763557859902449691 t146 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s147 : checkT 21141321098156687904740427681001411721805913220578753245324875817794962066737 t147 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s148 : checkT 55497823252521312480101422255509673597822824384561637058930290673579707349073 t148 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s149 : checkT 147201861426457832543434746926004242882369291493005509095474321569339596215139 t149 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s150 : checkT 441605584279373497630304240778012728647107874479016527286422964708018788645417 t150 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s151 : checkT 26349133195335952025274819699754759475944103177247986128089903560911787722509881 t151 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s152 : checkT 79047399586007856075824459099264278427832309531743958384269710682735363167529643 t152 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s153 : checkT 237142198758023568227473377297792835283496928595231875152809132048206089502588929 t153 = true := by decide +kernel

private theorem closed (r : ℕ) : checkT r (tree r) = true := by
  rw [tree]
  by_cases h2 : r < 1430812239265571946770224446694951991810286143027
  · rw [if_pos h2]
    by_cases h4 : r < 177369700234688561
    · rw [if_pos h4]
      by_cases h6 : r < 8579513139
      · rw [if_pos h6]
        by_cases h8 : r < 764867
        · rw [if_pos h8]
          by_cases h10 : r < 3739
          · rw [if_pos h10]
            by_cases h12 : r < 537
            · rw [if_pos h12]
              by_cases h14 : r < 179
              · rw [if_pos h14]
                by_cases hD : r = 3
                · rw [if_pos hD]; subst hD; exact s0
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 179
                · rw [if_pos hD]; subst hD; exact s1
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 1611
              · rw [if_pos h14]
                by_cases hD : r = 537
                · rw [if_pos hD]; subst hD; exact s2
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 1611
                · rw [if_pos hD]; subst hD; exact s3
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 11217
            · rw [if_pos h12]
              by_cases h14 : r < 4273
              · rw [if_pos h14]
                by_cases hD : r = 3739
                · rw [if_pos hD]; subst hD; exact s4
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 4273
                · rw [if_pos hD]; subst hD; exact s5
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 12819
              · rw [if_pos h14]
                by_cases hD : r = 11217
                · rw [if_pos hD]; subst hD; exact s6
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 669281
                · rw [if_pos h16]
                  by_cases hD : r = 12819
                  · rw [if_pos hD]; subst hD; exact s7
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 669281
                  · rw [if_pos hD]; subst hD; exact s8
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 15976747
          · rw [if_pos h10]
            by_cases h12 : r < 2294601
            · rw [if_pos h12]
              by_cases h14 : r < 2007843
              · rw [if_pos h14]
                by_cases hD : r = 764867
                · rw [if_pos hD]; subst hD; exact s9
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 2007843
                · rw [if_pos hD]; subst hD; exact s10
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 6023529
              · rw [if_pos h14]
                by_cases hD : r = 2294601
                · rw [if_pos hD]; subst hD; exact s11
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 6883803
                · rw [if_pos h16]
                  by_cases hD : r = 6023529
                  · rw [if_pos hD]; subst hD; exact s12
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 6883803
                  · rw [if_pos hD]; subst hD; exact s13
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 62020897
            · rw [if_pos h12]
              by_cases h14 : r < 47930241
              · rw [if_pos h14]
                by_cases hD : r = 15976747
                · rw [if_pos hD]; subst hD; exact s14
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 47930241
                · rw [if_pos hD]; subst hD; exact s15
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 186062691
              · rw [if_pos h14]
                by_cases hD : r = 62020897
                · rw [if_pos hD]; subst hD; exact s16
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 2859837713
                · rw [if_pos h16]
                  by_cases hD : r = 186062691
                  · rw [if_pos hD]; subst hD; exact s17
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 2859837713
                  · rw [if_pos hD]; subst hD; exact s18
                  · rw [if_neg hD]; rfl
      · rw [if_neg h6]
        by_cases h8 : r < 41509407965057
        · rw [if_pos h8]
          by_cases h10 : r < 99915665067
          · rw [if_pos h10]
            by_cases h12 : r < 25738539417
            · rw [if_pos h12]
              by_cases h14 : r < 11101740563
              · rw [if_pos h14]
                by_cases hD : r = 8579513139
                · rw [if_pos hD]; subst hD; exact s19
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 11101740563
                · rw [if_pos hD]; subst hD; exact s20
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 33305221689
              · rw [if_pos h14]
                by_cases hD : r = 25738539417
                · rw [if_pos hD]; subst hD; exact s21
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 33305221689
                · rw [if_pos hD]; subst hD; exact s22
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 265015292881
            · rw [if_pos h12]
              by_cases h14 : r < 231896133883
              · rw [if_pos h14]
                by_cases hD : r = 99915665067
                · rw [if_pos hD]; subst hD; exact s23
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 231896133883
                · rw [if_pos hD]; subst hD; exact s24
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 695688401649
              · rw [if_pos h14]
                by_cases hD : r = 265015292881
                · rw [if_pos hD]; subst hD; exact s25
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 795045878643
                · rw [if_pos h16]
                  by_cases hD : r = 695688401649
                  · rw [if_pos hD]; subst hD; exact s26
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 795045878643
                  · rw [if_pos hD]; subst hD; exact s27
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 426939636831291
          · rw [if_pos h10]
            by_cases h12 : r < 124528223895171
            · rw [if_pos h12]
              by_cases h14 : r < 47437737425699
              · rw [if_pos h14]
                by_cases hD : r = 41509407965057
                · rw [if_pos hD]; subst hD; exact s28
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 47437737425699
                · rw [if_pos hD]; subst hD; exact s29
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 142313212277097
              · rw [if_pos h14]
                by_cases hD : r = 124528223895171
                · rw [if_pos hD]; subst hD; exact s30
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 373584671685513
                · rw [if_pos h16]
                  by_cases hD : r = 142313212277097
                  · rw [if_pos hD]; subst hD; exact s31
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 373584671685513
                  · rw [if_pos hD]; subst hD; exact s32
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 2972676540246177
            · rw [if_pos h12]
              by_cases h14 : r < 990892180082059
              · rw [if_pos h14]
                by_cases hD : r = 426939636831291
                · rw [if_pos hD]; subst hD; exact s33
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 990892180082059
                · rw [if_pos hD]; subst hD; exact s34
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 18584774046020617
              · rw [if_pos h14]
                by_cases hD : r = 2972676540246177
                · rw [if_pos hD]; subst hD; exact s35
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 55754322138061851
                · rw [if_pos h16]
                  by_cases hD : r = 18584774046020617
                  · rw [if_pos hD]; subst hD; exact s36
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 55754322138061851
                  · rw [if_pos hD]; subst hD; exact s37
                  · rw [if_neg hD]; rfl
    · rw [if_neg h4]
      by_cases h6 : r < 3457933070629553840500347
      · rw [if_pos h6]
        by_cases h8 : r < 238238218495938289323
        · rw [if_pos h8]
          by_cases h10 : r < 9980023662713071329
          · rw [if_pos h10]
            by_cases h12 : r < 1596327302112197049
            · rw [if_pos h12]
              by_cases h14 : r < 532109100704065683
              · rw [if_pos h14]
                by_cases hD : r = 177369700234688561
                · rw [if_pos hD]; subst hD; exact s38
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 532109100704065683
                · rw [if_pos hD]; subst hD; exact s39
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 3326674554237690443
              · rw [if_pos h14]
                by_cases hD : r = 1596327302112197049
                · rw [if_pos hD]; subst hD; exact s40
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 3326674554237690443
                · rw [if_pos hD]; subst hD; exact s41
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 69488470158071086963
            · rw [if_pos h12]
              by_cases h14 : r < 29940070988139213987
              · rw [if_pos h14]
                by_cases hD : r = 9980023662713071329
                · rw [if_pos hD]; subst hD; exact s42
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 29940070988139213987
                · rw [if_pos hD]; subst hD; exact s43
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 79412739498646096441
              · rw [if_pos h14]
                by_cases hD : r = 69488470158071086963
                · rw [if_pos hD]; subst hD; exact s44
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 208465410474213260889
                · rw [if_pos h16]
                  by_cases hD : r = 79412739498646096441
                  · rw [if_pos hD]; subst hD; exact s45
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 208465410474213260889
                  · rw [if_pos hD]; subst hD; exact s46
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 111945925424652521097393
          · rw [if_pos h10]
            by_cases h12 : r < 14214880370257651262939
            · rw [if_pos h12]
              by_cases h14 : r < 12438436158294724566377
              · rw [if_pos h14]
                by_cases hD : r = 238238218495938289323
                · rw [if_pos hD]; subst hD; exact s47
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 12438436158294724566377
                · rw [if_pos hD]; subst hD; exact s48
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 37315308474884173699131
              · rw [if_pos h14]
                by_cases hD : r = 14214880370257651262939
                · rw [if_pos hD]; subst hD; exact s49
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 42644641110772953788817
                · rw [if_pos h16]
                  by_cases hD : r = 37315308474884173699131
                  · rw [if_pos hD]; subst hD; exact s50
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 42644641110772953788817
                  · rw [if_pos hD]; subst hD; exact s51
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 296924232985437754592899
            · rw [if_pos h12]
              by_cases h14 : r < 127933923332318861366451
              · rw [if_pos h14]
                by_cases hD : r = 111945925424652521097393
                · rw [if_pos hD]; subst hD; exact s52
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 127933923332318861366451
                · rw [if_pos hD]; subst hD; exact s53
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 890772698956313263778697
              · rw [if_pos h14]
                by_cases hD : r = 296924232985437754592899
                · rw [if_pos hD]; subst hD; exact s54
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 1152644356876517946833449
                · rw [if_pos h16]
                  by_cases hD : r = 890772698956313263778697
                  · rw [if_pos hD]; subst hD; exact s55
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 1152644356876517946833449
                  · rw [if_pos hD]; subst hD; exact s56
                  · rw [if_neg hD]; rfl
      · rw [if_neg h6]
        by_cases h8 : r < 14775748010800083560457982731
        · rw [if_pos h8]
          by_cases h10 : r < 618970019642690137449562113
          · rw [if_pos h10]
            by_cases h12 : r < 159448313113180074216386763
            · rw [if_pos h12]
              by_cases h14 : r < 53149437704393358072128921
              · rw [if_pos h14]
                by_cases hD : r = 3457933070629553840500347
                · rw [if_pos hD]; subst hD; exact s57
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 53149437704393358072128921
                · rw [if_pos hD]; subst hD; exact s58
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 206323339880896712483187371
              · rw [if_pos h14]
                by_cases hD : r = 159448313113180074216386763
                · rw [if_pos hD]; subst hD; exact s59
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 478344939339540222649160289
                · rw [if_pos h16]
                  by_cases hD : r = 206323339880896712483187371
                  · rw [if_pos hD]; subst hD; exact s60
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 478344939339540222649160289
                  · rw [if_pos hD]; subst hD; exact s61
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 4309737250361300603210265811
            · rw [if_pos h12]
              by_cases h14 : r < 1856910058928070412348686339
              · rw [if_pos h14]
                by_cases hD : r = 618970019642690137449562113
                · rw [if_pos hD]; subst hD; exact s62
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 1856910058928070412348686339
                · rw [if_pos hD]; subst hD; exact s63
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 4925249336933361186819327577
              · rw [if_pos h14]
                by_cases hD : r = 4309737250361300603210265811
                · rw [if_pos hD]; subst hD; exact s64
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 12929211751083901809630797433
                · rw [if_pos h16]
                  by_cases hD : r = 4925249336933361186819327577
                  · rw [if_pos hD]; subst hD; exact s65
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 12929211751083901809630797433
                  · rw [if_pos hD]; subst hD; exact s66
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 6942986710332055271771738221521
          · rw [if_pos h10]
            by_cases h12 : r < 881619631311071652440659636283
            · rw [if_pos h12]
              by_cases h14 : r < 771442967814672807974637580169
              · rw [if_pos h14]
                by_cases hD : r = 14775748010800083560457982731
                · rw [if_pos hD]; subst hD; exact s67
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 771442967814672807974637580169
                · rw [if_pos hD]; subst hD; exact s68
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 2314328903444018423923912740507
              · rw [if_pos h14]
                by_cases hD : r = 881619631311071652440659636283
                · rw [if_pos hD]; subst hD; exact s69
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 2644858893933214957321978908849
                · rw [if_pos h16]
                  by_cases hD : r = 2314328903444018423923912740507
                  · rw [if_pos hD]; subst hD; exact s70
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 2644858893933214957321978908849
                  · rw [if_pos hD]; subst hD; exact s71
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 18415507270793837477517465810403
            · rw [if_pos h12]
              by_cases h14 : r < 7934576681799644871965936726547
              · rw [if_pos h14]
                by_cases hD : r = 6942986710332055271771738221521
                · rw [if_pos hD]; subst hD; exact s72
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 7934576681799644871965936726547
                · rw [if_pos hD]; subst hD; exact s73
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 7993364465170792998716337691033251350895453313
              · rw [if_pos h14]
                by_cases hD : r = 18415507270793837477517465810403
                · rw [if_pos hD]; subst hD; exact s74
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 23980093395512378996149013073099754052686359939
                · rw [if_pos h16]
                  by_cases hD : r = 7993364465170792998716337691033251350895453313
                  · rw [if_pos hD]; subst hD; exact s75
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 23980093395512378996149013073099754052686359939
                  · rw [if_pos hD]; subst hD; exact s76
                  · rw [if_neg hD]; rfl
  · rw [if_neg h2]
    by_cases h4 : r < 4253341977161865620471655688364617866094732944551328298411957779
    · rw [if_pos h4]
      by_cases h6 : r < 88740258517829393356725573075349607904010600417204835219
      · rw [if_pos h6]
        by_cases h8 : r < 16049420887841920526921607618577276492135979666333859
        · rw [if_pos h8]
          by_cases h10 : r < 34155646359674798483514910953785083022376272006449
          · rw [if_pos h10]
            by_cases h12 : r < 12877310153390147520932020020254567926292575287243
            · rw [if_pos h12]
              by_cases h14 : r < 4292436717796715840310673340084855975430858429081
              · rw [if_pos h14]
                by_cases hD : r = 1430812239265571946770224446694951991810286143027
                · rw [if_pos hD]; subst hD; exact s77
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 4292436717796715840310673340084855975430858429081
                · rw [if_pos hD]; subst hD; exact s78
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 29887189735273595022200386626773326800998099937307
              · rw [if_pos h14]
                by_cases hD : r = 12877310153390147520932020020254567926292575287243
                · rw [if_pos hD]; subst hD; exact s79
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 29887189735273595022200386626773326800998099937307
                · rw [if_pos hD]; subst hD; exact s80
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 102466939079024395450544732861355249067128816019347
            · rw [if_pos h12]
              by_cases h14 : r < 89661569205820785066601159880319980402994299811921
              · rw [if_pos h14]
                by_cases hD : r = 34155646359674798483514910953785083022376272006449
                · rw [if_pos hD]; subst hD; exact s81
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 89661569205820785066601159880319980402994299811921
                · rw [if_pos hD]; subst hD; exact s82
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 5349806962613973508973869206192425497378659888777953
              · rw [if_pos h14]
                by_cases hD : r = 102466939079024395450544732861355249067128816019347
                · rw [if_pos hD]; subst hD; exact s83
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 6113860698381788928549169060727529861005352689154371
                · rw [if_pos h16]
                  by_cases hD : r = 5349806962613973508973869206192425497378659888777953
                  · rw [if_pos hD]; subst hD; exact s84
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 6113860698381788928549169060727529861005352689154371
                  · rw [if_pos hD]; subst hD; exact s85
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 383123885216472214589586756168607276261994643096338433
          · rw [if_pos h10]
            by_cases h12 : r < 48148262663525761580764822855731829476407938999001577
            · rw [if_pos h12]
              by_cases h14 : r < 18341582095145366785647507182182589583016058067463113
              · rw [if_pos h14]
                by_cases hD : r = 16049420887841920526921607618577276492135979666333859
                · rw [if_pos hD]; subst hD; exact s86
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 18341582095145366785647507182182589583016058067463113
                · rw [if_pos hD]; subst hD; exact s87
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 55024746285436100356942521546547768749048174202389339
              · rw [if_pos h14]
                by_cases hD : r = 48148262663525761580764822855731829476407938999001577
                · rw [if_pos hD]; subst hD; exact s88
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 127707961738824071529862252056202425420664881032112811
                · rw [if_pos h16]
                  by_cases hD : r = 55024746285436100356942521546547768749048174202389339
                  · rw [if_pos hD]; subst hD; exact s89
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 127707961738824071529862252056202425420664881032112811
                  · rw [if_pos hD]; subst hD; exact s90
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 1487266902533453519945121336458373316826993303081645283
            · rw [if_pos h12]
              by_cases h14 : r < 495755634177817839981707112152791105608997767693881761
              · rw [if_pos h14]
                by_cases hD : r = 383123885216472214589586756168607276261994643096338433
                · rw [if_pos hD]; subst hD; exact s91
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 495755634177817839981707112152791105608997767693881761
                · rw [if_pos hD]; subst hD; exact s92
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 22859725151249508803845343118060234150299013704748193169
              · rw [if_pos h14]
                by_cases hD : r = 1487266902533453519945121336458373316826993303081645283
                · rw [if_pos hD]; subst hD; exact s93
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 68579175453748526411536029354180702450897041114244579507
                · rw [if_pos h16]
                  by_cases hD : r = 22859725151249508803845343118060234150299013704748193169
                  · rw [if_pos hD]; subst hD; exact s94
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 68579175453748526411536029354180702450897041114244579507
                  · rw [if_pos hD]; subst hD; exact s95
                  · rw [if_neg hD]; rfl
      · rw [if_neg h6]
        by_cases h8 : r < 379187124646684997813288373750968874573837295582716260890787
        · rw [if_pos h8]
          by_cases h10 : r < 1853630316190860903691602892339285943872042653407423904379
          · rw [if_pos h10]
            by_cases h12 : r < 266220775553488180070176719226048823712031801251614505657
            · rw [if_pos h12]
              by_cases h14 : r < 205737526361245579234608088062542107352691123342733738521
              · rw [if_pos h14]
                by_cases hD : r = 88740258517829393356725573075349607904010600417204835219
                · rw [if_pos hD]; subst hD; exact s96
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 205737526361245579234608088062542107352691123342733738521
                · rw [if_pos hD]; subst hD; exact s97
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 798662326660464540210530157678146471136095403754843516971
              · rw [if_pos h14]
                by_cases hD : r = 266220775553488180070176719226048823712031801251614505657
                · rw [if_pos hD]; subst hD; exact s98
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 798662326660464540210530157678146471136095403754843516971
                · rw [if_pos hD]; subst hD; exact s99
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 5560890948572582711074808677017857831616127960222271713137
            · rw [if_pos h12]
              by_cases h14 : r < 2118363824841815630241834490228876394267247461355956764753
              · rw [if_pos h14]
                by_cases hD : r = 1853630316190860903691602892339285943872042653407423904379
                · rw [if_pos hD]; subst hD; exact s100
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 2118363824841815630241834490228876394267247461355956764753
                · rw [if_pos hD]; subst hD; exact s101
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 6355091474525446890725503470686629182801742384067870294259
              · rw [if_pos h14]
                by_cases hD : r = 5560890948572582711074808677017857831616127960222271713137
                · rw [if_pos hD]; subst hD; exact s102
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 331799826598164101760796917728732183953095634959928878883841
                · rw [if_pos h16]
                  by_cases hD : r = 6355091474525446890725503470686629182801742384067870294259
                  · rw [if_pos hD]; subst hD; exact s103
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 331799826598164101760796917728732183953095634959928878883841
                  · rw [if_pos hD]; subst hD; exact s104
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 7920562341083548641474219158965768838165238258009922343411467
          · rw [if_pos h10]
            by_cases h12 : r < 1137561373940054993439865121252906623721511886748148782672361
            · rw [if_pos h12]
              by_cases h14 : r < 995399479794492305282390753186196551859286904879786636651523
              · rw [if_pos h14]
                by_cases hD : r = 379187124646684997813288373750968874573837295582716260890787
                · rw [if_pos hD]; subst hD; exact s105
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 995399479794492305282390753186196551859286904879786636651523
                · rw [if_pos hD]; subst hD; exact s106
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 2986198439383476915847172259558589655577860714639359909954569
              · rw [if_pos h14]
                by_cases hD : r = 1137561373940054993439865121252906623721511886748148782672361
                · rw [if_pos hD]; subst hD; exact s107
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 3412684121820164980319595363758719871164535660244446348017083
                · rw [if_pos h16]
                  by_cases hD : r = 2986198439383476915847172259558589655577860714639359909954569
                  · rw [if_pos hD]; subst hD; exact s108
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 3412684121820164980319595363758719871164535660244446348017083
                  · rw [if_pos hD]; subst hD; exact s109
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 148554872452689623874960330275740871363292292133948525958954121
            · rw [if_pos h12]
              by_cases h14 : r < 23761687023250645924422657476897306514495714774029767030234401
              · rw [if_pos h14]
                by_cases hD : r = 7920562341083548641474219158965768838165238258009922343411467
                · rw [if_pos hD]; subst hD; exact s110
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 23761687023250645924422657476897306514495714774029767030234401
                · rw [if_pos hD]; subst hD; exact s111
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 445664617358068871624880990827222614089876876401845577876862363
              · rw [if_pos h14]
                by_cases hD : r = 148554872452689623874960330275740871363292292133948525958954121
                · rw [if_pos hD]; subst hD; exact s112
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 1417780659053955206823885229454872622031577648183776099470652593
                · rw [if_pos h16]
                  by_cases hD : r = 445664617358068871624880990827222614089876876401845577876862363
                  · rw [if_pos hD]; subst hD; exact s113
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 1417780659053955206823885229454872622031577648183776099470652593
                  · rw [if_pos hD]; subst hD; exact s114
                  · rw [if_neg hD]; rfl
    · rw [if_neg h4]
      by_cases h6 : r < 424842826690106594641396748901499432940225020886879242138176485272565273
      · rw [if_pos h6]
        by_cases h8 : r < 99424953590008564156657324807278126126895628571701203402334773057001
        · rw [if_pos h8]
          by_cases h10 : r < 239321899521282984062561092074218543766263882627791075319875088931
          · rw [if_pos h10]
            by_cases h12 : r < 26591322169031442673617899119357615974029320291976786146652787659
            · rw [if_pos h12]
              by_cases h14 : r < 12760025931485596861414967065093853598284198833653984895235873337
              · rw [if_pos h14]
                by_cases hD : r = 4253341977161865620471655688364617866094732944551328298411957779
                · rw [if_pos hD]; subst hD; exact s115
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 12760025931485596861414967065093853598284198833653984895235873337
                · rw [if_pos hD]; subst hD; exact s116
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 79773966507094328020853697358072847922087960875930358439958362977
              · rw [if_pos h14]
                by_cases hD : r = 26591322169031442673617899119357615974029320291976786146652787659
                · rw [if_pos hD]; subst hD; exact s117
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 79773966507094328020853697358072847922087960875930358439958362977
                · rw [if_pos hD]; subst hD; exact s118
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 634774969990342762817705491268240743335347964288362051422610959033
            · rw [if_pos h12]
              by_cases h14 : r < 555446668100606503668476674900995118027349880288833538560529458419
              · rw [if_pos h14]
                by_cases hD : r = 239321899521282984062561092074218543766263882627791075319875088931
                · rw [if_pos hD]; subst hD; exact s119
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 555446668100606503668476674900995118027349880288833538560529458419
                · rw [if_pos hD]; subst hD; exact s120
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 1666340004301819511005430024702985354082049640866500615681588375257
              · rw [if_pos h14]
                by_cases hD : r = 634774969990342762817705491268240743335347964288362051422610959033
                · rw [if_pos hD]; subst hD; exact s121
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 1904324909971028288453116473804722230006043892865086154267832877099
                · rw [if_pos h16]
                  by_cases hD : r = 1666340004301819511005430024702985354082049640866500615681588375257
                  · rw [if_pos hD]; subst hD; exact s122
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 1904324909971028288453116473804722230006043892865086154267832877099
                  · rw [if_pos hD]; subst hD; exact s123
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 1022622476654442190899323546433135837513245570468551264841826255002163
          · rw [if_pos h10]
            by_cases h12 : r < 298274860770025692469971974421834378380686885715103610207004319171003
            · rw [if_pos h12]
              by_cases h14 : r < 113624719628271354544369282937015093057027285607616807204647361666907
              · rw [if_pos h14]
                by_cases hD : r = 99424953590008564156657324807278126126895628571701203402334773057001
                · rw [if_pos hD]; subst hD; exact s124
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 113624719628271354544369282937015093057027285607616807204647361666907
                · rw [if_pos hD]; subst hD; exact s125
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 340874158884814063633107848811045279171081856822850421613942085000721
              · rw [if_pos h14]
                by_cases hD : r = 298274860770025692469971974421834378380686885715103610207004319171003
                · rw [if_pos hD]; subst hD; exact s126
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 894824582310077077409915923265503135142060657145310830621012957513009
                · rw [if_pos h16]
                  by_cases hD : r = 340874158884814063633107848811045279171081856822850421613942085000721
                  · rw [if_pos hD]; subst hD; exact s127
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 894824582310077077409915923265503135142060657145310830621012957513009
                  · rw [if_pos hD]; subst hD; exact s128
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 7120270838381674770526202495555856417992598115422557130807427127473161
            · rw [if_pos h12]
              by_cases h14 : r < 2373423612793891590175400831851952139330866038474185710269142375824387
              · rw [if_pos h14]
                by_cases hD : r = 1022622476654442190899323546433135837513245570468551264841826255002163
                · rw [if_pos hD]; subst hD; exact s129
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 2373423612793891590175400831851952139330866038474185710269142375824387
                · rw [if_pos hD]; subst hD; exact s130
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 9213506443236400535317655523117706181513000831333531731802119766266537
              · rw [if_pos h14]
                by_cases hD : r = 7120270838381674770526202495555856417992598115422557130807427127473161
                · rw [if_pos hD]; subst hD; exact s131
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 27640519329709201605952966569353118544539002494000595195406359298799611
                · rw [if_pos h16]
                  by_cases hD : r = 9213506443236400535317655523117706181513000831333531731802119766266537
                  · rw [if_pos hD]; subst hD; exact s132
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 27640519329709201605952966569353118544539002494000595195406359298799611
                  · rw [if_pos hD]; subst hD; exact s133
                  · rw [if_neg hD]; rfl
      · rw [if_neg h6]
        by_cases h8 : r < 6166424805835701386677935806167741510869202709395737450992254519286634149897
        · rw [if_pos h8]
          by_cases h10 : r < 14842958880053841262396743047742624658417444339278319619933214943455391107
          · rw [if_pos h10]
            by_cases h12 : r < 1649217653339315695821860338638069406490827148808702179992579438161710123
            · rw [if_pos h12]
              by_cases h14 : r < 1274528480070319783924190246704498298820675062660637726414529455817695819
              · rw [if_pos h14]
                by_cases hD : r = 424842826690106594641396748901499432940225020886879242138176485272565273
                · rw [if_pos hD]; subst hD; exact s134
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 1274528480070319783924190246704498298820675062660637726414529455817695819
                · rw [if_pos hD]; subst hD; exact s135
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 3823585440210959351772570740113494896462025187981913179243588367453087457
              · rw [if_pos h14]
                by_cases hD : r = 1649217653339315695821860338638069406490827148808702179992579438161710123
                · rw [if_pos hD]; subst hD; exact s136
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 4947652960017947087465581015914208219472481446426106539977738314485130369
                · rw [if_pos h16]
                  by_cases hD : r = 3823585440210959351772570740113494896462025187981913179243588367453087457
                  · rw [if_pos hD]; subst hD; exact s137
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 4947652960017947087465581015914208219472481446426106539977738314485130369
                  · rw [if_pos hD]; subst hD; exact s138
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 39369313031949139487412342050281958513605052552288181089990457761256912601
            · rw [if_pos h12]
              by_cases h14 : r < 34449300591260901601552714000937103412677110108356075145208125806070581843
              · rw [if_pos h14]
                by_cases hD : r = 14842958880053841262396743047742624658417444339278319619933214943455391107
                · rw [if_pos hD]; subst hD; exact s139
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 34449300591260901601552714000937103412677110108356075145208125806070581843
                · rw [if_pos hD]; subst hD; exact s140
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 103347901773782704804658142002811310238031330325068225435624377418211745529
              · rw [if_pos h14]
                by_cases hD : r = 39369313031949139487412342050281958513605052552288181089990457761256912601
                · rw [if_pos hD]; subst hD; exact s141
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 118107939095847418462237026150845875540815157656864543269971373283770737803
                · rw [if_pos h16]
                  by_cases hD : r = 103347901773782704804658142002811310238031330325068225435624377418211745529
                  · rw [if_pos hD]; subst hD; exact s142
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 118107939095847418462237026150845875540815157656864543269971373283770737803
                  · rw [if_pos hD]; subst hD; exact s143
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 147201861426457832543434746926004242882369291493005509095474321569339596215139
          · rw [if_pos h10]
            by_cases h12 : r < 18499274417507104160033807418503224532607608128187212352976763557859902449691
            · rw [if_pos h12]
              by_cases h14 : r < 7047107032718895968246809227000470573935304406859584415108291939264987355579
              · rw [if_pos h14]
                by_cases hD : r = 6166424805835701386677935806167741510869202709395737450992254519286634149897
                · rw [if_pos hD]; subst hD; exact s144
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 7047107032718895968246809227000470573935304406859584415108291939264987355579
                · rw [if_pos hD]; subst hD; exact s145
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 21141321098156687904740427681001411721805913220578753245324875817794962066737
              · rw [if_pos h14]
                by_cases hD : r = 18499274417507104160033807418503224532607608128187212352976763557859902449691
                · rw [if_pos hD]; subst hD; exact s146
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 55497823252521312480101422255509673597822824384561637058930290673579707349073
                · rw [if_pos h16]
                  by_cases hD : r = 21141321098156687904740427681001411721805913220578753245324875817794962066737
                  · rw [if_pos hD]; subst hD; exact s147
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 55497823252521312480101422255509673597822824384561637058930290673579707349073
                  · rw [if_pos hD]; subst hD; exact s148
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 26349133195335952025274819699754759475944103177247986128089903560911787722509881
            · rw [if_pos h12]
              by_cases h14 : r < 441605584279373497630304240778012728647107874479016527286422964708018788645417
              · rw [if_pos h14]
                by_cases hD : r = 147201861426457832543434746926004242882369291493005509095474321569339596215139
                · rw [if_pos hD]; subst hD; exact s149
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 441605584279373497630304240778012728647107874479016527286422964708018788645417
                · rw [if_pos hD]; subst hD; exact s150
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 79047399586007856075824459099264278427832309531743958384269710682735363167529643
              · rw [if_pos h14]
                by_cases hD : r = 26349133195335952025274819699754759475944103177247986128089903560911787722509881
                · rw [if_pos hD]; subst hD; exact s151
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 237142198758023568227473377297792835283496928595231875152809132048206089502588929
                · rw [if_pos h16]
                  by_cases hD : r = 79047399586007856075824459099264278427832309531743958384269710682735363167529643
                  · rw [if_pos hD]; subst hD; exact s152
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 237142198758023568227473377297792835283496928595231875152809132048206089502588929
                  · rw [if_pos hD]; subst hD; exact s153
                  · rw [if_neg hD]; rfl

private theorem next_mem {r d : ℕ} {s : State} (h : allowed r s)
    (hd : d ∈ divisors) (hdiv : d ∣ r) (hl : live (advance d s) = true) :
    allowed (r / d) (advance d s) := by
  obtain ⟨hr, hs⟩ := h
  refine ⟨(Nat.div_dvd_of_dvd hdiv).trans hr, ?_⟩
  by_cases h1 : r = 1
  · subst h1
    have hd1 : d = 1 := Nat.dvd_one.mp hdiv
    subst hd1
    simp only [if_true] at hs
    simpa using unit_ne s hs
  · simp only [h1, if_false] at hs
    have H := closed r
    have hne : (tree r).toList.isEmpty = false := by
      cases h' : (tree r).toList with
      | nil => simp [h'] at hs
      | cons _ _ => rfl
    simp only [checkT, hne, Bool.false_or, List.all_eq_true] at H
    have H2 := H d hd
    simp only [hdiv, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at H2
    have H3 := H2 s hs
    simp only [trans, hl, Bool.not_true, Bool.false_or] at H3
    by_cases hq : r / d = 1
    · simp only [hq, if_true, decide_eq_true_eq] at H3 ⊢
      exact H3
    · simp only [hq, if_false] at H3 ⊢
      exact Tree.mem_toList _ _ H3

set_option maxRecDepth 8192 in
private theorem initial : allowed total base := by
  unfold allowed
  decide +kernel

private theorem final_bad : ¬ allowed 1 base := by
  simp [allowed]

private theorem quietBlock (pos : Fin primes.length → Fin 267) :
    ∃ t : ℕ, t < 9 ∧ ∀ j : Fin primes.length, (pos j).val / 17 ≠ t := by
  let used := Finset.univ.image (fun i : Fin primes.length => (pos i).val / 17)
  have size : used.card ≤ 8 := (Finset.card_image_le.trans (by decide))
  by_contra! h
  have sub : Finset.range 9 ⊆ used := by
    intro t ht
    obtain ⟨j,hj⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have := Finset.card_le_card sub
  simp at this
  omega

theorem obstruction (primes_prime : ∀ p ∈ primes, Nat.Prime p) (d : Fin 267 → ℕ) (hprod : (∏ i, d i) = total)
    (xs : ∀ q ∈ ({3,5,11,13,19} : Finset ℕ), ∃ x : Fin 267 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i+1) + 1 = (d i : ZMod q) * x i)) : False := by
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes primes_prime d (hprod.trans (by decide +kernel))
  obtain ⟨t, ht, hquiet⟩ := quietBlock pos
  let s : Fin 267 := ⟨17*t, by omega⟩
  let idx (j : ℕ) : Fin 267 := ⟨(17*t+j)%267, Nat.mod_lt _ (by decide)⟩
  have quiet (j : ℕ) (hj : j < 17) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 17*t+j := by
        change ((17*t+j)%267) = _
        omega
      rw [v] at hh
      omega
    simp [ne]
  rcases xs 3 (by decide) with ⟨a, ha, ea⟩
  rcases xs 5 (by decide) with ⟨b, hb, eb⟩
  rcases xs 11 (by decide) with ⟨c, hc, ec⟩
  rcases xs 13 (by decide) with ⟨g, hg, eg⟩
  rcases xs 19 (by decide) with ⟨e, he, ee⟩
  let X (i : ℕ) : State := (a (idx i), b (idx i), c (idx i), g (idx i), e (idx i))
  have hl (i : ℕ) : live (X i) = true := by simp [live,X,ha,hb,hc,hg,he]
  have step (i : ℕ) : X (i+1) = advance (d (idx i)) (X i) := by
    have succ_idx : idx (i+1) = idx i + 1 := by
      apply Fin.ext
      change (17*t+(i+1))%267 = ((17*t+i)%267+1)%267
      omega
    simp only [X, advance, succ_idx, Prod.mk.injEq]
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [← ea]; ring_nf; rw [show (4 : ZMod 3) = 1 by decide, mul_one]
    · rw [← eb]; ring_nf; rw [show (6 : ZMod 5) = 1 by decide, mul_one]
    · rw [← ec]; ring_nf; rw [show (12 : ZMod 11) = 1 by decide, mul_one]
    · rw [← eg]; ring_nf; rw [show (14 : ZMod 13) = 1 by decide, mul_one]
    · rw [← ee]; ring_nf; rw [show (20 : ZMod 19) = 1 by decide, mul_one]
  have seed : X 0 = base := unitRun_base _ (unitRun_sound X 17 hl (by
    intro j hj
    rw [step j,quiet j hj]))
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k 267, d (idx j)
  have rzero : rem 0 = total := by
    change (∏ j ∈ Finset.Ico 0 267, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin 267, d (s+j) := by rfl
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  have trace (k : ℕ) (hk : k ≤ 267) : allowed (rem k) (X k) := by
    induction k with
    | zero => simpa [rzero,seed] using initial
    | succ k ih =>
      have hk' : k < 267 := by omega
      have eq : rem k = d (idx k) * rem (k+1) := Finset.prod_eq_prod_Ico_succ_bot hk' _
      have dpos : 0 < d (idx k) := by
        by_contra! hz
        have hzero := Finset.prod_eq_zero (Finset.mem_univ (idx k)) (Nat.eq_zero_of_le_zero hz)
        rw [hprod] at hzero
        exact (by decide : total ≠ 0) hzero
      have hm : d (idx k) ∈ divisors := by rw [alloc]; exact mem_divisors pos (idx k)
      have hd : d (idx k) ∣ rem k := ⟨_,eq⟩
      have hl' : live (advance (d (idx k)) (X k)) = true := by rw [← step k]; exact hl _
      have h := next_mem (ih (by omega)) hm hd hl'
      rwa [eq, Nat.mul_div_cancel_left _ dpos, ← step k] at h
  have last := trace 267 (by omega)
  have endx : X 267 = X 0 := by simp [X,idx]
  have endr : rem 267 = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact final_bad last

end Case267

end CountsH3


theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 :=
  CountsH3.join (CountsH3.Case267.obstruction (CountsH3.certified (by decide)))
