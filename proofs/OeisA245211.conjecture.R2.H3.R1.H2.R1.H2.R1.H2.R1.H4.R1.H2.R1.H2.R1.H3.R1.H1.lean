import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Squarefree fixed points with 207, 319 prime factors

For these counts `2^r + 1` has the following prime factors, counted with
multiplicity:

* 207: 3, 3, 3, 19, 139, 2796203, 168749965921, 6113142872404227834840443898241613032969
* 319: 3, 59, 683, 3033169, 121333341977, 169523514238420211, 25925516494438382632167017, 5461859373498087771053790065009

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

namespace CountsH1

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

theorem join (h207 : MultiplierTest 207) (h319 : MultiplierTest 319) :
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro n hs hcard
  rcases hcard with hcard | hcard
  · exact fixed_point_impossible (by decide) h207 hs hcard
  · exact fixed_point_impossible (by decide) h319 hs hcard

end CountsH1
namespace CountsH1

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
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨2796203, 5, [2, 23, 89, 683]⟩,
  ⟨2179, 7, [2, 3, 3, 11, 11]⟩,
  ⟨3033169, 7, [2, 2, 2, 2, 3, 29, 2179]⟩,
  ⟨379, 2, [2, 3, 3, 3, 7]⟩,
  ⟨17921, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7]⟩,
  ⟨121333341977, 3, [2, 2, 2, 7, 11, 29, 379, 17921]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨1709, 3, [2, 2, 7, 61]⟩,
  ⟨587897, 3, [2, 2, 2, 43, 1709]⟩,
  ⟨15285323, 2, [2, 13, 587897]⟩,
  ⟨168749965921, 17, [2, 2, 2, 2, 2, 3, 5, 23, 15285323]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨509, 2, [2, 2, 127]⟩,
  ⟨1019, 2, [2, 509]⟩,
  ⟨61141, 6, [2, 2, 3, 5, 1019]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨1423, 3, [2, 3, 3, 79]⟩,
  ⟨170761, 14, [2, 2, 2, 3, 5, 1423]⟩,
  ⟨1707611, 2, [2, 5, 170761]⟩,
  ⟨169523514238420211, 6, [2, 5, 11, 29, 509, 61141, 1707611]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨149, 2, [2, 2, 37]⟩,
  ⟨1373, 2, [2, 2, 7, 7, 7]⟩,
  ⟨313, 10, [2, 2, 2, 3, 13]⟩,
  ⟨1879, 6, [2, 3, 313]⟩,
  ⟨457, 13, [2, 2, 2, 3, 19]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨9929459, 6, [2, 7, 7, 11, 61, 151]⟩,
  ⟨79435673, 3, [2, 2, 2, 9929459]⟩,
  ⟨158871347, 2, [2, 79435673]⟩,
  ⟨1016458878107, 2, [2, 7, 457, 158871347]⟩,
  ⟨49658082031039379, 2, [2, 13, 1879, 1016458878107]⟩,
  ⟨25925516494438382632167017, 5, [2, 2, 2, 11, 29, 149, 1373, 49658082031039379]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨971, 6, [2, 5, 97]⟩,
  ⟨5827, 2, [2, 3, 971]⟩,
  ⟨69737537, 3, [2, 2, 2, 2, 2, 2, 11, 17, 5827]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨41413, 6, [2, 2, 3, 7, 17, 29]⟩,
  ⟨414131, 2, [2, 5, 41413]⟩,
  ⟨6468726221, 2, [2, 2, 5, 11, 71, 414131]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨739, 3, [2, 3, 3, 41]⟩,
  ⟨2957, 2, [2, 2, 739]⟩,
  ⟨41399, 7, [2, 7, 2957]⟩,
  ⟨2372162701, 11, [2, 2, 3, 5, 5, 191, 41399]⟩,
  ⟨5461859373498087771053790065009, 3, [2, 2, 2, 2, 11, 29, 69737537, 2372162701, 6468726221]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨20857, 10, [2, 2, 2, 3, 11, 79]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨293, 2, [2, 2, 73]⟩,
  ⟨599479, 6, [2, 3, 11, 31, 293]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨619, 2, [2, 3, 103]⟩,
  ⟨1933, 5, [2, 2, 3, 7, 23]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨1951, 3, [2, 3, 5, 5, 13]⟩,
  ⟨2834022601, 17, [2, 2, 2, 3, 3, 3, 5, 5, 269, 1951]⟩,
  ⟨20345907364240363, 2, [2, 3, 619, 1933, 2834022601]⟩,
  ⟨6113142872404227834840443898241613032969, 11, [2, 2, 2, 3, 3, 7, 23, 67, 89, 509, 683, 20857, 599479, 20345907364240363]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem certificates_valid : checkAll certificates [] = true := by decide +kernel
theorem certified {factors : List ℕ}
    (h : factors.all (fun p => (certificates.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound certificates [] (by simp) certificates_valid
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)


end CountsH1

namespace CountsH1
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

namespace Case207

private abbrev primes : List ℕ := [3, 3, 3, 19, 139, 2796203, 168749965921, 6113142872404227834840443898241613032969]
private abbrev total : ℕ := 2^207+1

private def divisors : List ℕ := [1, 3, 9, 19, 27, 57, 139, 171, 417, 513, 1251, 2641, 3753, 7923, 23769, 71307, 2796203, 8388609, 25165827, 53127857, 75497481, 159383571, 388672217, 478150713, 1166016651, 1434452139, 3498049953, 7384772123, 10494149859, 22154316369, 66462949107, 168749965921, 199388847321, 506249897763, 1518749693289, 3206249352499, 4556249079867, 9618748057497, 23456245263019, 28856244172491, 70368735789057, 86568732517473, 211106207367171, 445668659997361, 633318622101513, 1337005979992083, 4011017939976249, 12033053819928747, 471859160958197963, 1415577482874593889, 4246732448623781667, 8965324058205761297, 12740197345871345001, 26895972174617283891, 65588423373189516857, 80687916523851851673, 196765270119568550571, 242063749571555555019, 590295810358705651713, 1246180044090600820283, 1770887431076116955139, 3738540132271802460849, 11215620396815407382547, 33646861190446222147641, 6113142872404227834840443898241613032969, 18339428617212683504521331694724839098907, 55018285851638050513563995084174517296721, 116149714575680328861968434066590647626411, 165054857554914151540691985252523551890163, 348449143727040986585905302199771942879233, 849726859264187669042821701855584211582691, 1045347431181122959757715906599315828637699, 2549180577792563007128465105566752634748073, 3136042293543368879273147719797947485913097, 7647541733377689021385395316700257904244219, 16144810326019565711813612335256100020071129, 22942625200133067064156185950100773712732657, 48434430978058697135440837005768300060213387, 145303292934176091406322511017304900180640161, 435909878802528274218967533051914700541920483, 17093588439245319084464353749594893087627016707, 51280765317735957253393061248784679262881050121, 153842295953207871760179183746354037788643150363, 324778180345661062604822721242302968664913317433, 461526887859623615280537551239062113365929451089, 974334541036983187814468163726908905994739952299, 2376008793055099352740545171193690139180155322273, 2923003623110949563443404491180726717984219856897, 7128026379165298058221635513581070417540465966819, 8769010869332848690330213473542180153952659570691, 21384079137495894174664906540743211252621397900457, 45144167068046887702070358252680112644422951123187, 64152237412487682523994719622229633757864193701371, 135432501204140663106211074758040337933268853369561, 406297503612421989318633224274121013799806560108683, 1031592651388417498465644524300784591137588199449449, 1218892510837265967955899672822363041399419680326049, 3094777954165252495396933572902353773412764598348347, 9284333862495757486190800718707061320238293795045041, 19600260376379932470847245961714907231614175789539531, 27853001587487272458572402156121183960714881385135123, 58800781129139797412541737885144721694842527368618593, 143391378542990032286724588877809058168124759723473411, 176402343387419392237625213655434165084527582105855779, 430174135628970096860173766633427174504374279170420233, 529207030162258176712875640966302495253582746317567337, 1290522406886910290580521299900281523513122837511260699, 2724436192316810613447767188678372105194370434745994809, 3871567220660730871741563899700844570539368512533782097, 8173308576950431840343301566035116315583111304237984427, 24519925730851295521029904698105348946749333912713953281, 73559777192553886563089714094316046840248001738141859843, 2884542466590247174462130615783426776092697536065147642147, 8653627399770741523386391847350280328278092608195442926441, 25960882199312224570159175542050840984834277824586328779323, 54806306865214696314780481699885108745761253185237805200793, 77882646597936673710477526626152522954502833473758986337969, 164418920595644088944341445099655326237283759555713415602379, 400951402856044357250236155593896321876884957513055522258433, 493256761786932266833024335298965978711851278667140246807137, 1202854208568133071750708466781688965630654872539166566775299, 1479770285360796800499073005896897936135553836001420740421411, 3608562625704399215252125400345066896891964617617499700325897, 7618076654264842787754486956284030115660814192748054922910227, 10825687877113197645756376201035200690675893852852499100977691, 22854229962794528363263460868852090346982442578244164768730681, 68562689888383585089790382606556271040947327734732494306192043, 205688069665150755269371147819668813122841983204197482918576129]

set_option maxRecDepth 100000 in
private def t0 : Tree :=
  (.node 21050 (.node 12070 (.node 7289 (.node 4649 (.node 3445 (.node 2774 (.node 2449 (.leaf [2336,2339,2353,2369,2404,2411,2413,2414,2420,2429,2435,2441]) (.node 2594 (.leaf [2449,2456,2464,2474,2494,2516,2519,2525,2534,2569,2584,2591]) (.leaf [2594,2614,2615,2621,2624,2629,2660,2665,2666,2669,2689,2744]))) (.node 2945 (.leaf [2774,2779,2795,2800,2830,2831,2839,2864,2879,2899,2915,2930]) (.node 3080 (.leaf [2945,2954,2969,2990,2999,3010,3011,3028,3035,3041,3065,3070]) (.leaf [3080,3095,3100,3118,3319,3349,3371,3374,3395,3409,3415,3419])))) (.node 3898 (.node 3628 (.leaf [3445,3454,3464,3491,3499,3500,3508,3514,3515,3584,3589,3620]) (.node 3784 (.leaf [3628,3656,3659,3665,3670,3685,3695,3701,3734,3763,3770,3779]) (.leaf [3784,3791,3814,3815,3836,3844,3850,3860,3866,3869,3889,3896]))) (.node 4225 (.node 4016 (.leaf [3898,3904,3905,3928,3929,3934,3940,3949,3959,3979,3994,4000]) (.leaf [4016,4019,4033,4034,4054,4069,4094,4099,4144,4175,4184,4198])) (.node 4549 (.leaf [4225,4234,4273,4274,4279,4289,4484,4489,4504,4514,4525,4526]) (.leaf [4549,4550,4555,4564,4565,4574,4589,4594,4600,4609,4619,4639]))))) (.node 5905 (.node 5144 (.node 4810 (.leaf [4649,4654,4669,4679,4685,4694,4744,4760,4769,4784,4804,4805]) (.node 4940 (.leaf [4810,4813,4825,4834,4835,4879,4894,4904,4910,4919,4924,4939]) (.leaf [4940,4949,4969,4975,5014,5015,5024,5044,5050,5065,5104,5134]))) (.node 5608 (.node 5270 (.leaf [5144,5164,5173,5174,5179,5180,5189,5218,5219,5224,5234,5254]) (.leaf [5270,5279,5474,5504,5519,5540,5555,5564,5575,5584,5585,5590])) (.node 5719 (.leaf [5608,5609,5629,5644,5650,5654,5659,5668,5669,5683,5704,5710]) (.leaf [5719,5720,5728,5749,5774,5794,5815,5818,5830,5839,5846,5869])))) (.node 6389 (.node 6085 (.leaf [5905,5914,5923,5939,5959,5960,5981,5989,6014,6059,6064,6074]) (.node 6254 (.leaf [6085,6089,6100,6124,6134,6140,6199,6223,6229,6230,6244,6245]) (.leaf [6254,6259,6265,6269,6299,6304,6314,6319,6325,6329,6344,6374]))) (.node 6914 (.node 6739 (.leaf [6389,6409,6419,6433,6434,6626,6659,6694,6695,6715,6719,6724]) (.leaf [6739,6745,6754,6763,6764,6794,6806,6814,6829,6839,6859,6904])) (.node 7055 (.leaf [6914,6919,6929,6949,6974,6989,6995,7004,7025,7031,7039,7049]) (.leaf [7055,7069,7075,7084,7090,7094,7120,7169,7190,7211,7220,7280])))))) (.node 9865 (.node 8864 (.node 8114 (.node 7684 (.leaf [7289,7310,7318,7325,7334,7399,7400,7609,7619,7634,7646,7649]) (.node 7885 (.leaf [7684,7694,7715,7729,7744,7750,7774,7811,7825,7849,7850,7859]) (.leaf [7885,7895,7904,7919,7945,7990,7991,8050,8051,8059,8069,8111]))) (.node 8309 (.leaf [8114,8119,8134,8150,8189,8204,8225,8269,8279,8284,8285,8299]) (.node 8441 (.leaf [8309,8314,8315,8344,8350,8351,8359,8368,8374,8389,8396,8404]) (.leaf [8441,8444,8534,8549,8555,8569,8579,8804,8819,8840,8855,8861])))) (.node 9179 (.node 8975 (.leaf [8864,8869,8870,8876,8879,8884,8894,8899,8908,8945,8960,8969]) (.node 9065 (.leaf [8975,8980,8984,9005,9019,9028,9029,9035,9044,9050,9059,9064]) (.leaf [9065,9074,9094,9109,9115,9116,9124,9131,9139,9149,9169,9170]))) (.node 9365 (.node 9259 (.leaf [9179,9184,9185,9199,9200,9208,9214,9215,9229,9230,9236,9239]) (.leaf [9259,9274,9284,9289,9290,9299,9304,9314,9334,9349,9359,9364])) (.node 9754 (.leaf [9365,9379,9394,9404,9424,9434,9469,9499,9524,9530,9539,9569]) (.leaf [9754,9784,9785,9790,9794,9799,9809,9829,9830,9835,9854,9860]))))) (.node 10699 (.node 10285 (.node 9974 (.leaf [9865,9869,9884,9889,9890,9899,9919,9934,9950,9959,9965,9970]) (.node 10054 (.leaf [9974,9994,9995,10009,10010,10019,10024,10033,10034,10039,10040,10046]) (.leaf [10054,10064,10084,10090,10189,10195,10204,10210,10213,10220,10255,10280]))) (.node 10499 (.node 10414 (.leaf [10285,10289,10300,10333,10340,10355,10369,10370,10379,10384,10385,10394]) (.leaf [10414,10421,10429,10435,10444,10451,10453,10454,10489,10490,10495,10498])) (.node 10603 (.leaf [10499,10504,10514,10519,10534,10535,10544,10549,10550,10559,10579,10589]) (.leaf [10603,10610,10616,10619,10624,10634,10654,10660,10664,10669,10679,10684])))) (.node 11279 (.node 11029 (.leaf [10699,10709,10715,10724,10919,10939,10949,10964,10984,11000,11009,11015]) (.node 11164 (.leaf [11029,11044,11045,11054,11074,11084,11090,11096,11119,11129,11149,11150]) (.leaf [11164,11165,11174,11180,11204,11209,11210,11219,11239,11249,11260,11261]))) (.node 11593 (.node 11414 (.leaf [11279,11284,11285,11291,11294,11324,11329,11339,11359,11374,11384,11404]) (.leaf [11414,11450,11456,11458,11479,11480,11485,11494,11515,11525,11539,11569])) (.node 11899 (.leaf [11593,11599,11615,11659,11660,11669,11674,11689,11696,11698,11704,11714]) (.leaf [11899,11905,11909,11936,11954,11981,11984,12004,12019,12035,12044,12064]))))))) (.node 17479 (.node 14560 (.node 13199 (.node 12634 (.node 12194 (.leaf [12070,12100,12101,12103,12109,12139,12140,12149,12169,12179,12184,12185]) (.node 12434 (.leaf [12194,12199,12205,12229,12304,12319,12335,12349,12370,12395,12404,12409]) (.leaf [12434,12448,12505,12509,12515,12539,12565,12569,12584,12599,12605,12614]))) (.node 12754 (.leaf [12634,12659,12664,12665,12679,12695,12701,12704,12725,12734,12739,12749]) (.node 13084 (.leaf [12754,12764,12800,12805,12823,12824,12850,12854,12859,12869,13055,13064]) (.leaf [13084,13091,13099,13105,13109,13129,13139,13145,13154,13159,13183,13189])))) (.node 13751 (.node 13384 (.leaf [13199,13219,13229,13264,13294,13304,13309,13325,13330,13339,13346,13355]) (.node 13565 (.leaf [13384,13385,13394,13399,13424,13439,13459,13484,13505,13510,13519,13529]) (.leaf [13565,13570,13580,13585,13624,13654,13675,13679,13685,13690,13714,13723]))) (.node 14189 (.node 14074 (.leaf [13751,13789,13795,13796,13799,13819,13820,13834,13843,13859,14050,14054]) (.leaf [14074,14084,14090,14099,14125,14134,14149,14150,14164,14165,14179,14180])) (.node 14354 (.leaf [14189,14209,14216,14240,14249,14254,14260,14284,14290,14300,14309,14323]) (.leaf [14354,14383,14420,14425,14428,14449,14456,14473,14494,14500,14504,14555]))))) (.node 15899 (.node 15229 (.node 14669 (.leaf [14560,14570,14575,14576,14579,14584,14590,14594,14614,14639,14644,14659]) (.node 14875 (.leaf [14669,14675,14710,14728,14734,14744,14750,14756,14794,14816,14825,14870]) (.leaf [14875,14879,14909,14924,14954,14969,14974,14983,14989,15014,15199,15223]))) (.node 15544 (.node 15343 (.leaf [15229,15244,15254,15274,15275,15280,15289,15304,15314,15319,15329,15334]) (.leaf [15343,15364,15374,15394,15404,15410,15454,15464,15484,15490,15529,15535])) (.node 15674 (.leaf [15544,15545,15550,15551,15559,15560,15565,15584,15604,15619,15629,15650]) (.leaf [15674,15715,15719,15769,15809,15815,15839,15859,15860,15866,15889,15895])))) (.node 16564 (.node 16271 (.leaf [15899,15934,15994,15995,16004,16189,16204,16211,16219,16234,16264,16265]) (.node 16394 (.leaf [16271,16279,16289,16309,16319,16324,16325,16330,16334,16354,16369,16390]) (.leaf [16394,16399,16429,16435,16459,16466,16474,16481,16489,16495,16525,16541]))) (.node 16939 (.node 16784 (.leaf [16564,16565,16630,16639,16685,16694,16714,16724,16759,16774,16775,16783]) (.leaf [16784,16805,16811,16813,16849,16859,16864,16879,16889,16895,16924,16930])) (.node 17099 (.leaf [16939,16940,16946,16955,16969,17023,17024,17029,17035,17044,17054,17069]) (.leaf [17099,17105,17126,17134,17155,17159,17375,17395,17449,17459,17465,17474])))))) (.node 19783 (.node 18784 (.node 17969 (.node 17629 (.leaf [17479,17489,17516,17519,17533,17540,17546,17564,17584,17585,17615,17624]) (.node 17804 (.leaf [17629,17639,17644,17645,17654,17674,17684,17728,17749,17764,17779,17794]) (.leaf [17804,17809,17819,17839,17860,17870,17884,17894,17914,17924,17945,17965]))) (.node 18449 (.node 18146 (.leaf [17969,17981,18019,18025,18050,18059,18080,18104,18109,18116,18119,18139]) (.leaf [18146,18149,18344,18364,18379,18385,18409,18410,18424,18430,18434,18439])) (.node 18619 (.leaf [18449,18454,18464,18469,18479,18499,18500,18505,18539,18545,18554,18604]) (.leaf [18619,18625,18628,18635,18670,18671,18679,18694,18701,18709,18739,18769])))) (.node 19495 (.node 18994 (.leaf [18784,18830,18839,18851,18869,18874,18880,18904,18905,18935,18965,18974]) (.node 19189 (.leaf [18994,19004,19010,19024,19030,19070,19076,19085,19094,19114,19159,19169]) (.leaf [19189,19190,19199,19205,19210,19214,19259,19270,19289,19294,19304,19489]))) (.node 19616 (.node 19544 (.leaf [19495,19496,19499,19504,19505,19511,19519,19525,19529,19534,19541,19543]) (.leaf [19544,19564,19570,19571,19579,19586,19594,19595,19600,19609,19610,19615])) (.node 19709 (.leaf [19616,19619,19630,19631,19654,19655,19664,19669,19670,19676,19684,19699]) (.leaf [19709,19729,19735,19736,19739,19744,19751,19754,19759,19765,19769,19774]))))) (.node 20284 (.node 20015 (.node 19850 (.leaf [19783,19784,19789,19796,19799,19819,19825,19829,19834,19840,19841,19849]) (.node 19934 (.leaf [19850,19864,19870,19871,19874,19894,19901,19904,19910,19918,19919,19924]) (.leaf [19934,19939,19949,19955,19960,19984,19991,19994,19999,20005,20006,20014]))) (.node 20165 (.node 20095 (.leaf [20015,20029,20030,20036,20039,20059,20069,20074,20081,20084,20089,20090]) (.leaf [20095,20096,20104,20111,20114,20119,20128,20129,20149,20150,20156,20164])) (.node 20239 (.leaf [20165,20170,20171,20179,20180,20185,20194,20204,20224,20225,20231,20234]) (.leaf [20239,20246,20249,20254,20255,20261,20264,20269,20270,20275,20276,20279])))) (.node 20689 (.node 20531 (.leaf [20284,20291,20294,20479,20485,20494,20500,20501,20504,20509,20524,20525]) (.node 20614 (.leaf [20531,20554,20555,20561,20569,20575,20584,20585,20590,20591,20599,20609]) (.leaf [20614,20615,20620,20621,20624,20644,20645,20651,20654,20659,20660,20665]))) (.node 20884 (.node 20770 (.leaf [20689,20695,20696,20719,20726,20734,20741,20744,20749,20750,20756,20764]) (.leaf [20770,20779,20786,20789,20809,20816,20824,20830,20839,20854,20860,20864])) (.node 20974 (.leaf [20884,20885,20905,20906,20908,20909,20914,20915,20935,20939,20953,20954]) (.leaf [20974,20981,20983,20984,20996,20999,21004,21010,21019,21020,21029,21049])))))))) (.node 31225 (.node 25600 (.node 23339 (.node 21874 (.node 21314 (.node 21149 (.leaf [21050,21055,21058,21074,21079,21086,21089,21094,21115,21116,21119,21139]) (.node 21224 (.leaf [21149,21154,21169,21175,21178,21179,21184,21185,21190,21194,21214,21221]) (.leaf [21224,21229,21230,21235,21244,21245,21259,21260,21274,21304,21310,21311]))) (.node 21403 (.leaf [21314,21319,21320,21329,21334,21335,21344,21349,21359,21379,21380,21401]) (.node 21686 (.leaf [21403,21409,21410,21418,21419,21424,21434,21446,21449,21643,21644,21674]) (.leaf [21686,21709,21731,21754,21764,21769,21779,21799,21809,21839,21844,21845])))) (.node 22369 (.node 22004 (.leaf [21874,21889,21899,21914,21919,21934,21944,21964,21970,21974,21994,22000]) (.node 22099 (.leaf [22004,22009,22039,22054,22060,22064,22069,22070,22075,22078,22084,22085]) (.leaf [22099,22100,22108,22109,22204,22220,22274,22294,22316,22324,22340,22349]))) (.node 22889 (.node 22699 (.leaf [22369,22399,22414,22420,22435,22439,22624,22634,22649,22654,22675,22679]) (.leaf [22699,22724,22744,22750,22759,22769,22789,22814,22834,22841,22864,22870])) (.node 23125 (.leaf [22889,22918,22924,22933,22954,22991,23005,23044,23084,23095,23119,23120]) (.leaf [23125,23129,23155,23204,23209,23233,23264,23284,23290,23305,23314,23324]))))) (.node 24521 (.node 23944 (.node 23489 (.leaf [23339,23359,23360,23365,23374,23384,23389,23404,23414,23419,23459,23464]) (.node 23786 (.leaf [23489,23504,23524,23530,23534,23549,23564,23569,23585,23594,23779,23780]) (.leaf [23786,23801,23815,23824,23855,23879,23894,23899,23914,23915,23920,23924]))) (.node 24244 (.node 24119 (.leaf [23944,23959,23969,23984,24019,24034,24049,24064,24074,24079,24089,24109]) (.leaf [24119,24125,24139,24149,24160,24161,24164,24184,24190,24191,24209,24239])) (.node 24439 (.leaf [24244,24254,24274,24289,24296,24299,24305,24325,24349,24380,24389,24394]) (.leaf [24439,24440,24449,24454,24461,24469,24479,24484,24490,24491,24494,24514])))) (.node 25045 (.node 24784 (.leaf [24521,24529,24544,24554,24559,24565,24569,24574,24581,24584,24769,24779]) (.node 24889 (.leaf [24784,24794,24799,24809,24814,24815,24824,24844,24859,24865,24869,24874]) (.leaf [24889,24896,24899,24904,24914,24940,24944,24971,24974,24979,25019,25034]))) (.node 25340 (.node 25174 (.leaf [25045,25054,25070,25075,25079,25099,25109,25115,25120,25121,25144,25145]) (.leaf [25174,25204,25205,25211,25219,25225,25226,25234,25274,25304,25310,25315])) (.node 25445 (.leaf [25340,25346,25348,25364,25384,25394,25406,25409,25429,25436,25438,25439]) (.leaf [25445,25453,25474,25481,25484,25504,25519,25556,25564,25570,25574,25595])))))) (.node 28565 (.node 27029 (.node 26224 (.node 25715 (.leaf [25600,25604,25616,25631,25634,25639,25649,25670,25694,25699,25705,25709]) (.node 26044 (.leaf [25715,25739,25934,25939,25964,25969,25978,25999,26014,26021,26024,26029]) (.leaf [26044,26053,26059,26068,26069,26090,26164,26179,26195,26204,26209,26216]))) (.node 26524 (.leaf [26224,26234,26254,26264,26270,26276,26305,26329,26354,26399,26464,26474]) (.node 26683 (.leaf [26524,26525,26539,26549,26554,26590,26594,26599,26614,26635,26659,26675]) (.leaf [26683,26695,26696,26704,26705,26719,26729,26921,26929,26953,26960,26999])))) (.node 27838 (.node 27364 (.leaf [27029,27034,27088,27134,27154,27160,27169,27184,27199,27295,27299,27340]) (.node 27614 (.leaf [27364,27379,27419,27424,27445,27449,27554,27574,27575,27584,27589,27595]) (.leaf [27614,27625,27629,27649,27674,27694,27704,27749,27761,27779,27794,27829]))) (.node 28324 (.node 28174 (.leaf [27838,27839,27854,27884,28069,28076,28105,28114,28124,28144,28159,28169]) (.leaf [28174,28183,28189,28190,28196,28198,28199,28204,28214,28234,28274,28309])) (.node 28424 (.leaf [28324,28334,28354,28355,28361,28364,28369,28370,28376,28379,28399,28414]) (.leaf [28424,28429,28439,28451,28454,28474,28475,28489,28519,28529,28534,28544]))))) (.node 29899 (.node 29204 (.node 28738 (.leaf [28565,28579,28585,28603,28615,28616,28639,28645,28661,28699,28729,28735]) (.node 29096 (.leaf [28738,28759,28769,28804,28813,28819,28834,28835,28849,29060,29065,29075]) (.leaf [29096,29104,29110,29114,29149,29159,29164,29173,29179,29189,29195,29203]))) (.node 29659 (.node 29425 (.leaf [29204,29279,29308,29324,29339,29344,29350,29354,29360,29366,29389,29390]) (.leaf [29425,29486,29503,29504,29509,29524,29530,29531,29564,29593,29599,29654])) (.node 29794 (.leaf [29659,29665,29666,29680,29695,29719,29725,29729,29743,29744,29749,29750]) (.leaf [29794,29795,29800,29801,29809,29839,29860,29863,29864,29884,29890,29894])))) (.node 30475 (.node 30025 (.leaf [29899,29909,29921,29924,29930,29935,29939,29974,29984,29995,30010,30019]) (.node 30359 (.leaf [30025,30028,30029,30214,30215,30220,30224,30239,30244,30254,30334,30349]) (.leaf [30359,30379,30394,30395,30409,30410,30416,30424,30425,30454,30455,30469]))) (.node 30715 (.node 30584 (.leaf [30475,30479,30484,30499,30500,30514,30524,30544,30551,30559,30574,30580]) (.leaf [30584,30595,30619,30629,30644,30649,30664,30679,30686,30689,30709,30710])) (.node 30911 (.leaf [30715,30724,30730,30764,30829,30850,30874,30881,30884,30904,30905,30910]) (.leaf [30911,30914,30920,30929,30949,30974,30995,31019,31205,31210,31214,31219]))))))) (.node 35764 (.node 33359 (.node 32045 (.node 31675 (.node 31375 (.leaf [31225,31234,31244,31249,31255,31279,31294,31324,31334,31339,31349,31369]) (.node 31504 (.leaf [31375,31399,31408,31414,31421,31444,31453,31454,31460,31474,31489,31495]) (.leaf [31504,31514,31535,31544,31550,31556,31565,31615,31634,31639,31645,31654]))) (.node 31780 (.leaf [31675,31679,31699,31700,31709,31714,31729,31739,31744,31745,31754,31774]) (.node 31915 (.leaf [31780,31784,31790,31805,31810,31820,31825,31834,31844,31864,31879,31910]) (.leaf [31915,31916,31919,31939,31940,31964,31978,31979,31999,32009,32038,32039])))) (.node 32525 (.node 32164 (.leaf [32045,32054,32069,32074,32104,32105,32114,32128,32129,32135,32144,32159]) (.node 32440 (.leaf [32164,32174,32366,32374,32383,32396,32399,32404,32405,32410,32434,32435]) (.leaf [32440,32444,32449,32459,32464,32470,32473,32479,32488,32494,32504,32524]))) (.node 32788 (.node 32659 (.leaf [32525,32539,32554,32569,32579,32599,32608,32614,32623,32629,32644,32645]) (.leaf [32659,32666,32669,32689,32699,32704,32719,32725,32734,32764,32779,32785])) (.node 33029 (.leaf [32788,32794,32804,32809,32810,32819,32830,32890,32905,32929,32953,32954]) (.leaf [33029,33034,33055,33059,33064,33070,33073,33074,33094,33119,33139,33160]))))) (.node 34685 (.node 33895 (.node 33554 (.leaf [33359,33394,33395,33461,33469,33470,33479,33490,33494,33520,33529,33553]) (.node 33709 (.leaf [33554,33560,33566,33569,33589,33598,33614,33620,33625,33628,33643,33658]) (.leaf [33709,33724,33733,33755,33760,33784,33793,33799,33824,33868,33874,33884]))) (.node 34226 (.node 34120 (.leaf [33895,33944,33971,34010,34019,34046,34054,34055,34063,34085,34108,34109]) (.leaf [34120,34129,34138,34144,34151,34154,34183,34184,34198,34199,34214,34220])) (.node 34594 (.leaf [34226,34250,34274,34304,34309,34319,34504,34514,34534,34544,34579,34585]) (.leaf [34594,34609,34615,34619,34624,34634,34639,34640,34649,34669,34670,34679])))) (.node 35144 (.node 34811 (.leaf [34685,34699,34709,34715,34721,34744,34754,34759,34769,34789,34804,34805]) (.node 34954 (.leaf [34811,34814,34834,34844,34849,34864,34870,34879,34889,34909,34934,34939]) (.leaf [34954,34969,34979,35005,35006,35039,35044,35045,35054,35075,35099,35140]))) (.node 35519 (.node 35255 (.leaf [35144,35165,35174,35186,35189,35200,35204,35210,35216,35240,35246,35254]) (.leaf [35255,35264,35270,35275,35284,35291,35294,35299,35309,35495,35509,35516])) (.node 35614 (.leaf [35519,35524,35534,35545,35546,35569,35570,35575,35579,35584,35599,35605]) (.leaf [35614,35621,35623,35639,35659,35665,35704,35710,35734,35740,35749,35759])))))) (.node 38419 (.node 37076 (.node 36374 (.node 36014 (.leaf [35764,35794,35824,35834,35861,35875,35929,35930,35936,35989,36004,36010]) (.node 36229 (.leaf [36014,36019,36070,36080,36104,36134,36154,36161,36164,36179,36190,36194]) (.leaf [36229,36239,36254,36259,36269,36274,36289,36296,36299,36329,36359,36364]))) (.node 36794 (.node 36679 (.leaf [36374,36394,36404,36409,36419,36424,36434,36439,36449,36464,36649,36664]) (.leaf [36679,36686,36689,36694,36724,36725,36739,36749,36760,36769,36784,36785])) (.node 36899 (.leaf [36794,36814,36815,36821,36824,36836,36844,36854,36860,36869,36889,36890]) (.leaf [36899,36905,36920,36949,36958,36959,36989,36994,37025,37055,37064,37070])))) (.node 37715 (.node 37264 (.leaf [37076,37091,37094,37099,37114,37124,37145,37175,37181,37190,37234,37244]) (.node 37424 (.leaf [37264,37265,37271,37279,37286,37309,37315,37319,37349,37354,37394,37405]) (.leaf [37424,37439,37445,37451,37454,37639,37649,37655,37669,37679,37684,37714]))) (.node 38051 (.node 37841 (.leaf [37715,37729,37730,37738,37754,37759,37774,37775,37784,37804,37814,37826]) (.leaf [37841,37844,37850,37879,37900,37904,37910,37915,37946,37949,37976,37994])) (.node 38263 (.leaf [38051,38074,38090,38099,38156,38174,38186,38189,38225,38240,38254,38260]) (.leaf [38263,38299,38306,38315,38321,38330,38335,38344,38354,38374,38384,38404]))))) (.node 39583 (.node 39095 (.node 38591 (.leaf [38419,38429,38434,38444,38474,38479,38500,38504,38519,38561,38564,38579]) (.node 38939 (.leaf [38591,38594,38605,38609,38794,38800,38804,38819,38825,38830,38834,38924]) (.leaf [38939,38959,38969,38975,38981,38984,38996,38999,39034,39064,39079,39094]))) (.node 39304 (.node 39221 (.leaf [39095,39101,39104,39124,39125,39131,39139,39140,39154,39169,39199,39214]) (.leaf [39221,39224,39229,39230,39239,39244,39259,39265,39268,39269,39289,39299])) (.node 39460 (.leaf [39304,39334,39365,39389,39394,39404,39409,39410,39424,39430,39434,39454]) (.leaf [39460,39475,39494,39499,39529,39544,39545,39553,39554,39559,39560,39574])))) (.node 40154 (.node 39860 (.leaf [39583,39589,39596,39599,39784,39785,39794,39814,39821,39829,39835,39859]) (.node 40000 (.leaf [39860,39869,39874,39875,39889,39919,39920,39929,39949,39970,39986,39989]) (.leaf [40000,40001,40048,40064,40069,40079,40084,40094,40114,40123,40129,40136]))) (.node 40450 (.node 40289 (.leaf [40154,40189,40199,40204,40219,40235,40249,40255,40258,40259,40280,40286]) (.leaf [40289,40295,40301,40334,40360,40370,40384,40399,40405,40409,40424,40444])) (.node 40619 (.leaf [40450,40496,40499,40519,40520,40526,40544,40550,40555,40558,40579,40589]) (.leaf [40619,40649,40664,40693,40709,40715,40739])))))))))

set_option maxRecDepth 100000 in
private def t1 : Tree :=
  (.node 20938 (.node 12508 (.node 6074 (.node 3404 (.leaf [2441,2456,2516,2578,2585,2624,2668,2780,2861,2938,3044,3065]) (.node 4078 (.leaf [3404,3455,3464,3530,3614,3626,3656,3659,3665,3911,3989,4055]) (.leaf [4078,4250,4265,4273,4678,4820,4940,5189,5548,5669,5684,5939]))) (.node 8516 (.node 7310 (.leaf [6074,6164,6419,6716,6794,6926,6929,7025,7130,7229,7250,7303]) (.leaf [7310,7331,7355,7363,7394,7619,7648,8126,8144,8300,8399,8405])) (.node 9959 (.leaf [8516,8563,8819,8870,8960,9005,9133,9200,9350,9794,9830,9950]) (.leaf [9959,10004,10019,10370,10514,10535,10610,10625,11084,11210,11368,12478])))) (.node 18478 (.node 16453 (.node 14578 (.leaf [12508,12569,12689,12839,13064,13273,13319,13484,14159,14189,14218,14339]) (.leaf [14578,14668,14669,14803,15251,15404,15748,15808,15815,15899,16198,16273])) (.node 17489 (.leaf [16453,16454,16790,16858,16933,16934,16946,17030,17143,17383,17384,17459]) (.leaf [17489,17638,17639,17684,17729,17789,17924,17960,18149,18335,18350,18434]))) (.node 19993 (.node 19573 (.leaf [18478,18575,18749,18958,18965,19003,19070,19124,19205,19511,19520,19544]) (.leaf [19573,19631,19676,19708,19738,19745,19754,19858,19901,19933,19940,19949])) (.node 20188 (.leaf [19993,20009,20023,20030,20039,20081,20084,20105,20128,20158,20165,20171]) (.leaf [20188,20203,20246,20495,20503,20510,20623,20651,20660,20720,20861,20893]))))) (.node 29173 (.node 25190 (.node 23201 (.node 21899 (.leaf [20938,20945,21029,21086,21118,21193,21314,21401,21403,21410,21418,21431]) (.leaf [21899,21905,22078,22243,22250,22273,22274,22304,22648,22805,23129,23135])) (.node 24208 (.leaf [23201,23203,23219,23414,23458,23504,23795,23893,23983,24118,24119,24155]) (.leaf [24208,24305,24380,24455,24463,24479,24553,24770,24845,24898,24980,25115]))) (.node 26954 (.node 25595 (.leaf [25190,25220,25265,25274,25304,25379,25460,25505,25513,25535,25550,25565]) (.leaf [25595,25610,25679,25730,25963,25964,26098,26384,26399,26443,26615,26945])) (.node 28265 (.leaf [26954,27200,27425,27464,27545,27590,27629,27815,27823,28093,28169,28199]) (.leaf [28265,28318,28319,28379,28439,28573,28640,28679,28685,28784,29105,29114])))) (.node 35294 (.node 31970 (.node 30215 (.leaf [29173,29195,29255,29339,29660,29675,29720,29735,29825,29848,29900,29923]) (.leaf [30215,30299,30545,30740,30929,31244,31385,31514,31745,31798,31835,31904])) (.node 34145 (.leaf [31970,32129,32414,32504,32533,32699,32909,33020,33119,33725,33898,34109]) (.leaf [34145,34153,34288,34514,34595,34694,34769,34844,34934,34955,35006,35174]))) (.node 37811 (.node 36869 (.leaf [35294,35549,35639,35744,35998,36134,36239,36359,36365,36689,36703,36791]) (.leaf [36869,37063,37064,37079,37108,37124,37153,37319,37424,37679,37724,37769])) (.node 38975 (.leaf [37811,37820,37946,37994,38156,38249,38405,38420,38444,38474,38540,38591]) (.leaf [38975,39260,39373,39388,40145,40303]))))))

set_option maxRecDepth 100000 in
private def t2 : Tree :=
  (.node 22679 (.node 11485 (.node 6628 (.node 4258 (.node 3404 (.node 2639 (.leaf [2338,2339,2369,2413,2435,2455,2458,2473,2501,2570,2614,2629]) (.node 2995 (.leaf [2639,2683,2750,2774,2848,2860,2869,2878,2879,2909,2938,2965]) (.leaf [2995,3010,3013,3040,3043,3085,3089,3104,3134,3319,3325,3359]))) (.node 3730 (.leaf [3404,3415,3454,3463,3505,3514,3538,3539,3590,3629,3655,3659]) (.node 3994 (.leaf [3730,3764,3790,3793,3814,3823,3845,3854,3869,3929,3940,3988]) (.leaf [3994,4003,4010,4084,4099,4105,4153,4154,4184,4198,4225,4228])))) (.node 5263 (.node 4745 (.leaf [4258,4274,4289,4489,4514,4528,4529,4558,4603,4609,4619,4649]) (.node 5021 (.leaf [4745,4769,4828,4844,4855,4904,4919,4945,4978,4994,5008,5020]) (.leaf [5021,5024,5045,5050,5069,5083,5144,5164,5173,5179,5209,5219]))) (.node 5833 (.leaf [5263,5269,5519,5575,5578,5599,5644,5653,5665,5743,5759,5803]) (.node 6055 (.leaf [5833,5834,5906,5914,5920,5969,5983,6005,6014,6040,6043,6049]) (.leaf [6055,6073,6089,6100,6155,6164,6250,6313,6328,6334,6401,6419]))))) (.node 9074 (.node 7775 (.node 7031 (.leaf [6628,6659,6695,6760,6794,6809,6835,6884,6920,6970,6989,7000]) (.node 7301 (.leaf [7031,7049,7054,7075,7084,7093,7138,7228,7244,7249,7259,7289]) (.leaf [7301,7363,7375,7400,7424,7633,7661,7690,7694,7715,7723,7744]))) (.node 8218 (.leaf [7775,7784,7798,7819,7855,7874,7904,7915,8113,8114,8179,8203]) (.node 8480 (.leaf [8218,8239,8279,8299,8324,8354,8383,8395,8414,8444,8464,8474]) (.leaf [8480,8515,8518,8534,8549,8554,8569,8579,8800,8875,8878,8893])))) (.node 10258 (.node 9380 (.leaf [9074,9100,9103,9118,9139,9145,9194,9199,9215,9259,9299,9304]) (.node 9928 (.leaf [9380,9385,9445,9478,9499,9538,9553,9763,9775,9784,9829,9854]) (.leaf [9928,9934,9940,9943,9949,9959,9973,10030,10063,10139,10210,10250]))) (.node 10630 (.leaf [10258,10270,10274,10360,10378,10393,10438,10451,10498,10540,10558,10588]) (.node 11263 (.leaf [10630,10660,10919,10939,10949,10990,11038,11039,11180,11210,11239,11240]) (.leaf [11263,11320,11338,11339,11369,11374,11384,11404,11410,11411,11443,11479])))))) (.node 15643 (.node 13435 (.node 12535 (.node 11999 (.leaf [11485,11519,11599,11614,11684,11698,11909,11923,11938,11953,11954,11984]) (.node 12268 (.leaf [11999,12070,12100,12104,12179,12190,12191,12193,12194,12229,12250,12253]) (.leaf [12268,12284,12319,12340,12355,12358,12403,12433,12440,12491,12494,12530]))) (.node 12815 (.leaf [12535,12559,12590,12599,12643,12679,12733,12734,12763,12775,12778,12808]) (.node 13105 (.leaf [12815,12829,12838,12853,12865,13054,13075,13078,13079,13085,13094,13100]) (.leaf [13105,13106,13109,13139,13168,13180,13264,13270,13273,13295,13319,13394])))) (.node 14614 (.node 13724 (.leaf [13435,13465,13499,13514,13525,13558,13559,13604,13639,13669,13685,13694]) (.node 14219 (.leaf [13724,13754,13769,13814,13834,14053,14054,14125,14135,14164,14170,14173]) (.leaf [14219,14230,14249,14285,14291,14329,14339,14350,14413,14488,14519,14593]))) (.node 14915 (.leaf [14614,14615,14638,14653,14680,14744,14759,14789,14819,14869,14879,14909]) (.node 15313 (.leaf [14915,14983,14984,14989,14999,15014,15208,15220,15238,15298,15299,15305]) (.leaf [15313,15328,15329,15371,15385,15389,15446,15463,15539,15551,15574,15629]))))) (.node 17774 (.node 16804 (.node 16243 (.leaf [15643,15694,15695,15704,15718,15724,15734,15865,15899,15970,16199,16210]) (.node 16630 (.leaf [16243,16244,16273,16289,16303,16309,16363,16390,16394,16483,16534,16573]) (.leaf [16630,16634,16648,16660,16664,16694,16709,16724,16735,16759,16768,16790]))) (.node 17054 (.leaf [16804,16814,16829,16855,16858,16859,16864,16961,16994,17023,17038,17044]) (.node 17399 (.leaf [17054,17059,17099,17113,17114,17149,17155,17159,17353,17354,17369,17395]) (.leaf [17399,17419,17470,17473,17474,17515,17519,17609,17621,17680,17683,17704])))) (.node 19120 (.node 18104 (.leaf [17774,17803,17804,17819,17869,17879,17965,18010,18028,18040,18086,18094]) (.node 18640 (.leaf [18104,18139,18349,18355,18374,18389,18449,18523,18529,18554,18614,18619]) (.leaf [18640,18703,18769,18835,18839,18884,18929,18958,18959,19000,19031,19108]))) (.node 22061 (.node 21688 (.leaf [19120,19184,19198,19199,19213,19214,19244,19259,19304,21644,21658,21674]) (.leaf [21688,21689,21764,21770,21820,21823,21913,21914,21985,22003,22045,22049])) (.node 22303 (.leaf [22061,22064,22069,22076,22084,22139,22153,22159,22181,22240,22250,22258]) (.leaf [22303,22304,22318,22339,22349,22369,22378,22429,22630,22633,22640,22669]))))))) (.node 32050 (.node 27119 (.node 25078 (.node 23800 (.node 22889 (.leaf [22679,22735,22750,22759,22810,22829,22840,22873,22874,22880,22885,22888]) (.node 23314 (.leaf [22889,22903,22918,22930,22975,22994,23050,23174,23240,23248,23294,23308]) (.leaf [23314,23339,23359,23384,23405,23410,23429,23470,23488,23500,23504,23570]))) (.node 24325 (.leaf [23800,23819,23833,23908,24058,24133,24149,24190,24209,24224,24245,24289]) (.node 24490 (.leaf [24325,24328,24359,24374,24388,24403,24409,24415,24439,24440,24445,24469]) (.leaf [24490,24521,24581,24583,24790,24874,24914,24944,24973,24989,25015,25061])))) (.node 26164 (.node 25364 (.leaf [25078,25099,25114,25138,25174,25180,25271,25273,25274,25300,25348,25363]) (.node 25633 (.leaf [25364,25390,25408,25435,25444,25465,25514,25543,25603,25609,25615,25630]) (.leaf [25633,25634,25646,25723,25963,25979,26000,26021,26054,26095,26099,26129]))) (.node 26374 (.leaf [26164,26173,26179,26185,26189,26218,26233,26264,26270,26278,26360,26368]) (.node 26699 (.leaf [26374,26425,26473,26503,26519,26530,26564,26594,26635,26684,26689,26698]) (.leaf [26699,26713,26714,26944,26954,26968,26995,27010,27028,27040,27044,27115]))))) (.node 29654 (.node 28375 (.node 27460 (.leaf [27119,27133,27179,27184,27221,27224,27259,27274,27418,27419,27445,27448]) (.node 27859 (.leaf [27460,27463,27464,27515,27529,27628,27688,27703,27748,27749,27763,27794]) (.leaf [27859,27869,27883,27884,28109,28124,28144,28214,28235,28274,28286,28340]))) (.node 28730 (.leaf [28375,28408,28409,28445,28496,28499,28529,28535,28570,28586,28604,28660]) (.node 29246 (.leaf [28730,28768,28784,28840,28864,29099,29135,29143,29144,29180,29230,29234]) (.leaf [29246,29315,29335,29338,29365,29399,29488,29500,29519,29534,29579,29590])))) (.node 30664 (.node 29990 (.leaf [29654,29683,29684,29698,29759,29774,29819,29890,29894,29924,29969,29984]) (.node 30329 (.leaf [29990,29999,30010,30011,30029,30214,30220,30245,30254,30268,30295,30305]) (.leaf [30329,30335,30358,30385,30386,30404,30469,30479,30514,30568,30620,30644]))) (.node 31375 (.node 30895 (.leaf [30664,30670,30679,30680,30719,30724,30763,30790,30814,30835,30850,30880]) (.leaf [30895,30914,30950,30955,30974,31019,31210,31225,31229,31244,31294,31334])) (.node 31813 (.leaf [31375,31421,31451,31460,31483,31498,31573,31574,31649,31709,31723,31739]) (.leaf [31813,31814,31828,31843,31918,31945,31949,31955,31964,31985,32039,32044])))))) (.node 36649 (.node 34280 (.node 33359 (.node 32563 (.leaf [32050,32053,32066,32129,32143,32156,32158,32159,32398,32413,32470,32473]) (.node 32804 (.leaf [32563,32564,32578,32579,32654,32665,32699,32713,32740,32743,32744,32771]) (.leaf [32804,32830,32854,32860,32864,32899,32954,32968,33043,33058,33103,33358]))) (.node 33658 (.leaf [33359,33389,33404,33523,33550,33554,33568,33589,33596,33598,33614,33634]) (.node 33934 (.leaf [33658,33659,33694,33716,33719,33755,33779,33853,33854,33880,33884,33898]) (.leaf [33934,33958,33980,33989,34109,34144,34174,34175,34183,34229,34255,34274])))) (.node 35545 (.node 34844 (.leaf [34280,34318,34319,34528,34534,34543,34544,34679,34709,34814,34835,34843]) (.node 35129 (.leaf [34844,34859,34874,34889,34915,34919,35006,35009,35051,35080,35084,35114]) (.leaf [35129,35134,35174,35203,35204,35219,35246,35279,35494,35500,35504,35534]))) (.node 35965 (.leaf [35545,35578,35579,35590,35609,35623,35666,35803,35834,35908,35950,35953]) (.node 36238 (.leaf [35965,35998,36013,36043,36080,36095,36103,36119,36125,36164,36184,36230]) (.leaf [36238,36284,36320,36328,36359,36365,36370,36374,36403,36415,36434,36464]))))) (.node 38474 (.node 37405 (.node 36868 (.leaf [36649,36656,36659,36670,36688,36700,36703,36734,36749,36764,36790,36824]) (.node 37100 (.leaf [36868,36898,36913,36914,36920,36944,36988,36989,37003,37015,37019,37094]) (.leaf [37100,37108,37109,37198,37225,37229,37273,37274,37285,37333,37345,37364]))) (.node 37859 (.leaf [37405,37423,37648,37649,37694,37720,37754,37765,37784,37835,37844,37858]) (.node 38135 (.leaf [37859,37885,37895,37915,37918,37919,37934,37984,37990,37993,38069,38105]) (.leaf [38135,38143,38158,38170,38173,38263,38344,38354,38374,38419,38443,38473])))) (.node 39568 (.node 38908 (.leaf [38474,38489,38539,38548,38564,38575,38594,38609,38800,38803,38830,38879]) (.node 39298 (.leaf [38908,38939,38960,38999,39049,39094,39104,39160,39170,39208,39229,39269]) (.leaf [39298,39328,39370,39373,39415,39430,39434,39460,39463,39491,39554,39559]))) (.node 40424 (.node 40063 (.leaf [39568,39583,39589,39598,39599,39794,39823,39904,39925,39929,39973,40000]) (.leaf [40063,40064,40078,40094,40120,40123,40165,40168,40210,40295,40300,40409])) (.node 40684 (.leaf [40424,40483,40495,40499,40570,40573,40579,40588,40589,40618,40639,40663]) (.leaf [40684,40720,40723,40735]))))))))

set_option maxRecDepth 100000 in
private def t3 : Tree :=
  (.node 21775 (.node 10930 (.node 5680 (.node 3520 (.node 2759 (.leaf [2335,2425,2440,2470,2474,2590,2594,2680,2689,2695,2714,2744]) (.leaf [2759,2785,2830,2845,2860,2935,2938,2999,3085,3325,3464,3494])) (.node 4694 (.leaf [3520,3614,3869,3889,4025,4105,4150,4195,4264,4270,4289,4555]) (.node 5209 (.leaf [4694,4760,4814,4915,4976,5020,5066,5095,5104,5155,5171,5185]) (.leaf [5209,5470,5500,5501,5504,5515,5546,5549,5600,5644,5650,5669])))) (.node 8275 (.node 6703 (.leaf [5680,5770,5800,5849,5935,6044,6145,6250,6260,6326,6640,6664]) (.node 7810 (.leaf [6703,6760,6929,7000,7120,7154,7285,7334,7384,7634,7664,7750]) (.leaf [7810,7880,7915,7945,8080,8110,8140,8150,8155,8200,8225,8231]))) (.node 9049 (.leaf [8275,8276,8284,8309,8323,8395,8560,8579,8785,8800,8815,8845]) (.node 10045 (.leaf [9049,9124,9145,9265,9304,9310,9355,9430,9760,9775,10000,10030]) (.leaf [10045,10105,10123,10255,10300,10334,10345,10355,10360,10454,10540,10915]))))) (.node 14579 (.node 12235 (.node 11479 (.leaf [10930,10990,11039,11050,11099,11110,11195,11216,11239,11290,11365,11410]) (.leaf [11479,11494,11530,11590,11605,11681,11699,11939,12034,12074,12088,12089])) (.node 13229 (.leaf [12235,12400,12445,12590,12610,12730,12845,13064,13075,13105,13139,13225]) (.node 13595 (.leaf [13229,13255,13259,13390,13435,13466,13495,13529,13555,13570,13574,13585]) (.leaf [13595,13654,13795,13849,14095,14216,14219,14231,14264,14305,14351,14561])))) (.node 17485 (.node 15494 (.leaf [14579,14665,14680,14908,14950,14959,15010,15014,15235,15250,15325,15410]) (.node 16619 (.leaf [15494,15605,15670,15745,15865,15869,15889,16004,16240,16330,16361,16528]) (.leaf [16619,16645,16660,16705,16784,16795,16825,16979,17090,17159,17380,17435]))) (.node 17966 (.leaf [17485,17515,17591,17645,17654,17680,17695,17714,17756,17869,17894,17920]) (.node 18715 (.leaf [17966,18056,18094,18355,18385,18434,18575,18581,18590,18640,18673,18685]) (.leaf [18715,18716,18805,18850,18880,19034,19045,19049,19094,19120,19210,21685])))))) (.node 30715 (.node 24895 (.node 22420 (.node 22070 (.leaf [21775,21800,21824,21880,21925,21929,21940,21944,21965,21974,22015,22045]) (.leaf [22070,22079,22135,22165,22166,22169,22210,22229,22240,22270,22330,22376])) (.node 23284 (.leaf [22420,22630,22724,22820,22930,22979,22984,23005,23095,23129,23170,23260]) (.node 24055 (.leaf [23284,23374,23399,23410,23450,23500,23584,23855,23860,23861,23905,24044]) (.leaf [24055,24199,24224,24280,24385,24439,24449,24478,24551,24580,24775,24790])))) (.node 27715 (.node 26069 (.leaf [24895,25015,25204,25240,25435,25544,25706,25930,25964,25975,26030,26065]) (.node 27170 (.leaf [26069,26141,26171,26309,26455,26470,26500,26704,26924,26965,26966,27164]) (.leaf [27170,27205,27250,27295,27296,27460,27485,27509,27535,27545,27584,27650]))) (.node 28705 (.leaf [27715,27884,28079,28175,28309,28325,28424,28439,28444,28480,28570,28655]) (.node 29516 (.leaf [28705,28739,28769,28829,29095,29150,29165,29204,29270,29324,29410,29515]) (.leaf [29516,29660,29965,30029,30250,30344,30356,30460,30485,30565,30584,30685]))))) (.node 36010 (.node 33356 (.node 31420 (.leaf [30715,30790,30794,30850,30889,31004,31259,31289,31349,31370,31379,31409]) (.node 32365 (.leaf [31420,31444,31465,31646,31660,31750,31751,31780,31979,31991,32050,32149]) (.leaf [32365,32410,32459,32575,32710,32780,32815,32930,32945,32965,33040,33146]))) (.node 34319 (.leaf [33356,33370,33371,33440,33455,33685,33760,33959,33970,34049,34196,34249]) (.node 35120 (.leaf [34319,34504,34514,34540,34600,34724,34751,34849,34934,34949,34955,34979]) (.leaf [35120,35125,35140,35210,35294,35620,35714,35774,35830,35861,35920,35999])))) (.node 39085 (.node 36895 (.leaf [36010,36130,36245,36281,36370,36433,36649,36689,36775,36779,36794,36869]) (.node 37739 (.leaf [36895,36985,37031,37114,37115,37145,37196,37279,37355,37450,37451,37454]) (.leaf [37739,37745,37855,37940,38189,38234,38264,38795,38830,38834,38875,38924]))) (.node 39865 (.leaf [39085,39089,39161,39224,39239,39265,39295,39400,39460,39569,39790,39839]) (.node 40393 (.leaf [39865,39925,39970,40000,40115,40129,40195,40234,40255,40300,40304,40315]) (.leaf [40393,40451,40529,40570,40585,40640,40706])))))))

set_option maxRecDepth 100000 in
private def t4 : Tree :=
  (.node 20864 (.node 11909 (.node 8020 (.node 5134 (.node 3670 (.node 2998 (.node 2668 (.leaf [2335,2338,2368,2383,2443,2458,2459,2470,2471,2474,2501,2504]) (.leaf [2668,2669,2683,2695,2699,2804,2834,2848,2849,2921,2954,2969])) (.node 3463 (.leaf [2998,2999,3005,3010,3019,3089,3104,3133,3349,3350,3374,3419]) (.leaf [3463,3464,3493,3508,3535,3538,3539,3569,3598,3613,3614,3628]))) (.node 4589 (.node 4085 (.leaf [3670,3673,3731,3824,3854,3859,3928,3940,3941,3955,4030,4079]) (.leaf [4085,4094,4120,4159,4183,4195,4229,4258,4289,4495,4519,4549])) (.node 4814 (.leaf [4589,4600,4618,4619,4670,4679,4694,4739,4754,4769,4784,4813]) (.leaf [4814,4819,4828,4834,4880,4903,4904,4934,4949,4979,5008,5020])))) (.node 6179 (.node 5665 (.node 5264 (.leaf [5134,5143,5158,5170,5173,5174,5188,5189,5218,5239,5248,5263]) (.leaf [5264,5278,5279,5474,5515,5518,5519,5564,5579,5609,5638,5650])) (.node 5914 (.leaf [5665,5684,5729,5755,5758,5759,5770,5774,5818,5819,5830,5869]) (.leaf [5914,5935,5968,6004,6073,6085,6100,6104,6130,6145,6164,6175]))) (.node 6949 (.node 6655 (.leaf [6179,6224,6259,6269,6313,6319,6374,6385,6389,6403,6409,6434]) (.leaf [6655,6659,6674,6719,6733,6748,6764,6794,6839,6881,6919,6929])) (.node 7228 (.leaf [6949,6973,6994,7003,7030,7048,7064,7084,7094,7123,7144,7153]) (.node 7399 (.leaf [7228,7229,7244,7285,7289,7303,7315,7318,7319,7333,7354,7393]) (.leaf [7399,7408,7723,7738,7754,7780,7813,7828,7874,7903,7915,7979])))))) (.node 9505 (.node 8894 (.node 8459 (.node 8248 (.leaf [8020,8023,8054,8080,8084,8128,8158,8159,8189,8230,8233,8240]) (.leaf [8248,8269,8275,8278,8279,8309,8324,8345,8350,8354,8443,8458])) (.node 8815 (.leaf [8459,8473,8485,8518,8539,8548,8563,8579,8765,8788,8795,8804]) (.leaf [8815,8819,8839,8840,8845,8849,8864,8870,8875,8879,8885,8890]))) (.node 9265 (.node 9070 (.leaf [8894,8905,8909,8950,8953,8975,9005,9020,9025,9029,9043,9065]) (.leaf [9070,9073,9074,9104,9115,9118,9124,9134,9140,9194,9200,9208])) (.node 9373 (.leaf [9265,9268,9269,9274,9283,9298,9310,9313,9334,9343,9344,9359]) (.leaf [9373,9374,9388,9404,9433,9445,9449,9455,9463,9464,9475,9479])))) (.node 10495 (.node 10030 (.node 9835 (.leaf [9505,9520,9524,9535,9544,9553,9565,9569,9754,9760,9764,9769]) (.leaf [9835,9839,9854,9869,9884,9899,9920,9928,9940,9970,10004,10015])) (.node 10265 (.leaf [10030,10045,10049,10055,10060,10064,10129,10180,10210,10225,10228,10258]) (.leaf [10265,10289,10295,10334,10364,10379,10393,10394,10444,10445,10460,10469]))) (.node 10724 (.node 10625 (.leaf [10495,10499,10510,10514,10529,10540,10550,10555,10580,10585,10600,10609]) (.leaf [10625,10630,10633,10655,10660,10675,10679,10690,10693,10694,10705,10720])) (.node 11098 (.leaf [10724,10918,10919,10964,10991,10994,11009,11020,11035,11039,11054,11084]) (.node 11459 (.leaf [11098,11114,11129,11159,11204,11219,11249,11263,11324,11360,11380,11384]) (.leaf [11459,11479,11518,11519,11534,11614,11624,11669,11683,11684,11699,11714]))))))) (.node 17459 (.node 14546 (.node 12869 (.node 12449 (.node 12208 (.leaf [11909,11939,11954,12014,12025,12044,12079,12103,12118,12148,12178,12193]) (.leaf [12208,12209,12229,12235,12239,12355,12370,12403,12404,12418,12433,12448])) (.node 12659 (.leaf [12449,12494,12508,12523,12524,12538,12539,12565,12580,12590,12643,12655]) (.leaf [12659,12689,12694,12704,12734,12754,12779,12799,12805,12808,12853,12860]))) (.node 13654 (.node 13195 (.leaf [12869,13063,13064,13078,13093,13094,13108,13138,13139,13168,13180,13183]) (.leaf [13195,13199,13229,13274,13304,13430,13459,13496,13525,13558,13588,13633])) (.node 14059 (.leaf [13654,13675,13678,13693,13736,13754,13814,13829,13849,13858,13859,14054]) (.leaf [14059,14083,14158,14218,14234,14293,14323,14338,14339,14489,14504,14518])))) (.node 15659 (.node 14953 (.node 14756 (.leaf [14546,14549,14570,14576,14593,14614,14653,14680,14710,14719,14743,14755]) (.leaf [14756,14785,14845,14849,14878,14890,14893,14908,14909,14923,14924,14945])) (.node 15509 (.leaf [14953,14968,14969,14983,15013,15014,15209,15220,15254,15314,15343,15374]) (.leaf [15509,15535,15550,15553,15560,15575,15584,15613,15629,15643,15655,15658]))) (.node 16363 (.node 15910 (.leaf [15659,15664,15665,15670,15674,15730,15749,15770,15778,15808,15869,15899]) (.leaf [15910,15913,15973,15988,15989,16004,16195,16198,16264,16274,16334,16354])) (.node 16663 (.leaf [16363,16378,16430,16438,16459,16468,16480,16483,16525,16558,16564,16634]) (.node 16990 (.leaf [16663,16693,16724,16759,16784,16810,16814,16873,16889,16903,16963,16985]) (.leaf [16990,17014,17023,17024,17134,17149,17159,17353,17354,17368,17384,17458])))))) (.node 19739 (.node 18748 (.node 18058 (.node 17780 (.leaf [17459,17473,17489,17549,17608,17683,17698,17699,17713,17714,17729,17774]) (.leaf [17780,17789,17810,17819,17839,17854,17884,17950,18013,18028,18043,18055])) (.node 18448 (.leaf [18058,18088,18103,18104,18118,18124,18148,18340,18344,18389,18418,18434]) (.leaf [18448,18479,18505,18508,18535,18553,18628,18643,18644,18688,18704,18718]))) (.node 19274 (.node 19004 (.leaf [18748,18749,18778,18790,18793,18808,18838,18854,18943,18959,18974,19000]) (.leaf [19004,19024,19030,19045,19048,19094,19168,19169,19199,19210,19214,19270])) (.node 19609 (.leaf [19274,19288,19289,19304,19495,19514,19528,19534,19564,19579,19585,19589]) (.leaf [19609,19624,19654,19661,19663,19678,19679,19684,19699,19708,19709,19738])))) (.node 20059 (.node 19904 (.node 19835 (.leaf [19739,19753,19759,19768,19775,19798,19799,19820,19825,19826,19828,19829]) (.leaf [19835,19840,19841,19844,19855,19856,19870,19873,19874,19900,19901,19903])) (.node 19955 (.leaf [19904,19915,19916,19918,19919,19924,19930,19931,19934,19939,19945,19949]) (.leaf [19955,19960,19964,19991,19994,20000,20005,20009,20020,20021,20029,20038]))) (.node 20291 (.node 20179 (.leaf [20059,20065,20074,20080,20083,20090,20099,20110,20126,20129,20150,20170]) (.leaf [20179,20188,20201,20203,20204,20233,20248,20254,20255,20260,20263,20276])) (.node 20599 (.leaf [20291,20294,20488,20515,20518,20519,20524,20534,20555,20560,20570,20578]) (.node 20771 (.leaf [20599,20606,20608,20623,20653,20654,20669,20675,20729,20743,20759,20764]) (.leaf [20771,20779,20789,20809,20810,20819,20824,20830,20834,20845,20849,20863])))))))) (.node 30715 (.node 25225 (.node 22634 (.node 21325 (.node 21085 (.node 20984 (.leaf [20864,20884,20890,20894,20899,20908,20920,20929,20953,20954,20980,20983]) (.leaf [20984,20989,20995,20999,21004,21010,21025,21028,21029,21055,21059,21071])) (.node 21184 (.leaf [21085,21094,21101,21104,21109,21116,21118,21145,21149,21154,21175,21178]) (.leaf [21184,21194,21214,21220,21236,21239,21244,21269,21284,21304,21313,21314]))) (.node 21899 (.node 21409 (.leaf [21325,21326,21341,21343,21349,21355,21358,21359,21385,21388,21389,21403]) (.leaf [21409,21440,21448,21449,21643,21644,21674,21689,21748,21779,21809,21854])) (.node 22165 (.leaf [21899,21944,21964,21988,22004,22015,22048,22064,22078,22094,22109,22138]) (.leaf [22165,22168,22214,22255,22258,22264,22300,22304,22324,22334,22394,22439])))) (.node 23875 (.node 23219 (.node 22903 (.leaf [22634,22645,22664,22678,22679,22724,22729,22754,22768,22769,22798,22870]) (.leaf [22903,23089,23098,23128,23134,23140,23143,23158,23159,23170,23174,23203])) (.node 23488 (.leaf [23219,23233,23248,23264,23305,23323,23398,23428,23429,23458,23459,23473]) (.leaf [23488,23489,23563,23564,23578,23579,23594,23788,23789,23803,23818,23819]))) (.node 24349 (.node 24148 (.leaf [23875,23908,23953,23954,23984,24029,24044,24089,24110,24118,24133,24134]) (.leaf [24148,24149,24163,24164,24190,24224,24238,24239,24254,24274,24290,24313])) (.node 24568 (.leaf [24349,24355,24380,24454,24460,24463,24464,24479,24523,24539,24553,24554]) (.node 24914 (.leaf [24568,24569,24575,24584,24778,24808,24809,24820,24823,24845,24883,24898]) (.leaf [24914,24943,24964,24974,25049,25055,25064,25079,25123,25153,25184,25205])))))) (.node 28214 (.node 26549 (.node 25705 (.node 25460 (.leaf [25225,25273,25315,25319,25361,25378,25379,25390,25393,25409,25439,25444]) (.leaf [25460,25483,25484,25505,25540,25544,25559,25574,25604,25634,25640,25693])) (.node 26174 (.leaf [25705,25724,25729,25730,25739,25934,26005,26045,26099,26111,26129,26165]) (.leaf [26174,26203,26219,26234,26255,26263,26278,26380,26428,26474,26545,26548]))) (.node 27493 (.node 27040 (.leaf [26549,26593,26668,26675,26698,26705,26729,26930,26965,26968,27014,27029]) (.leaf [27040,27080,27085,27088,27103,27119,27133,27134,27208,27418,27433,27464])) (.node 27839 (.leaf [27493,27494,27538,27575,27605,27625,27655,27719,27748,27749,27779,27791]) (.leaf [27839,27884,28069,28079,28093,28108,28109,28154,28169,28174,28180,28199])))) (.node 29590 (.node 28708 (.node 28573 (.leaf [28214,28274,28318,28409,28423,28424,28438,28439,28499,28543,28544,28564]) (.leaf [28573,28574,28588,28603,28609,28618,28645,28648,28678,28679,28693,28705])) (.node 29173 (.leaf [28708,28744,28754,28768,28769,28834,28843,28858,29069,29074,29098,29143]) (.leaf [29173,29248,29254,29278,29299,29353,29434,29464,29465,29503,29509,29563]))) (.node 29914 (.node 29774 (.leaf [29590,29593,29599,29638,29659,29668,29698,29699,29743,29750,29758,29773]) (.leaf [29774,29794,29800,29803,29804,29833,29848,29855,29863,29864,29893,29894])) (.node 30254 (.leaf [29914,29939,29959,29984,30010,30014,30025,30028,30029,30224,30235,30238]) (.node 30524 (.leaf [30254,30268,30269,30289,30328,30343,30359,30379,30389,30419,30509,30523]) (.leaf [30524,30553,30554,30568,30583,30584,30599,30628,30644,30673,30674,30689]))))))) (.node 35669 (.node 33359 (.node 31918 (.node 31393 (.node 31204 (.leaf [30715,30733,30748,30749,30764,30823,30835,30838,30959,30979,31003,31019]) (.leaf [31204,31214,31225,31244,31286,31304,31324,31339,31349,31378,31379,31384])) (.node 31654 (.leaf [31393,31408,31423,31483,31484,31496,31498,31534,31559,31573,31634,31646]) (.leaf [31654,31699,31751,31798,31813,31825,31828,31864,31874,31900,31904,31915]))) (.node 32494 (.node 32068 (.leaf [31918,31919,31948,31949,31964,31978,31979,32005,32009,32039,32050,32059]) (.leaf [32068,32084,32143,32158,32159,32174,32359,32369,32380,32389,32405,32410])) (.node 32863 (.leaf [32494,32549,32569,32669,32695,32713,32729,32795,32809,32810,32819,32830]) (.leaf [32863,32876,32884,32935,32944,33040,33055,33064,33070,33124,33145,33164])))) (.node 34228 (.node 33874 (.node 33614 (.leaf [33359,33394,33404,33425,33464,33475,33484,33494,33523,33565,33568,33569]) (.leaf [33614,33634,33649,33650,33655,33689,33694,33709,33775,33844,33853,33854])) (.node 34109 (.leaf [33874,33920,33944,34009,34015,34030,34039,34045,34049,34054,34060,34105]) (.leaf [34109,34115,34120,34124,34129,34150,34180,34183,34184,34213,34214,34225]))) (.node 34873 (.node 34589 (.leaf [34228,34258,34265,34288,34303,34309,34319,34513,34514,34525,34544,34559]) (.leaf [34589,34604,34630,34649,34784,34799,34804,34814,34840,34844,34856,34858])) (.node 35128 (.leaf [34873,34874,34885,34888,34940,34979,35038,35039,35080,35084,35105,35120]) (.node 35495 (.leaf [35128,35170,35173,35174,35204,35216,35218,35264,35279,35290,35294,35309]) (.leaf [35495,35504,35518,35533,35545,35549,35594,35600,35639,35659,35665,35668])))))) (.node 38144 (.node 36925 (.node 36268 (.node 36035 (.leaf [35669,35710,35740,35741,35759,35785,35803,35831,35834,35863,35936,35950]) (.leaf [36035,36041,36043,36100,36116,36119,36178,36193,36194,36208,36209,36245])) (.node 36464 (.leaf [36268,36283,36328,36343,36373,36374,36415,36416,36419,36433,36448,36460]) (.leaf [36464,36658,36659,36664,36688,36725,36775,36794,36824,36854,36869,36905]))) (.node 37663 (.node 37249 (.leaf [36925,36944,36959,37003,37019,37064,37079,37105,37120,37124,37183,37189]) (.leaf [37249,37258,37265,37270,37285,37319,37330,37355,37384,37409,37435,37438])) (.node 37814 (.leaf [37663,37669,37690,37694,37721,37723,37753,37765,37769,37783,37784,37813]) (.leaf [37814,37828,37843,37919,37930,37975,38020,38050,38095,38104,38140,38143])))) (.node 39320 (.node 38800 (.node 38354 (.leaf [38144,38173,38174,38189,38233,38240,38260,38263,38299,38330,38338,38345]) (.leaf [38354,38374,38383,38390,38495,38503,38504,38545,38564,38590,38594,38609])) (.node 39134 (.leaf [38800,38809,38818,38834,38894,38939,38969,38998,39050,39074,39104,39130]) (.leaf [39134,39145,39148,39175,39179,39224,39238,39269,39295,39298,39310,39313]))) (.node 40079 (.node 39599 (.leaf [39320,39344,39433,39460,39463,39484,39494,39505,39559,39565,39568,39583]) (.leaf [39599,39790,39794,39823,39824,39839,39910,39913,39914,39929,40049,40063])) (.node 40468 (.leaf [40079,40094,40244,40288,40319,40333,40334,40375,40399,40423,40424,40454]) (.node 40649 (.leaf [40468,40495,40498,40528,40544,40549,40555,40558,40585,40589,40618,40619]) (.leaf [40649,40750])))))))))

set_option maxRecDepth 100000 in
private def t5 : Tree :=
  (.node 21974 (.node 11219 (.node 4859 (.node 2999 (.leaf [2339,2354,2429,2549,2669,2681,2684,2744,2834,2864,2879,2969]) (.leaf [2999,3374,3425,4064,4109,4124,4289,4484,4574,4649,4679,4844])) (.node 7289 (.leaf [4859,4889,5174,5504,5609,6659,6704,6734,6749,6866,6959,6989]) (.node 8579 (.leaf [7289,7409,7619,7649,7784,7979,8039,8069,8084,8219,8249,8309]) (.leaf [8579,8804,9044,9554,9809,9899,10049,10184,10949,11054,11081,11174])))) (.node 15404 (.node 13724 (.leaf [11219,11279,11294,11924,11999,12074,12140,12659,13169,13334,13355,13394]) (.leaf [13724,13814,14129,14174,14219,14264,14474,14579,14804,14969,15014,15299])) (.node 16964 (.leaf [15404,15464,15539,15554,15629,15644,15869,16229,16289,16499,16784,16889]) (.node 18539 (.leaf [16964,17015,17159,17399,17459,17519,17609,17714,17819,17894,18014,18089]) (.leaf [18539,18605,18629,18779,18929,18959,19019,21644,21734,21749,21764,21809]))))) (.node 31814 (.node 26330 (.node 24314 (.leaf [21974,22109,22139,22634,23246,23429,23489,23864,23999,24209,24254,24296]) (.leaf [24314,24494,24584,24899,25109,25319,26009,26096,26129,26189,26219,26309])) (.node 28079 (.leaf [26330,26369,26459,26624,26954,27044,27389,27509,27584,27629,27779,27884]) (.node 29729 (.leaf [28079,28214,28244,28349,28604,28694,28814,28871,29099,29324,29564,29609]) (.leaf [29729,29759,29774,29939,30029,30359,30554,30884,31019,31451,31649,31754])))) (.node 35129 (.node 33119 (.leaf [31814,31910,32039,32459,32471,32489,32534,32579,32699,32744,32999,33074]) (.leaf [33119,33359,33389,33404,33524,34049,34184,34211,34319,34589,34724,34814])) (.node 37259 (.leaf [35129,35534,35909,36029,36095,36254,36284,36689,36779,36989,37109,37226]) (.node 40049 (.leaf [37259,37349,37364,37739,37784,37859,38099,38309,38324,39215,39344,39836]) (.leaf [40049,40244,40319,40454]))))))

set_option maxRecDepth 100000 in
private def t6 : Tree :=
  (.node 22765 (.node 14230 (.node 8854 (.node 5470 (.node 3730 (.node 3065 (.leaf [2335,2339,2350,2365,2380,2410,2429,2470,2624,2905,2945,3044]) (.leaf [3065,3085,3350,3419,3464,3490,3539,3559,3581,3614,3655,3704])) (.node 4105 (.leaf [3730,3790,3791,3820,3835,3850,3854,3865,3911,3940,3955,4064]) (.leaf [4105,4244,4589,4810,4855,4945,4949,4975,5170,5174,5189,5279]))) (.node 6970 (.node 6250 (.leaf [5470,5575,5590,5605,5650,5680,5741,5801,5965,5969,6100,6130]) (.leaf [6250,6269,6329,6725,6733,6745,6764,6815,6839,6881,6955,6959])) (.node 7244 (.leaf [6970,6985,7000,7004,7030,7054,7060,7070,7075,7090,7165,7190]) (.node 8080 (.leaf [7244,7289,7399,7615,7705,7780,7855,7874,7915,7960,8050,8051]) (.leaf [8080,8110,8291,8344,8395,8399,8489,8509,8764,8804,8815,8840]))))) (.node 11084 (.node 10064 (.node 9310 (.leaf [8854,8894,9005,9050,9101,9169,9209,9265,9269,9280,9295,9299]) (.leaf [9310,9340,9349,9370,9400,9455,9469,9475,9760,9830,9950,9959])) (.node 10349 (.leaf [10064,10090,10105,10135,10165,10195,10204,10210,10225,10255,10285,10340]) (.leaf [10349,10385,10460,10514,10540,10550,10580,10610,10709,10714,11005,11039]))) (.node 12400 (.node 11620 (.leaf [11084,11155,11170,11260,11324,11350,11410,11455,11495,11540,11575,11579]) (.leaf [11620,11674,11905,12004,12044,12085,12100,12104,12205,12235,12319,12395])) (.node 12689 (.leaf [12400,12415,12445,12505,12520,12535,12539,12569,12580,12659,12670,12685]) (.node 13480 (.leaf [12689,12700,12704,12745,12760,12770,12824,12850,13064,13175,13394,13435]) (.leaf [13480,13510,13514,13555,13649,13724,13795,13855,13859,14050,14215,14224])))))) (.node 19514 (.node 16319 (.node 15535 (.node 14755 (.leaf [14230,14234,14260,14284,14350,14380,14419,14425,14560,14590,14725,14744]) (.leaf [14755,14830,14834,14884,14909,14969,14980,15205,15220,15250,15455,15460])) (.node 15835 (.leaf [15535,15580,15611,15619,15670,15674,15700,15715,15745,15749,15775,15820]) (.leaf [15835,15874,15895,15989,16195,16210,16229,16240,16270,16301,16310,16315]))) (.node 17915 (.node 16900 (.leaf [16319,16330,16364,16430,16541,16570,16660,16690,16735,16799,16870,16889]) (.leaf [16900,16975,17095,17110,17144,17374,17450,17489,17614,17714,17725,17860])) (.node 18535 (.leaf [17915,17965,17974,18040,18044,18340,18355,18365,18434,18505,18514,18520]) (.node 18970 (.leaf [18535,18550,18554,18580,18595,18610,18625,18640,18685,18715,18835,18929]) (.leaf [18970,19000,19070,19114,19120,19169,19199,19249,19288,19289,19489,19504]))))) (.node 20725 (.node 20080 (.node 19841 (.leaf [19514,19540,19570,19615,19616,19676,19684,19759,19789,19820,19825,19840]) (.leaf [19841,19850,19870,19900,19915,19919,19930,19934,19945,19960,20059,20060])) (.node 20494 (.leaf [20080,20081,20084,20090,20129,20171,20200,20230,20260,20261,20270,20485]) (.leaf [20494,20500,20510,20530,20560,20564,20575,20590,20660,20665,20696,20699]))) (.node 21235 (.node 20909 (.leaf [20725,20764,20786,20809,20815,20816,20830,20840,20845,20860,20890,20899]) (.leaf [20909,20920,20935,20950,21010,21029,21049,21079,21101,21116,21190,21220])) (.node 21419 (.leaf [21235,21236,21265,21325,21340,21341,21355,21385,21400,21401,21409,21415]) (.node 22241 (.leaf [21419,21430,21640,21779,21809,21850,21899,21944,21985,22015,22205,22234]) (.leaf [22241,22244,22270,22439,22630,22645,22660,22675,22705,22706,22720,22750]))))))) (.node 32500 (.node 28180 (.node 25480 (.node 24280 (.node 23260 (.leaf [22765,22811,23005,23006,23065,23140,23155,23170,23200,23215,23230,23240]) (.leaf [23260,23410,23459,23539,23561,23579,23785,23909,24089,24160,24190,24250])) (.node 24944 (.leaf [24280,24295,24310,24325,24400,24415,24479,24520,24565,24794,24805,24940]) (.leaf [24944,24971,25151,25241,25271,25274,25319,25379,25409,25439,25465,25469]))) (.node 26284 (.node 25975 (.leaf [25480,25555,25615,25630,25645,25649,25675,25721,25735,25930,25945,25970]) (.leaf [25975,25979,26050,26065,26110,26125,26140,26185,26200,26234,26255,26279])) (.node 27160 (.leaf [26284,26425,26444,26459,26594,26605,26639,26695,26920,26936,26965,27119]) (.node 27550 (.leaf [27160,27250,27265,27295,27340,27349,27370,27385,27415,27419,27460,27494]) (.leaf [27550,27580,27655,27700,27749,27779,27784,27814,27824,28079,28169,28174]))))) (.node 29773 (.node 29170 (.node 28765 (.leaf [28180,28210,28244,28420,28439,28511,28543,28639,28645,28735,28744,28750]) (.leaf [28765,28810,28819,28840,28855,29065,29080,29095,29099,29110,29140,29155])) (.node 29560 (.leaf [29170,29174,29185,29200,29230,29245,29248,29260,29395,29410,29425,29500]) (.leaf [29560,29575,29590,29605,29635,29650,29654,29669,29680,29725,29740,29759]))) (.node 30913 (.node 30296 (.leaf [29773,29830,29833,29845,29864,29890,29894,29905,29939,30220,30265,30295]) (.leaf [30296,30340,30355,30416,30506,30524,30626,30650,30733,30800,30880,30895])) (.node 31390 (.leaf [30913,30925,30955,31015,31016,31210,31225,31244,31255,31345,31348,31349]) (.node 31775 (.leaf [31390,31490,31495,31499,31510,31540,31579,31615,31661,31675,31706,31750]) (.leaf [31775,31870,31945,31990,32005,32054,32065,32066,32084,32150,32380,32444])))))) (.node 36320 (.node 34100 (.node 33550 (.node 32935 (.leaf [32500,32624,32635,32636,32696,32765,32770,32860,32869,32875,32876,32894]) (.leaf [32935,32965,32980,32995,33040,33071,33160,33394,33490,33494,33524,33535])) (.node 33790 (.leaf [33550,33595,33599,33640,33650,33655,33685,33695,33700,33715,33730,33760]) (.leaf [33790,33805,33820,33854,33880,33925,33944,33985,34009,34039,34045,34060]))) (.node 35020 (.node 34634 (.leaf [34100,34124,34135,34174,34180,34184,34289,34525,34540,34555,34610,34630]) (.leaf [34634,34645,34670,34751,34805,34844,34855,34885,34915,34960,34975,34979])) (.node 35515 (.leaf [35020,35045,35050,35051,35075,35080,35129,35140,35164,35255,35294,35495]) (.node 36025 (.leaf [35515,35540,35635,35639,35675,35710,35800,35831,35875,35965,35995,36010]) (.leaf [36025,36040,36044,36070,36110,36115,36130,36160,36235,36266,36280,36295]))))) (.node 38275 (.node 37195 (.node 36869 (.leaf [36320,36404,36419,36655,36670,36685,36730,36760,36775,36790,36791,36794]) (.leaf [36869,36911,36994,37060,37061,37090,37120,37124,37150,37165,37180,37189])) (.node 37859 (.leaf [37195,37225,37240,37255,37270,37330,37430,37660,37675,37690,37739,37745]) (.leaf [37859,37895,37900,37975,37991,37999,38020,38050,38140,38155,38156,38185]))) (.node 39505 (.node 38969 (.leaf [38275,38399,38404,38474,38504,38545,38564,38579,38584,38800,38875,38939]) (.leaf [38969,39004,39104,39139,39145,39175,39205,39269,39371,39434,39475,39494])) (.node 40094 (.leaf [39505,39550,39565,39599,39791,39794,39865,39925,39929,40055,40079,40090]) (.node 40714 (.leaf [40094,40120,40165,40285,40334,40360,40405,40424,40495,40544,40570,40589]) (.leaf [40714,40720]))))))))

set_option maxRecDepth 100000 in
private def t7 : Tree :=
  (.node 21314 (.node 10919 (.node 6884 (.node 4649 (.node 3404 (.leaf [2339,2369,2384,2414,2429,2444,2459,2594,2774,3329,3359,3374]) (.leaf [3404,3419,3449,3464,3824,4289,4484,4514,4529,4574,4604,4619])) (.node 5654 (.leaf [4649,4679,4694,4739,4769,4784,4814,5144,5174,5474,5504,5564]) (.leaf [5654,5759,5819,6074,6299,6344,6434,6659,6794,6809,6824,6839]))) (.node 9014 (.node 7289 (.leaf [6884,6899,6914,6929,6959,6974,6989,7004,7034,7049,7064,7079]) (.leaf [7289,7334,7619,7694,7949,8579,8864,8894,8939,8954,8969,8984])) (.node 9260 (.leaf [9014,9029,9044,9059,9074,9104,9119,9149,9194,9209,9224,9239]) (.node 10349 (.leaf [9260,9455,9479,9524,9809,9839,9854,9869,9974,10019,10304,10334]) (.leaf [10349,10364,10379,10394,10460,10469,10529,10580,10634,10655,10664,10724]))))) (.node 16979 (.node 12659 (.node 11384 (.leaf [10919,10949,10964,11039,11114,11129,11249,11279,11294,11339,11354,11369]) (.leaf [11384,11519,11579,11609,11624,11669,11699,11714,11909,11939,12569,12599])) (.node 14159 (.leaf [12659,12764,12854,12869,13064,13229,13259,13274,13574,13814,13829,14054]) (.node 15899 (.leaf [14159,14189,14234,14249,14819,14834,14909,15014,15209,15389,15629,15869]) (.leaf [15899,15914,15944,15959,15974,15989,16004,16229,16244,16274,16289,16889])))) (.node 19709 (.node 18959 (.leaf [16979,17159,17684,17729,18014,18029,18104,18149,18344,18434,18584,18869]) (.leaf [18959,19004,19034,19049,19094,19169,19214,19304,19514,19589,19664,19679])) (.node 20279 (.leaf [19709,19739,19784,19934,20039,20114,20159,20174,20189,20204,20234,20249]) (.node 20729 (.leaf [20279,20294,20489,20519,20534,20564,20594,20609,20624,20654,20669,20699]) (.leaf [20729,20759,20774,20789,20846,20984,21059,21101,21104,21194,21236,21269])))))) (.node 30839 (.node 24884 (.node 23204 (.node 22649 (.leaf [21314,21326,21329,21341,21434,21449,21809,21974,22004,22214,22259,22634]) (.leaf [22649,22664,22679,22724,22769,22964,22979,23009,23039,23054,23069,23174])) (.node 24044 (.leaf [23204,23414,23549,23579,23594,23819,23834,23864,23879,23909,23924,23984]) (.leaf [24044,24149,24209,24224,24239,24539,24569,24779,24809,24824,24854,24869]))) (.node 26924 (.node 25574 (.leaf [24884,24899,24914,25184,25304,25319,25364,25469,25484,25529,25544,25559]) (.leaf [25574,25604,25694,25709,25739,26129,26219,26384,26399,26594,26639,26714])) (.node 28274 (.leaf [26924,27014,27164,27326,27419,27434,27464,27494,27614,27749,27884,28169]) (.node 30224 (.leaf [28274,28319,28379,28439,28739,28769,28829,29669,29729,29774,29984,30029]) (.leaf [30224,30554,30584,30599,30629,30644,30689,30749,30764,30794,30809,30824]))))) (.node 35774 (.node 33359 (.node 31979 (.leaf [30839,30929,30959,31424,31484,31514,31559,31664,31709,31904,31919,31964]) (.leaf [31979,32069,32084,32114,32174,32414,32504,32579,32624,32729,32960,33029])) (.node 34139 (.leaf [33359,33404,33650,33944,33959,34019,34034,34049,34064,34094,34109,34124]) (.node 35054 (.leaf [34139,34154,34319,34514,34544,34559,34604,34619,34649,34769,34784,34961]) (.leaf [35054,35084,35174,35204,35261,35264,35294,35669,35699,35714,35741,35759])))) (.node 38234 (.node 36845 (.leaf [35774,35789,35936,36089,36119,36134,36329,36419,36434,36464,36695,36824]) (.leaf [36845,36854,36869,36989,37265,37679,37769,37904,37919,38144,38174,38189])) (.node 38879 (.leaf [38234,38240,38264,38339,38354,38444,38504,38594,38609,38804,38819,38849]) (.node 39539 (.leaf [38879,38894,38909,38924,38939,38969,39014,39074,39134,39164,39179,39494]) (.leaf [39539,39584,39794,39884,39914,40079,40334,40469,40544])))))))

set_option maxRecDepth 100000 in
private def t8 : Tree :=
  (.node 19159 (.node 10301 (.node 5188 (.node 4003 (.leaf [2339,2428,2533,2624,2665,2755,3019,3089,3460,3614,3649,3688]) (.leaf [4003,4024,4198,4249,4259,4528,4588,4610,4754,4843,4984,5141])) (.node 7229 (.leaf [5188,5270,5548,6124,6179,6220,6253,6313,6334,6820,6989,7003]) (.node 8480 (.leaf [7229,7240,7394,8038,8114,8299,8305,8324,8353,8375,8449,8458]) (.leaf [8480,8519,8878,8908,9013,9194,9229,9259,9298,9808,9970,10108])))) (.node 14554 (.node 12754 (.leaf [10301,10435,10558,10693,11158,11654,12259,12469,12505,12524,12568,12574]) (.leaf [12754,12808,12814,13138,13334,13390,13495,13514,13556,14074,14230,14380])) (.node 16309 (.leaf [14554,14623,14630,14675,14713,14734,14758,15004,15223,15299,15898,16289]) (.node 17705 (.leaf [16309,16315,16528,16604,16693,16766,16814,16984,17039,17090,17458,17563]) (.leaf [17705,17968,18010,18014,18544,18770,18835,18845,18859,18955,19034,19108]))))) (.node 32744 (.node 25714 (.node 23488 (.leaf [19159,19241,21760,21821,22394,22435,22624,22754,23173,23224,23299,23365]) (.leaf [23488,23789,23819,23893,23953,24310,24454,24574,24580,25033,25520,25630])) (.node 29135 (.leaf [25714,25979,26185,26233,27028,27044,27154,27283,28120,28739,28768,29069]) (.node 31255 (.leaf [29135,29200,29276,29366,29698,29990,30419,30599,30649,30658,30955,30995]) (.leaf [31255,31280,31420,31424,31615,31618,31978,32059,32126,32488,32563,32579])))) (.node 36670 (.node 34604 (.leaf [32744,33365,33425,33523,33589,33605,33730,33853,33875,34048,34198,34294]) (.leaf [34604,34633,34960,34963,35504,36089,36208,36229,36350,36394,36461,36658])) (.node 38600 (.leaf [36670,37348,37736,37879,38083,38164,38329,38339,38413,38419,38428,38479]) (.node 40279 (.leaf [38600,38824,39133,39299,39401,39598,39989,40070,40154,40165,40228,40240]) (.leaf [40279,40289,40294,40384,40625,40660]))))))

set_option maxRecDepth 100000 in
private def t9 : Tree :=
  (.node 22204 (.node 12814 (.node 7136 (.leaf [2494,2576,3364,3560,3769,3989,4174,4199,6064,6715,6949,7030]) (.leaf [7136,8144,8360,8564,8968,9304,10255,10256,10355,11704,11713,11950])) (.node 16400 (.leaf [12814,13130,13259,14044,14059,14164,14473,14710,15344,15775,15859,16205]) (.leaf [16400,16633,16736,17129,17134,17794,18056,18116,18535,19049,19159,21874]))) (.node 30628 (.node 26989 (.leaf [22204,22729,22979,22985,24979,25204,25630,25699,25945,26395,26419,26924]) (.leaf [26989,27059,27088,27439,27761,28168,28325,28355,28829,28835,29270,30019])) (.node 35774 (.leaf [30628,30794,30844,31469,31489,31654,31915,32834,32974,33679,34250,34555]) (.node 40685 (.leaf [35774,36029,36169,36824,37384,37759,38264,38309,38539,39409,39859,40384]) (.leaf [40685,40744])))))

set_option maxRecDepth 100000 in
private def t10 : Tree :=
  (.leaf [3755,4603,5540,18350,18763,22333,30793,31730,34123,37430,38473])

set_option maxRecDepth 100000 in
private def t11 : Tree :=
  (.node 20644 (.node 12745 (.node 6430 (.node 4753 (.node 4084 (.leaf [2350,2380,2614,2629,2758,2878,2944,3109,3394,3664,3793,3859]) (.leaf [4084,4180,4225,4279,4510,4570,4573,4594,4663,4684,4690,4750])) (.node 5245 (.leaf [4753,4768,4813,4828,4849,4993,5020,5140,5173,5179,5218,5239]) (.node 5995 (.leaf [5245,5248,5263,5278,5500,5563,5629,5713,5728,5734,5833,5938]) (.leaf [5995,6013,6034,6058,6088,6100,6178,6199,6205,6238,6400,6409])))) (.node 9760 (.node 7684 (.leaf [6430,6739,6784,7054,7063,7069,7129,7144,7150,7285,7330,7624]) (.node 8323 (.leaf [7684,7744,7750,7819,7879,7894,7909,7990,8023,8215,8278,8314]) (.leaf [8323,8368,8395,8515,8524,8539,8554,8869,9019,9274,9340,9529]))) (.node 10699 (.leaf [9760,9829,9919,9934,9964,10054,10060,10519,10600,10630,10654,10669]) (.node 11479 (.leaf [10699,10708,10924,10939,11029,11098,11149,11155,11218,11248,11359,11404]) (.leaf [11479,11503,11524,11533,11680,11695,11704,12019,12109,12499,12604,12670]))))) (.node 17488 (.node 14485 (.node 13750 (.leaf [12745,12799,12865,13129,13174,13354,13399,13600,13639,13654,13669,13678]) (.leaf [13750,13759,13819,14074,14089,14134,14209,14230,14284,14314,14353,14479])) (.node 15799 (.leaf [14485,14545,14554,14569,14785,14824,14884,14944,14968,15253,15274,15715]) (.node 16699 (.leaf [15799,15865,15985,15988,16189,16219,16330,16360,16390,16429,16459,16555]) (.leaf [16699,16720,16765,16855,16885,16894,17065,17089,17119,17350,17359,17440])))) (.node 19669 (.node 18475 (.leaf [17488,17515,17545,17758,17779,17854,17860,17944,17959,18040,18055,18103]) (.node 19159 (.leaf [18475,18514,18634,18640,18760,18835,18910,18940,18943,19003,19009,19138]) (.leaf [19159,19195,19210,19294,19489,19510,19519,19540,19588,19594,19630,19660]))) (.node 19849 (.leaf [19669,19684,19690,19705,19708,19735,19744,19759,19774,19780,19795,19834]) (.node 20125 (.leaf [19849,19894,19918,19924,19933,19939,19960,19993,20020,20029,20059,20068]) (.leaf [20125,20149,20164,20170,20230,20509,20554,20569,20575,20584,20590,20623])))))) (.node 29560 (.node 23329 (.node 21235 (.node 20899 (.leaf [20644,20689,20725,20755,20773,20779,20815,20824,20833,20854,20860,20893]) (.leaf [20899,20935,20950,20974,21010,21013,21019,21049,21055,21064,21079,21214])) (.node 21439 (.leaf [21235,21238,21244,21265,21283,21310,21325,21349,21379,21394,21409,21415]) (.node 22654 (.leaf [21439,21709,21754,21769,21835,21838,21898,21925,22015,22138,22294,22315]) (.leaf [22654,22714,22795,22864,22963,23005,23044,23134,23164,23224,23284,23290])))) (.node 26599 (.node 23914 (.leaf [23329,23389,23410,23470,23524,23539,23854,23875,23884,23890,23893,23899]) (.node 25465 (.leaf [23914,23953,24388,24490,24568,24583,24979,25024,25069,25198,25228,25345]) (.leaf [25465,25570,26044,26059,26179,26215,26383,26464,26500,26503,26533,26590]))) (.node 27865 (.leaf [26599,26608,26719,26728,27019,27109,27199,27205,27343,27463,27694,27835]) (.node 28645 (.leaf [27865,27874,28084,28120,28150,28405,28420,28435,28474,28504,28519,28639]) (.leaf [28645,28648,28684,28705,28765,28864,29074,29089,29164,29299,29425,29434]))))) (.node 34765 (.node 31714 (.node 30010 (.leaf [29560,29563,29569,29578,29605,29680,29689,29764,29824,29830,29845,29929]) (.node 30913 (.leaf [30010,30220,30223,30244,30304,30334,30349,30430,30454,30688,30709,30730]) (.leaf [30913,30928,30955,30973,31249,31300,31414,31489,31585,31609,31618,31648]))) (.node 32173 (.leaf [31714,31798,31804,31819,31840,31888,31900,31915,31993,32119,32140,32149]) (.node 33715 (.leaf [32173,32374,32569,32578,32653,32668,32788,32890,33028,33109,33454,33589]) (.leaf [33715,33763,33805,33814,33859,33895,34105,34180,34213,34294,34549,34585])))) (.node 38500 (.node 35908 (.leaf [34765,34813,35005,35119,35215,35239,35275,35284,35599,35830,35845,35860]) (.node 36820 (.leaf [35908,36004,36070,36088,36109,36115,36205,36265,36355,36424,36700,36724]) (.leaf [36820,36919,36934,37024,37183,37255,37285,37735,38164,38299,38440,38479]))) (.node 39964 (.leaf [38500,38599,38815,38830,38908,39148,39319,39340,39373,39409,39859,39889]) (.node 40720 (.leaf [39964,40024,40048,40084,40150,40285,40294,40360,40363,40369,40549,40579]) (.leaf [40720])))))))

set_option maxRecDepth 100000 in
private def t12 : Tree :=
  (.node 22639 (.node 16693 (.node 11509 (.node 7828 (.leaf [2458,2908,2938,3619,4918,5023,5638,6094,6103,7153,7243,7288]) (.leaf [7828,7954,8044,8053,8083,8203,8884,9019,9139,9268,11254,11368])) (.node 13183 (.leaf [11509,11668,11953,12013,12019,12253,12259,12403,12478,12733,12808,13138]) (.leaf [13183,13273,13459,13729,14053,14644,14659,15403,15823,15934,16309,16483]))) (.node 20599 (.node 19609 (.leaf [16693,17014,17029,17158,17479,17863,18418,18433,18514,19024,19528,19603]) (.leaf [19609,19684,19738,19918,19924,19933,20128,20164,20224,20488,20518,20524])) (.node 21268 (.leaf [20599,20623,20698,20728,20734,20809,20848,20908,20923,20938,21028,21223]) (.leaf [21268,21274,21319,21328,21334,21448,21709,21754,21964,22234,22258,22429])))) (.node 29659 (.node 27163 (.node 24913 (.leaf [22639,22813,22933,23149,23164,23893,24118,24289,24358,24454,24883,24889]) (.leaf [24913,25039,25099,25129,25234,25618,25933,26044,26374,26383,26629,27028])) (.node 28774 (.leaf [27163,27508,27589,28078,28114,28168,28249,28348,28399,28414,28534,28564]) (.leaf [28774,29089,29164,29263,29398,29434,29464,29473,29524,29584,29629,29638]))) (.node 33859 (.node 31579 (.leaf [29659,29674,29689,29734,29839,29884,29959,30013,30229,30349,31408,31564]) (.leaf [31579,31663,32113,32563,32764,32773,32869,32989,33139,33373,33523,33793])) (.node 37249 (.leaf [33859,34204,34579,34963,35509,35629,36019,36124,36358,36838,36994,37018]) (.node 38263 (.leaf [37249,37264,37339,37648,37714,37759,37834,37888,38068,38134,38149,38239]) (.leaf [38263,38509,38578,38599,38833,38899,39409]))))))

set_option maxRecDepth 100000 in
private def t13 : Tree :=
  (.node 21229 (.node 16219 (.node 9874 (.leaf [3904,4609,5659,5899,6259,6754,8299,8314,9184,9214,9304,9334]) (.leaf [9874,10054,10159,10519,11449,11524,11704,12169,13069,15304,15334,15544])) (.node 20089 (.leaf [16219,16264,16444,16849,18424,18664,19519,19684,19744,19759,19819,19984]) (.leaf [20089,20164,20224,20494,20554,20569,20584,20614,20674,20689,20929,21139]))) (.node 31249 (.node 24859 (.leaf [21229,21259,21424,21439,21874,21979,22429,23404,23989,24529,24559,24844]) (.leaf [24859,25204,26014,28069,28429,28489,28804,30379,30454,30469,30664,31009])) (.node 37924 (.leaf [31249,31489,31714,32404,32539,32644,34594,34624,34699,34744,35704,37774]) (.leaf [37924,38404,39259,39379,39559,39799,40024,40159,40564]))))

set_option maxRecDepth 100000 in
private def t14 : Tree :=
  (.node 22345 (.node 8929 (.node 6700 (.leaf [2329,2830,2998,3394,3625,4495,4825,4879,5539,6295,6310,6670]) (.leaf [6700,7039,7090,7135,7285,7288,7300,7420,7654,7945,8779,8884])) (.node 15280 (.leaf [8929,9025,10000,10420,10450,11110,11425,13105,13189,13345,13849,14290]) (.leaf [15280,16315,16435,16900,17035,17380,17458,17875,18994,19009,19240,22174]))) (.node 33595 (.node 28159 (.leaf [22345,22675,23395,24160,24934,25105,25354,25459,25954,26374,26473,27328]) (.leaf [28159,29170,29494,29860,29905,30325,30913,31210,31300,31339,32110,33109])) (.node 36295 (.leaf [33595,33715,33730,34060,34225,34714,35035,35044,35200,35269,35995,36004]) (.leaf [36295,36343,36730,37879,38425,38554,38824,39394,39400,39829,40318,40615]))))

set_option maxRecDepth 100000 in
private def t15 : Tree :=
  (.node 12763 (.leaf [3490,3673,3913,4750,4840,5683,8518,9013,9973,10618,11023,12508]) (.node 30268 (.leaf [12763,14125,15898,18808,19123,19210,23050,24400,24778,25945,26008,29080]) (.leaf [30268,31648,32473,33520,33613,33643,35113,35173,35740,40753])))

set_option maxRecDepth 100000 in
private def t16 : Tree :=
  (.node 20164 (.node 13069 (.node 5479 (.leaf [2440,3025,3130,3580,3670,4069,4150,4480,4555,4810,5005,5260]) (.node 10000 (.leaf [5479,5485,5740,6010,6715,6988,7294,8440,9379,9805,9829,9919]) (.leaf [10000,10219,10360,10420,10990,10999,11335,12160,12580,12700,12805,12835]))) (.node 14644 (.leaf [13069,13135,13360,13465,13504,13555,13570,13600,13810,14089,14305,14500]) (.node 18133 (.leaf [14644,14725,14734,15394,15619,15874,16324,16459,16804,17359,17395,17779]) (.leaf [18133,18415,18544,19165,19489,19510,19540,19615,19654,19780,19855,20089])))) (.node 26659 (.node 21169 (.leaf [20164,20269,20554,20575,20584,20665,20779,20899,20905,21025,21070,21145]) (.node 23050 (.leaf [21169,21229,21280,21319,21415,21670,21709,21724,21844,22105,22330,22399]) (.leaf [23050,23335,23470,24199,24220,24460,24874,24880,25480,25675,25690,26455]))) (.node 34114 (.node 29860 (.leaf [26659,27580,27655,28453,28570,28618,28678,28765,29080,29368,29500,29770]) (.leaf [29860,29908,30985,31870,32383,32389,32734,32764,32773,33388,33760,34105])) (.node 37258 (.leaf [34114,34195,34609,35170,35755,36010,36064,36265,36760,36919,36985,37240]) (.leaf [37258,37714,37999,38800,39049])))))

set_option maxRecDepth 100000 in
private def t17 : Tree :=
  (.node 18865 (.leaf [2620,2875,4585,6010,7195,8140,8785,10390,11620,12145,13645,14515]) (.leaf [18865,21655,22210,24130,24940,27880,28120,30880,32965,34540,34690,40225]))

set_option maxRecDepth 100000 in
private def t18 : Tree :=
  (.node 21175 (.node 17353 (.leaf [7318,7633,7828,8218,8443,8890,8983,9388,9505,10135,10525,13063]) (.leaf [17353,18133,18703,18853,19678,19828,19840,19855,20110,20728,20860,21070])) (.node 29803 (.leaf [21175,21343,21748,22153,23578,24898,25618,26428,28183,28408,28618,29698]) (.leaf [29803,30823,30898,31498,31888,32068,34090,35683,36328,38818])))

set_option maxRecDepth 100000 in
private def t19 : Tree :=
  (.node 26999 (.leaf [2699,5069,6749,7709,12284,13244,15329,15644,17369,18374,22829,23864]) (.leaf [26999,28409,31709,31994,32804,35219,36914]))

set_option maxRecDepth 100000 in
private def t20 : Tree :=
  (.node 27040 (.node 19855 (.leaf [4810,7090,10090,12355,12445,13180,14260,15220,15655,15745,15835,19510]) (.leaf [19855,20575,20695,20950,21145,21415,22675,24280,25390,25930,25975,26170])) (.node 33145 (.leaf [27040,27385,28405,28765,29080,29140,29500,29605,30010,30835,31015,32860]) (.leaf [33145,33595,33700,33880,34855,35080,35785,36130,36655,37195])))

set_option maxRecDepth 100000 in
private def t21 : Tree :=
  (.node 23389 (.leaf [3760,6859,8368,11359,11455,11980,12673,12739,15895,17749,17944,22105]) (.node 39295 (.leaf [23389,25120,25459,27160,27694,29524,32500,33028,34765,35914,36913,37354]) (.leaf [39295,39394,39829,39988])))

set_option maxRecDepth 100000 in
private def t22 : Tree :=
  (.node 21944 (.node 11279 (.leaf [4484,4514,4739,5279,6794,8984,9059,9104,9839,10064,10364,11039]) (.leaf [11279,11339,11624,12704,15899,19004,19679,20129,20264,20519,20729,21149])) (.node 34979 (.leaf [21944,22664,23084,24224,24824,24869,25409,25559,30554,30764,31349,34109]) (.leaf [34979,35759,36794,38174,38804])))

set_option maxRecDepth 100000 in
private def t23 : Tree :=
  (.leaf [6073,12253,13393,16948,17029,27679,30508,32104,40129])

set_option maxRecDepth 100000 in
private def t24 : Tree :=
  (.leaf [6304,13339,28474,31249,35104,38104])

set_option maxRecDepth 100000 in
private def t25 : Tree :=
  (.node 21409 (.node 13429 (.node 7394 (.node 4694 (.node 3613 (.node 2779 (.leaf [2353,2381,2449,2534,2609,2624,2695,2698,2713,2749,2764,2770]) (.leaf [2779,2876,2944,3029,3073,3319,3334,3415,3484,3493,3499,3584])) (.node 4226 (.leaf [3613,3845,3865,3935,3958,3985,3988,4000,4079,4090,4154,4199]) (.leaf [4226,4259,4274,4279,4280,4480,4514,4529,4594,4600,4660,4679]))) (.node 5599 (.node 5218 (.leaf [4694,4784,4834,4855,4859,4886,5024,5045,5143,5144,5164,5188]) (.leaf [5218,5234,5248,5263,5269,5278,5279,5479,5494,5503,5509,5519])) (.node 6230 (.leaf [5599,5629,5734,5846,5983,6034,6059,6086,6100,6124,6133,6134]) (.leaf [6230,6254,6389,6409,6694,7024,7063,7249,7289,7300,7364,7379])))) (.node 10280 (.node 8894 (.node 8380 (.leaf [7394,7399,7633,7685,7690,7738,7780,8114,8159,8248,8299,8369]) (.leaf [8380,8443,8474,8488,8518,8519,8533,8548,8549,8563,8564,8576])) (.node 9524 (.leaf [8894,9014,9050,9094,9148,9178,9215,9313,9388,9478,9499,9508]) (.leaf [9524,9794,9805,9919,9974,10015,10018,10030,10048,10064,10199,10258]))) (.node 11254 (.node 10669 (.leaf [10280,10289,10349,10378,10379,10465,10495,10499,10510,10519,10588,10589]) (.leaf [10669,10675,10679,10684,10694,10715,10919,10999,11119,11204,11239,11245])) (.node 12088 (.leaf [11254,11269,11339,11359,11369,11509,11579,11669,11699,11909,11920,12064]) (.node 12599 (.leaf [12088,12119,12139,12251,12343,12349,12355,12373,12433,12434,12445,12565]) (.leaf [12599,12704,12734,12770,12779,13078,13135,13165,13180,13319,13384,13393])))))) (.node 19214 (.node 16405 (.node 14563 (.node 13735 (.leaf [13429,13459,13468,13514,13528,13529,13559,13600,13669,13670,13678,13679]) (.leaf [13735,13754,13765,13768,14044,14149,14179,14323,14374,14383,14413,14459])) (.node 15559 (.leaf [14563,14710,14758,14779,14909,14921,14983,14996,15220,15235,15274,15500]) (.leaf [15559,15575,15580,15655,15658,15673,15700,15865,16000,16205,16390,16394]))) (.node 17114 (.node 16739 (.leaf [16405,16484,16528,16534,16549,16573,16594,16603,16639,16648,16694,16705]) (.leaf [16739,16783,16819,16874,16889,16904,16990,17023,17029,17039,17053,17098])) (.node 17654 (.leaf [17114,17119,17128,17129,17143,17351,17396,17459,17464,17561,17644,17651]) (.node 18374 (.leaf [17654,17710,17749,17759,17771,17789,17915,18005,18055,18140,18344,18365]) (.leaf [18374,18439,18590,18620,18670,18679,18850,18884,18913,19108,19124,19189]))))) (.node 20098 (.node 19729 (.node 19594 (.leaf [19214,19288,19498,19510,19513,19525,19528,19543,19573,19574,19585,19588]) (.leaf [19594,19600,19633,19654,19663,19664,19669,19678,19684,19693,19699,19708])) (.node 19858 (.leaf [19729,19735,19738,19744,19753,19759,19768,19774,19783,19789,19798,19840]) (.leaf [19858,19873,19903,19918,19933,19934,19963,19994,20005,20014,20038,20068]))) (.node 20818 (.node 20575 (.leaf [20098,20114,20128,20129,20149,20156,20233,20261,20486,20489,20525,20533]) (.leaf [20575,20651,20683,20695,20698,20699,20741,20743,20744,20750,20758,20759])) (.node 20944 (.leaf [20818,20819,20824,20830,20839,20845,20854,20884,20900,20914,20923,20929]) (.node 21145 (.leaf [20944,20983,20998,20999,21010,21028,21058,21073,21080,21088,21118,21140]) (.leaf [21145,21154,21178,21190,21193,21194,21214,21223,21314,21359,21379,21389]))))))) (.node 29794 (.node 26069 (.node 23863 (.node 22399 (.node 22064 (.leaf [21409,21415,21418,21446,21659,21734,21739,21740,21754,21823,21839,21944]) (.leaf [22064,22070,22105,22144,22174,22220,22265,22294,22303,22309,22324,22349])) (.node 23074 (.leaf [22399,22414,22429,22634,22660,22700,22724,22769,22810,22889,22955,22976]) (.leaf [23074,23248,23320,23324,23330,23375,23383,23419,23425,23488,23489,23809]))) (.node 25234 (.node 24440 (.leaf [23863,23944,23984,24043,24050,24119,24148,24149,24280,24305,24349,24404]) (.leaf [24440,24554,24785,24824,24884,24898,24943,25034,25048,25063,25078,25153])) (.node 25609 (.leaf [25234,25294,25309,25364,25390,25409,25439,25469,25484,25544,25570,25594]) (.leaf [25609,25618,25634,25639,25640,25699,25714,25721,25724,25729,25738,25979])))) (.node 28099 (.node 27040 (.node 26599 (.leaf [26069,26099,26194,26260,26263,26275,26278,26335,26389,26428,26524,26534]) (.leaf [26599,26614,26623,26659,26696,26704,26719,26929,26938,26954,26959,27034])) (.node 27460 (.leaf [27040,27043,27088,27130,27133,27134,27163,27193,27208,27385,27409,27424]) (.leaf [27460,27508,27529,27575,27625,27679,27749,27764,27785,27830,28069,28084]))) (.node 28609 (.node 28429 (.leaf [28099,28100,28114,28159,28180,28184,28199,28399,28405,28408,28409,28423]) (.leaf [28429,28438,28474,28483,28495,28498,28504,28513,28528,28564,28579,28594])) (.node 29089 (.leaf [28609,28669,28699,28759,28765,28784,28819,28858,28873,29059,29068,29074]) (.node 29389 (.leaf [29089,29104,29134,29143,29150,29164,29174,29188,29195,29204,29239,29278]) (.leaf [29389,29429,29500,29501,29504,29584,29690,29698,29719,29734,29740,29770])))))) (.node 35134 (.node 32501 (.node 30884 (.node 30460 (.leaf [29794,29819,29884,29914,29938,29959,29984,29998,30010,30254,30349,30419]) (.leaf [30460,30479,30574,30584,30589,30643,30664,30679,30689,30734,30785,30835])) (.node 31739 (.leaf [30884,30919,31214,31225,31258,31279,31349,31408,31580,31624,31654,31699]) (.leaf [31739,31828,31840,31915,31994,32029,32038,32039,32074,32110,32135,32410]))) (.node 33628 (.node 33148 (.leaf [32501,32608,32623,32645,32699,32743,32899,32969,32975,32995,33019,33145]) (.leaf [33148,33163,33364,33379,33424,33454,33460,33469,33484,33559,33560,33595])) (.node 33928 (.leaf [33628,33644,33649,33694,33799,33814,33820,33823,33853,33868,33880,33883]) (.node 34670 (.leaf [33928,33944,33958,33973,34010,34198,34259,34309,34513,34514,34555,34649]) (.leaf [34670,34694,34855,34864,34979,35014,35029,35038,35074,35080,35110,35119]))))) (.node 37168 (.node 36040 (.node 35534 (.leaf [35134,35140,35188,35209,35219,35305,35494,35503,35504,35518,35519,35533]) (.leaf [35534,35578,35608,35623,35704,35711,35744,35756,35785,35905,35921,36034])) (.node 36754 (.leaf [36040,36164,36365,36394,36434,36649,36670,36679,36694,36700,36724,36748]) (.leaf [36754,36769,36784,36794,36854,36911,36914,36989,37015,37064,37084,37114]))) (.node 38593 (.node 37828 (.leaf [37168,37174,37175,37196,37285,37414,37423,37429,37664,37720,37724,37783]) (.leaf [37828,37915,37934,37990,37991,38014,38165,38225,38249,38336,38464,38563])) (.node 39784 (.leaf [38593,38594,38800,38849,39065,39080,39085,39124,39223,39238,39254,39574]) (.node 40750 (.leaf [39784,39800,39835,39859,39899,39958,39988,40039,40391,40468,40565,40624]) (.leaf [40750]))))))))

set_option maxRecDepth 100000 in
private def t26 : Tree :=
  (.node 20179 (.node 10271 (.node 6214 (.node 4064 (.leaf [2455,2465,2710,2794,2989,3109,3815,3821,3935,3995,4004,4061]) (.node 5465 (.leaf [4064,4114,4151,4154,4168,4274,4739,4820,5164,5260,5269,5279]) (.leaf [5465,5584,5599,5704,5720,5734,5749,5764,5884,5999,6131,6134]))) (.node 8549 (.leaf [6214,6239,6329,6985,7130,7811,7879,7985,8065,8323,8449,8474]) (.node 9469 (.leaf [8549,9019,9029,9049,9064,9125,9194,9314,9350,9385,9439,9448]) (.leaf [9469,9499,9514,9529,9544,9559,9775,9839,9919,10016,10060,10064])))) (.node 15409 (.node 11249 (.leaf [10271,10279,10364,10633,10994,11015,11039,11119,11149,11179,11194,11209]) (.node 13108 (.leaf [11249,11419,11624,11990,12028,12164,12236,12265,12434,12439,12704,13064]) (.leaf [13108,13649,13670,13715,13754,13820,14344,14395,14404,14705,14725,14995]))) (.node 19069 (.node 17354 (.leaf [15409,15500,15559,16354,16361,16369,16429,16444,16474,16489,16948,17099]) (.leaf [17354,17480,17719,18034,18094,18124,18434,18460,18574,18590,18830,18884])) (.node 19849 (.leaf [19069,19159,19165,19489,19519,19543,19564,19609,19654,19679,19819,19834]) (.leaf [19849,19864,19870,19894,19909,19939,20005,20059,20089,20129,20149,20164]))))) (.node 29501 (.node 21979 (.node 20816 (.leaf [20179,20204,20224,20254,20269,20534,20554,20576,20719,20729,20785,20810]) (.node 21095 (.leaf [20816,20824,20839,20854,20861,20884,20899,20914,20929,20939,20944,21010]) (.leaf [21095,21139,21149,21155,21190,21214,21244,21304,21409,21424,21934,21944]))) (.node 24440 (.node 23419 (.leaf [21979,22339,22348,22424,22664,22705,23225,23245,23284,23294,23359,23404]) (.leaf [23419,23459,23819,23996,24154,24184,24191,24199,24214,24224,24229,24244])) (.node 26599 (.leaf [24440,24799,24809,25034,25115,25219,25295,25409,25505,25559,26099,26561]) (.leaf [26599,27025,27119,27388,27679,28159,28339,28439,28450,28645,28738,29444])))) (.node 35494 (.node 30554 (.leaf [29501,29554,29584,29629,29674,29689,29725,29756,29801,29819,30434,30469]) (.node 31945 (.leaf [30554,30649,30709,30724,30739,30754,30799,30829,30844,31235,31279,31349]) (.leaf [31945,32743,32779,33133,33650,33854,34030,34250,34804,34979,34999,35201]))) (.node 37934 (.node 36794 (.leaf [35494,35594,35689,35704,35839,35951,36184,36229,36244,36289,36359,36776]) (.leaf [36794,36815,36821,36869,36895,37019,37115,37121,37190,37196,37325,37399])) (.node 39970 (.leaf [37934,38404,38474,38834,38989,39089,39224,39250,39290,39569,39839,39964]) (.leaf [39970,40084,40405,40529,40534]))))))

set_option maxRecDepth 100000 in
private def t27 : Tree :=
  (.node 21883 (.node 14849 (.leaf [2474,2548,3485,3860,4019,6305,7094,7168,7901,8105,8204,14188]) (.leaf [14849,15973,16334,17015,18388,18590,18644,19543,19933,20651,21178,21314])) (.node 32975 (.leaf [21883,22655,24440,25340,25648,26420,26729,27628,28490,29699,30515,32669]) (.leaf [32975,37196,37289,38593])))

set_option maxRecDepth 100000 in
private def t28 : Tree :=
  (.node 22630 (.node 10993 (.node 4819 (.leaf [2329,2410,2774,3118,3343,3374,3418,3463,3791,4289,4495,4603]) (.leaf [4819,5593,5639,6074,6088,6253,6914,7000,7694,8579,9799,10423])) (.node 15310 (.leaf [10993,11158,11413,11578,11930,12073,12149,12364,12673,13259,14128,14756]) (.node 17684 (.leaf [15310,15974,15980,16243,16384,16400,16933,17024,17159,17350,17473,17645]) (.leaf [17684,17719,18448,18463,18545,18640,18670,19024,19049,19078,21775,22039])))) (.node 32555 (.node 26675 (.leaf [22630,23323,23414,24299,24379,24388,25033,25219,25949,26020,26141,26195]) (.leaf [26675,26924,26953,27589,28829,29098,29234,30355,30499,30649,30929,32485])) (.node 35795 (.leaf [32555,33358,33440,33688,33760,34033,34214,34319,34769,35128,35203,35278]) (.node 40249 (.leaf [35795,36010,36064,37271,37451,37679,38264,38473,38539,39835,39928,40093]) (.leaf [40249,40498])))))

set_option maxRecDepth 100000 in
private def t29 : Tree :=
  (.node 23470 (.node 12469 (.leaf [3115,3625,5215,5935,6409,7330,7825,7990,8440,8935,10705,11605]) (.leaf [12469,13309,14380,14905,15869,17095,18145,18475,19300,21970,22795,23125])) (.node 34049 (.leaf [23470,24250,24898,25015,26065,26099,26605,27604,27850,30565,31255,31654]) (.leaf [34049,36169,39295,39395,40196])))

set_option maxRecDepth 100000 in
private def t30 : Tree :=
  (.node 21193 (.node 14351 (.node 9280 (.node 6748 (.leaf [2383,3371,3449,3659,3988,4285,4480,5110,5564,5575,5999,6388]) (.leaf [6748,6899,8113,8278,8293,8308,8323,8383,8398,8849,8960,9265])) (.node 10949 (.leaf [9280,9310,9340,9355,9370,9380,9385,9434,9809,9890,10019,10529]) (.leaf [10949,11129,11353,12164,12569,12700,12805,13250,13600,13723,13754,14099]))) (.node 19675 (.node 17860 (.leaf [14351,14396,15250,15484,16693,16708,16813,16870,16969,17150,17549,17704]) (.leaf [17860,17863,17968,18044,18119,18850,18884,19108,19571,19595,19633,19660])) (.node 20246 (.leaf [19675,19684,19690,19705,19750,19765,19780,19784,19796,19844,19903,20039]) (.leaf [20246,20269,20494,20560,20593,20749,20921,21059,21148,21163,21178,21179])))) (.node 29533 (.node 25480 (.node 22423 (.leaf [21193,21223,21229,21235,21253,21268,21425,21775,22004,22303,22318,22408]) (.leaf [22423,23294,24209,24329,24460,24485,24569,24799,24943,24958,25280,25304])) (.node 28783 (.leaf [25480,25603,25693,25948,26099,26354,26495,26525,27545,28108,28244,28364]) (.leaf [28783,29069,29074,29398,29410,29413,29419,29443,29473,29488,29503,29518]))) (.node 34760 (.node 31619 (.leaf [29533,29593,29734,29819,29830,30224,30926,30979,31213,31228,31243,31318]) (.leaf [31619,31669,31829,31840,31870,32158,32399,32500,32764,33514,33949,34045])) (.node 38384 (.leaf [34760,35114,35140,35171,35293,36014,36209,36235,36283,37250,37409,37934]) (.leaf [38384,39304,40063,40195,40288,40289,40360,40633])))))

set_option maxRecDepth 100000 in
private def t31 : Tree :=
  (.node 16694 (.leaf [3629,3914,4994,5759,7259,7829,11519,13394,13604,14759,15824,16199]) (.node 31814 (.leaf [16694,16859,17609,18614,22874,23174,26519,26684,27179,29099,29684,31016]) (.leaf [31814,31964,32564,32864,33554,33884,34805,35204,36284,36824,37229,37364])))

set_option maxRecDepth 100000 in
private def t32 : Tree :=
  (.node 25075 (.node 16375 (.node 11950 (.leaf [2366,2924,4150,4600,6344,9305,9769,9809,10250,10664,10949,11905]) (.leaf [11950,12025,12040,12854,12860,13504,13675,14050,14159,15250,15299,16360])) (.node 19780 (.leaf [16375,16480,16495,17354,19571,19660,19675,19690,19705,19730,19750,19765]) (.leaf [19780,19784,19795,20269,20560,20681,20936,21329,21425,23306,23549,24209]))) (.node 32069 (.node 27760 (.leaf [25075,25105,25150,25225,25709,25736,26305,26380,26384,26395,27044,27649]) (.leaf [27760,28108,28319,29239,29410,30595,30716,30926,30950,31498,31705,31825])) (.node 34760 (.leaf [32069,32414,32500,32744,33356,34180,34195,34210,34225,34255,34300,34315]) (.node 37360 (.leaf [34760,35140,35170,35185,35215,35245,35290,35594,35675,36329,36859,37019]) (.leaf [37360,37810])))))

set_option maxRecDepth 100000 in
private def t33 : Tree :=
  (.node 20849 (.node 9809 (.leaf [5099,6164,6179,6224,6269,9269,9299,9344,9359,9374,9389,9404]) (.leaf [9809,10949,12404,12449,12494,12524,12539,17489,19571,19784,20819,20834])) (.node 24944 (.leaf [20849,20864,20894,20909,20924,20954,22304,22334,22394,22439,22844,24209]) (.node 36131 (.leaf [24944,24974,24989,25049,25064,25079,30389,30419,30524,31799,35504,35639]) (.leaf [36131,36194,37124,37319,38435,40289]))))

set_option maxRecDepth 100000 in
private def t34 : Tree :=
  (.node 25300 (.node 12340 (.leaf [2344,3754,4579,5264,6739,6835,7123,8794,9095,9343,9853,9944]) (.leaf [12340,12674,13075,13099,13549,13648,15290,15880,17419,17968,21854,22243])) (.node 40055 (.leaf [25300,25349,27028,30223,30790,30853,31304,31753,32741,34874,36659,39328]) (.leaf [40055])))

set_option maxRecDepth 100000 in
private def t35 : Tree :=
  (.node 34949 (.leaf [2449,2510,5155,6013,6694,13099,17359,26029,28159,31289,32494,34511]) (.leaf [34949,36679,36779,36980]))

set_option maxRecDepth 100000 in
private def t36 : Tree :=
  (.leaf [28400,29608])

set_option maxRecDepth 100000 in
private def t37 : Tree :=
  (.node 20104 (.node 12493 (.leaf [4273,4528,4879,5980,6838,8104,8290,8299,9754,10540,12199,12319]) (.leaf [12493,13189,15535,15694,16603,18025,18139,18334,18529,18718,19708,20020])) (.node 25120 (.leaf [20104,20224,20290,20500,20809,20989,21169,21190,21664,22249,23410,24379]) (.node 34285 (.leaf [25120,26278,26539,27424,28150,29275,29734,29914,30229,30964,32029,34153]) (.leaf [34285,34540,35200,35509,36043,36199,38215,39178,39310,40630]))))

set_option maxRecDepth 100000 in
private def t38 : Tree :=
  (.node 25624 (.leaf [5584,8578,11239,13513,16519,17068,19603,19708,20809,21013,22339,25018]) (.leaf [25624,26584,27133,28453,28639,30559,33349,33898,34999,35548,36739]))

set_option maxRecDepth 100000 in
private def t39 : Tree :=
  (.leaf [5629,9424,11074,16384,18139,19924,20809,23284,24109,29644,30784,36274])

set_option maxRecDepth 100000 in
private def t40 : Tree :=
  (.leaf [2899,7864,10264,19075,22819,22975,39955])

set_option maxRecDepth 100000 in
private def t41 : Tree :=
  (.leaf [7663])

set_option maxRecDepth 100000 in
private def t42 : Tree :=
  (.node 28540 (.leaf [4780,6295,9439,12310,14254,19735,19939,20185,20839,23374,25285,26260]) (.leaf [28540,29428,33919,34303,37324]))

set_option maxRecDepth 100000 in
private def t43 : Tree :=
  (.leaf [6340])

set_option maxRecDepth 100000 in
private def t44 : Tree :=
  (.leaf [9400,17848,19735,21238,29428,31333])

set_option maxRecDepth 100000 in
private def t45 : Tree :=
  (.leaf [17879,29234])

set_option maxRecDepth 100000 in
private def t46 : Tree :=
  (.leaf [16405,19735,26260,35305])

set_option maxRecDepth 100000 in
private def t47 : Tree :=
  (.leaf [13054,13249,27094,30763])

set_option maxRecDepth 100000 in
private def t48 : Tree :=
  (.leaf [6134,9314,12434,20939,25034])

set_option maxRecDepth 100000 in
private def t49 : Tree :=
  (.leaf [36649,37198])

set_option maxRecDepth 100000 in
private def t50 : Tree :=
  (.leaf [38794])

set_option maxRecDepth 100000 in
private def t51 : Tree :=
  (.node 20981 (.node 12659 (.node 7409 (.node 5005 (.node 3919 (.node 3118 (.node 2788 (.leaf [2404,2429,2504,2549,2615,2668,2669,2683,2734,2740,2744,2779]) (.leaf [2788,2804,2833,2839,2849,2863,2870,2909,2938,3043,3104,3115])) (.node 3590 (.leaf [3118,3325,3359,3373,3374,3490,3494,3508,3538,3565,3583,3584]) (.leaf [3590,3598,3613,3628,3680,3701,3704,3838,3854,3865,3898,3914]))) (.node 4600 (.node 4199 (.leaf [3919,3940,3959,4015,4018,4019,4033,4034,4105,4153,4154,4168]) (.leaf [4199,4220,4225,4229,4274,4289,4480,4483,4484,4514,4525,4589])) (.node 4844 (.leaf [4600,4601,4604,4619,4646,4679,4769,4784,4810,4813,4814,4843]) (.leaf [4844,4858,4859,4904,4909,4910,4918,4933,4945,4949,4991,4993])))) (.node 6104 (.node 5654 (.node 5264 (.leaf [5005,5020,5054,5083,5089,5095,5098,5144,5174,5216,5234,5245]) (.leaf [5264,5269,5279,5504,5516,5519,5564,5593,5594,5638,5651,5653])) (.node 5824 (.leaf [5654,5668,5683,5684,5725,5729,5743,5758,5759,5771,5773,5794]) (.leaf [5824,5845,5914,5920,5936,5969,5999,6014,6035,6043,6074,6088]))) (.node 6733 (.node 6319 (.leaf [6104,6130,6145,6175,6179,6250,6254,6265,6269,6299,6304,6310]) (.leaf [6319,6329,6343,6404,6419,6430,6625,6640,6643,6658,6673,6674])) (.node 6959 (.leaf [6733,6734,6748,6749,6763,6794,6823,6859,6868,6884,6914,6949]) (.node 7189 (.leaf [6959,6970,7004,7024,7048,7055,7078,7114,7123,7138,7153,7169]) (.leaf [7189,7190,7196,7228,7285,7288,7303,7309,7319,7354,7363,7391])))))) (.node 9965 (.node 8864 (.node 8158 (.node 7810 (.leaf [7409,7618,7633,7634,7649,7693,7723,7729,7738,7754,7783,7798]) (.leaf [7810,7828,7829,7888,7903,7919,7948,7949,8066,8120,8128,8134])) (.node 8444 (.leaf [8158,8234,8275,8276,8279,8284,8293,8300,8308,8383,8395,8404]) (.leaf [8444,8456,8473,8474,8539,8564,8578,8579,8773,8774,8804,8810]))) (.node 9298 (.node 9125 (.leaf [8864,8879,8939,8945,8969,8984,9005,9029,9059,9065,9074,9103]) (.leaf [9125,9133,9145,9179,9194,9200,9208,9209,9215,9223,9239,9283])) (.node 9479 (.leaf [9298,9313,9334,9364,9365,9373,9380,9403,9404,9434,9455,9460]) (.leaf [9479,9524,9544,9764,9775,9890,9920,9928,9929,9943,9958,9959])))) (.node 11204 (.node 10513 (.node 10225 (.leaf [9965,9974,10048,10064,10084,10091,10093,10094,10168,10169,10210,10214]) (.leaf [10225,10289,10295,10333,10340,10379,10394,10424,10454,10490,10499,10505])) (.node 10700 (.leaf [10513,10529,10540,10544,10585,10588,10603,10604,10618,10625,10663,10693]) (.leaf [10700,10708,10709,10918,10933,10963,10993,10994,11023,11038,11129,11174]))) (.node 11939 (.node 11434 (.leaf [11204,11248,11249,11279,11320,11324,11339,11353,11354,11368,11384,11413]) (.leaf [11434,11443,11459,11509,11519,11530,11534,11650,11669,11684,11714,11909])) (.node 12163 (.leaf [11939,11953,11954,12025,12028,12029,12040,12070,12073,12103,12104,12149]) (.node 12404 (.leaf [12163,12164,12194,12205,12209,12250,12260,12280,12313,12373,12400,12403]) (.leaf [12404,12475,12509,12520,12524,12539,12568,12574,12595,12599,12614,12640]))))))) (.node 18115 (.node 14975 (.node 13828 (.node 13349 (.node 12839 (.leaf [12659,12674,12688,12704,12730,12733,12748,12754,12809,12823,12824,12829]) (.leaf [12839,12859,13064,13078,13084,13105,13139,13159,13168,13183,13184,13228])) (.node 13603 (.leaf [13349,13363,13393,13394,13399,13424,13436,13439,13519,13555,13556,13573]) (.leaf [13603,13624,13633,13663,13664,13675,13678,13723,13738,13753,13798,13814]))) (.node 14344 (.node 14173 (.leaf [13828,13843,13850,14050,14068,14074,14083,14084,14098,14099,14144,14158]) (.leaf [14173,14174,14185,14188,14218,14233,14249,14260,14294,14308,14323,14339])) (.node 14684 (.leaf [14344,14380,14383,14548,14549,14563,14578,14593,14654,14665,14668,14680]) (.leaf [14684,14710,14744,14749,14785,14845,14878,14879,14893,14899,14909,14915])))) (.node 16480 (.node 15883 (.node 15580 (.leaf [14975,14998,15014,15223,15229,15239,15328,15464,15493,15509,15538,15565]) (.leaf [15580,15614,15659,15703,15769,15808,15820,15835,15839,15865,15868,15869])) (.node 16330 (.leaf [15883,15899,15914,15970,15974,16198,16199,16229,16243,16288,16315,16319]) (.leaf [16330,16360,16363,16378,16393,16399,16405,16408,16435,16438,16468,16469]))) (.node 17054 (.node 16900 (.leaf [16480,16483,16489,16541,16558,16603,16645,16649,16693,16708,16774,16880]) (.leaf [16900,16949,16960,16964,16978,16993,17023,17024,17029,17035,17038,17053])) (.node 17474 (.leaf [17054,17095,17128,17155,17158,17159,17350,17354,17368,17399,17455,17473]) (.node 17729 (.leaf [17474,17489,17533,17539,17549,17555,17564,17630,17683,17684,17704,17719]) (.leaf [17729,17774,17803,17810,17819,17863,17885,17920,17968,17975,17984,18080])))))) (.node 19904 (.node 19214 (.node 18904 (.node 18554 (.leaf [18115,18130,18340,18343,18358,18419,18434,18508,18520,18523,18538,18553]) (.leaf [18554,18580,18619,18628,18704,18778,18838,18853,18860,18868,18880,18883])) (.node 19108 (.leaf [18904,18943,18950,18959,19004,19018,19033,19045,19048,19078,19079,19093]) (.leaf [19108,19114,19120,19123,19138,19160,19169,19175,19180,19183,19198,19210]))) (.node 19694 (.node 19544 (.leaf [19214,19259,19273,19304,19489,19498,19513,19519,19525,19529,19534,19540]) (.leaf [19544,19570,19573,19579,19595,19600,19615,19619,19634,19663,19678,19684])) (.node 19840 (.leaf [19694,19705,19735,19759,19768,19774,19783,19789,19796,19825,19828,19829]) (.leaf [19840,19843,19849,19855,19858,19859,19870,19873,19874,19895,19900,19903])))) (.node 20264 (.node 20084 (.node 19990 (.leaf [19904,19915,19918,19919,19924,19930,19939,19945,19946,19948,19955,19963]) (.leaf [19990,19993,19994,19999,20008,20015,20021,20023,20024,20035,20059,20080])) (.node 20159 (.leaf [20084,20089,20090,20098,20104,20113,20114,20128,20149,20155,20156,20158]) (.leaf [20159,20171,20173,20185,20188,20189,20194,20200,20204,20230,20239,20249]))) (.node 20653 (.node 20503 (.leaf [20264,20269,20275,20279,20284,20294,20479,20480,20488,20489,20494,20500]) (.leaf [20503,20509,20510,20515,20534,20554,20561,20564,20576,20591,20608,20624])) (.node 20765 (.leaf [20653,20654,20668,20683,20690,20696,20698,20728,20743,20744,20749,20758]) (.node 20860 (.leaf [20765,20773,20788,20789,20815,20819,20824,20830,20839,20840,20845,20848]) (.leaf [20860,20884,20890,20891,20893,20905,20920,20935,20950,20953,20954,20974])))))))) (.node 30419 (.node 25450 (.node 23143 (.node 21824 (.node 21250 (.node 21118 (.leaf [20981,20984,20990,20996,20998,20999,21010,21026,21074,21079,21085,21089]) (.leaf [21118,21139,21146,21148,21169,21175,21179,21185,21194,21214,21220,21236])) (.node 21431 (.leaf [21250,21260,21310,21319,21334,21340,21355,21409,21416,21418,21419,21424]) (.leaf [21431,21448,21643,21644,21658,21674,21734,21748,21763,21779,21809,21815]))) (.node 22273 (.node 22045 (.leaf [21824,21838,21839,21854,21899,21905,21914,21944,21973,21974,22004,22019]) (.leaf [22045,22055,22064,22084,22093,22138,22153,22168,22175,22258,22264,22265])) (.node 22753 (.leaf [22273,22318,22339,22349,22394,22439,22633,22634,22678,22679,22729,22750]) (.leaf [22753,22769,22813,22814,22865,22895,22903,22904,22930,22970,23084,23129])))) (.node 24214 (.node 23560 (.node 23329 (.leaf [23143,23158,23159,23174,23195,23204,23218,23219,23255,23294,23308,23314]) (.leaf [23329,23369,23384,23410,23413,23414,23429,23458,23459,23473,23504,23534])) (.node 23908 (.leaf [23560,23570,23578,23579,23788,23803,23818,23819,23854,23893,23894,23905]) (.leaf [23908,23909,23914,23924,23945,23960,23984,24044,24059,24148,24155,24160]))) (.node 24809 (.node 24449 (.leaf [24214,24250,24283,24295,24320,24329,24388,24389,24400,24419,24439,24448]) (.leaf [24449,24478,24493,24494,24554,24569,24574,24779,24790,24793,24794,24799])) (.node 25079 (.leaf [24809,24824,24869,24889,24898,24914,24955,24958,24974,25018,25019,25070]) (.node 25270 (.leaf [25079,25099,25109,25115,25145,25150,25153,25214,25225,25228,25229,25240]) (.leaf [25270,25274,25279,25288,25303,25309,25319,25349,25364,25394,25409,25439])))))) (.node 28289 (.node 26953 (.node 26129 (.node 25649 (.leaf [25450,25468,25484,25510,25514,25519,25543,25549,25574,25618,25625,25639]) (.leaf [25649,25669,25679,25708,25934,25948,25975,26015,26020,26024,26050,26099])) (.node 26369 (.leaf [26129,26141,26170,26174,26260,26264,26269,26275,26294,26309,26354,26368]) (.leaf [26369,26380,26428,26443,26548,26594,26605,26629,26635,26681,26713,26920]))) (.node 27523 (.node 27254 (.leaf [26953,26969,26995,27049,27055,27088,27089,27103,27115,27206,27208,27209]) (.leaf [27254,27269,27280,27284,27295,27349,27365,27370,27419,27424,27464,27508])) (.node 27775 (.leaf [27523,27524,27535,27580,27610,27613,27658,27685,27704,27719,27748,27749]) (.leaf [27775,27794,27884,28093,28109,28114,28169,28180,28189,28210,28213,28214])))) (.node 29398 (.node 29065 (.node 28600 (.leaf [28289,28399,28409,28414,28438,28439,28504,28513,28514,28543,28574,28588]) (.leaf [28600,28609,28645,28664,28679,28753,28759,28768,28774,28810,28844,28873])) (.node 29188 (.leaf [29065,29068,29069,29083,29098,29104,29113,29143,29159,29164,29173,29185]) (.leaf [29188,29200,29233,29248,29263,29264,29299,29308,29309,29338,29350,29369]))) (.node 29833 (.node 29629 (.leaf [29398,29413,29428,29474,29509,29524,29563,29569,29578,29593,29599,29608]) (.leaf [29629,29638,29654,29668,29683,29695,29698,29728,29740,29743,29773,29774])) (.node 29929 (.leaf [29833,29839,29848,29854,29861,29884,29893,29905,29908,29920,29923,29924]) (.node 30250 (.leaf [29929,29935,29968,29984,29998,30011,30013,30025,30029,30220,30224,30235]) (.leaf [30250,30254,30265,30295,30310,30314,30328,30340,30355,30385,30400,30415]))))))) (.node 35174 (.node 32110 (.node 31255 (.node 30763 (.node 30644 (.leaf [30419,30430,30434,30460,30479,30505,30514,30524,30553,30565,30580,30595]) (.leaf [30644,30658,30659,30673,30689,30715,30718,30730,30733,30745,30749,30760])) (.node 30928 (.leaf [30763,30764,30790,30808,30823,30835,30850,30895,30898,30904,30910,30914]) (.leaf [30928,30929,30959,30989,31003,31015,31019,31210,31213,31214,31228,31244]))) (.node 31750 (.node 31444 (.leaf [31255,31289,31304,31316,31318,31334,31349,31375,31393,31399,31405,31408]) (.leaf [31444,31453,31543,31574,31663,31670,31699,31705,31706,31708,31723,31738])) (.node 31916 (.leaf [31750,31784,31813,31819,31825,31828,31829,31870,31874,31885,31904,31915]) (.leaf [31916,31964,31979,32008,32035,32038,32053,32065,32066,32068,32083,32084])))) (.node 33464 (.node 32743 (.node 32440 (.leaf [32110,32129,32143,32144,32158,32164,32368,32369,32380,32383,32390,32399]) (.leaf [32440,32459,32488,32489,32494,32555,32564,32635,32639,32698,32704,32735])) (.node 33034 (.leaf [32743,32789,32815,32818,32863,32864,32869,32884,32905,32938,32939,33025]) (.leaf [33034,33070,33074,33100,33115,33133,33148,33164,33359,33379,33394,33440]))) (.node 34033 (.node 33730 (.leaf [33464,33478,33520,33535,33538,33559,33589,33605,33689,33700,33709,33718]) (.leaf [33730,33733,33754,33799,33805,33824,33890,33899,33919,33929,33980,34009])) (.node 34519 (.leaf [34033,34039,34060,34109,34129,34139,34274,34288,34315,34319,34510,34513]) (.node 34814 (.leaf [34519,34528,34544,34618,34634,34645,34649,34679,34769,34783,34784,34799]) (.leaf [34814,34844,34874,34888,34889,34949,34955,34979,35009,35023,35113,35134])))))) (.node 38174 (.node 36160 (.node 35689 (.node 35504 (.leaf [35174,35200,35203,35204,35215,35255,35294,35299,35305,35308,35494,35503]) (.leaf [35504,35534,35578,35579,35594,35609,35620,35639,35665,35669,35680,35683])) (.node 35944 (.leaf [35689,35690,35759,35770,35788,35800,35848,35863,35878,35923,35938,35939]) (.leaf [35944,35953,35968,35989,35995,36013,36019,36028,36064,36115,36124,36125]))) (.node 36794 (.node 36415 (.leaf [36160,36163,36209,36250,36269,36295,36320,36343,36358,36359,36370,36373]) (.leaf [36415,36419,36433,36448,36449,36464,36658,36659,36670,36673,36749,36779])) (.node 37108 (.leaf [36794,36824,36860,36869,36988,36989,37018,37019,37033,37063,37093,37094]) (.node 37679 (.leaf [37108,37109,37124,37153,37154,37189,37225,37274,37348,37409,37436,37439]) (.leaf [37679,37694,37769,37784,37820,37916,37933,38065,38080,38111,38143,38170]))))) (.node 39535 (.node 38995 (.node 38509 (.leaf [38174,38245,38263,38270,38278,38321,38420,38434,38473,38474,38501,38504]) (.leaf [38509,38519,38578,38609,38803,38804,38818,38834,38839,38924,38969,38984])) (.node 39328 (.leaf [38995,38999,39050,39058,39103,39140,39164,39175,39224,39238,39239,39313]) (.leaf [39328,39340,39344,39374,39385,39403,39419,39464,39478,39490,39494,39530]))) (.node 40325 (.node 40063 (.leaf [39535,39554,39794,39859,39869,39898,39905,39913,39955,39989,40004,40049]) (.leaf [40063,40064,40093,40115,40139,40153,40213,40255,40288,40289,40315,40319])) (.node 40570 (.leaf [40325,40334,40379,40393,40409,40450,40454,40475,40484,40498,40499,40544]) (.node 40753 (.leaf [40570,40579,40585,40618,40619,40633,40649,40664,40709,40735,40738,40739]) (.leaf [40753])))))))))

set_option maxRecDepth 100000 in
private def t52 : Tree :=
  (.node 22204 (.node 14065 (.node 8966 (.node 5684 (.node 4120 (.node 3359 (.leaf [2435,2549,2665,2681,2710,2740,2779,2830,2950,2999,3025,3041]) (.leaf [3359,3446,3464,3521,3626,3685,3866,3929,3985,4030,4085,4115])) (.node 4975 (.leaf [4120,4181,4289,4514,4525,4600,4619,4655,4679,4784,4810,4930]) (.leaf [4975,5144,5215,5225,5234,5249,5485,5584,5609,5660,5669,5680]))) (.node 7055 (.node 6245 (.leaf [5684,5759,5770,5846,5930,5935,5965,6044,6085,6100,6134,6145]) (.leaf [6245,6254,6269,6299,6370,6374,6625,6785,6884,6929,6964,7031])) (.node 7859 (.leaf [7055,7120,7124,7135,7165,7195,7225,7240,7255,7409,7660,7825]) (.node 8290 (.leaf [7859,7910,7946,7975,7990,8029,8045,8110,8230,8245,8246,8275]) (.leaf [8290,8309,8320,8350,8410,8579,8770,8855,8879,8890,8894,8906]))))) (.node 11035 (.node 9970 (.node 9280 (.leaf [8966,8969,9005,9011,9035,9065,9074,9101,9134,9170,9206,9215]) (.leaf [9280,9314,9359,9454,9500,9566,9799,9806,9860,9929,9941,9959])) (.node 10460 (.leaf [9970,9974,10034,10040,10060,10280,10300,10355,10375,10379,10420,10451]) (.leaf [10460,10465,10535,10555,10559,10580,10625,10634,10655,10706,10715,10985]))) (.node 12070 (.node 11425 (.leaf [11035,11050,11155,11185,11219,11245,11260,11284,11339,11345,11384,11410]) (.leaf [11425,11455,11485,11504,11519,11524,11530,11575,11605,11669,11950,12025])) (.node 12434 (.leaf [12070,12074,12089,12190,12235,12304,12355,12400,12404,12415,12424,12430]) (.node 12764 (.leaf [12434,12475,12485,12505,12509,12520,12535,12565,12599,12614,12644,12749]) (.leaf [12764,12820,12865,13060,13180,13424,13465,13555,13675,13690,13735,13855])))))) (.node 19585 (.node 16645 (.node 15580 (.node 14725 (.leaf [14065,14260,14294,14335,14395,14425,14474,14500,14549,14561,14590,14636]) (.leaf [14725,14879,14905,14960,14969,15014,15205,15220,15250,15325,15340,15535])) (.node 15896 (.leaf [15580,15610,15619,15655,15670,15700,15719,15739,15820,15836,15865,15874]) (.leaf [15896,15914,16000,16270,16271,16315,16384,16480,16525,16555,16570,16639]))) (.node 17726 (.node 17140 (.leaf [16645,16660,16705,16784,16810,16855,16900,16964,16984,16990,17065,17089]) (.leaf [17140,17155,17159,17350,17489,17510,17549,17584,17644,17695,17714,17719])) (.node 18694 (.leaf [17726,17810,17815,17819,17890,17915,17959,18145,18445,18475,18589,18670]) (.node 19009 (.leaf [18694,18715,18835,18850,18865,18880,18910,18925,18955,18970,19000,19004]) (.leaf [19009,19015,19030,19045,19075,19135,19199,19259,19289,19514,19519,19540]))))) (.node 20530 (.node 20114 (.node 19934 (.leaf [19585,19589,19615,19624,19660,19736,19744,19780,19790,19849,19871,19904]) (.leaf [19934,19945,19984,19990,20005,20030,20035,20065,20069,20084,20096,20110])) (.node 20249 (.leaf [20114,20125,20155,20159,20164,20165,20171,20179,20185,20200,20230,20231]) (.leaf [20249,20260,20275,20290,20291,20294,20485,20486,20500,20501,20510,20515]))) (.node 21085 (.node 20726 (.leaf [20530,20560,20575,20579,20585,20591,20600,20605,20620,20675,20695,20720]) (.leaf [20726,20741,20759,20770,20884,20939,20980,20995,21019,21025,21055,21080])) (.node 21326 (.leaf [21085,21086,21100,21101,21119,21140,21154,21160,21161,21220,21259,21310]) (.node 21760 (.leaf [21326,21341,21394,21430,21431,21434,21445,21446,21640,21655,21670,21685]) (.leaf [21760,21775,21839,21929,21970,21979,22109,22136,22139,22144,22180,22181]))))))) (.node 31405 (.node 27358 (.node 24550 (.node 23399 (.node 23036 (.leaf [22204,22220,22255,22349,22435,22439,22630,22634,22739,22769,22904,22960]) (.leaf [23036,23080,23084,23095,23125,23129,23174,23200,23219,23290,23305,23335])) (.node 24200 (.leaf [23399,23425,23534,23564,23569,23785,23789,23800,23900,23905,24080,24131]) (.leaf [24200,24235,24295,24310,24314,24325,24355,24400,24415,24440,24445,24490]))) (.node 25465 (.node 25034 (.leaf [24550,24584,24770,24779,24824,24851,24859,24875,24914,24974,24986,25015]) (.leaf [25034,25105,25120,25184,25225,25274,25289,25340,25364,25390,25394,25405])) (.node 26380 (.leaf [25465,25484,25600,25604,25640,25694,25934,25948,25969,26050,26065,26369]) (.node 26965 (.leaf [26380,26395,26459,26545,26549,26590,26593,26635,26710,26920,26935,26953]) (.leaf [26965,27020,27040,27130,27223,27259,27265,27274,27280,27295,27325,27340]))))) (.node 29278 (.node 28195 (.node 27605 (.leaf [27358,27370,27415,27445,27460,27490,27491,27524,27535,27538,27550,27580]) (.leaf [27605,27625,27650,27779,27884,28075,28079,28090,28114,28120,28160,28184])) (.node 28780 (.leaf [28195,28214,28405,28525,28540,28570,28585,28600,28690,28699,28705,28768]) (.leaf [28780,28855,28870,29069,29159,29185,29203,29230,29245,29260,29264,29275]))) (.node 30010 (.node 29590 (.leaf [29278,29305,29323,29350,29365,29395,29410,29440,29470,29500,29515,29530]) (.leaf [29590,29638,29740,29743,29894,29905,29924,29935,29939,29965,29974,29980])) (.node 30419 (.leaf [30010,30029,30220,30235,30265,30295,30304,30340,30355,30359,30379,30416]) (.node 30835 (.leaf [30419,30479,30524,30551,30565,30674,30689,30731,30739,30760,30764,30815]) (.leaf [30835,31000,31004,31009,31015,31214,31234,31259,31285,31324,31330,31375])))))) (.node 35830 (.node 33620 (.node 32689 (.node 31964 (.leaf [31405,31451,31460,31540,31586,31675,31750,31825,31829,31879,31904,31945]) (.leaf [31964,32050,32110,32144,32159,32164,32410,32440,32485,32489,32500,32530])) (.node 33145 (.leaf [32689,32695,32710,32740,32770,32794,32815,32869,32935,33025,33040,33130]) (.leaf [33145,33154,33160,33385,33400,33424,33475,33520,33524,33565,33569,33589]))) (.node 34649 (.node 33985 (.leaf [33620,33625,33640,33724,33805,33820,33850,33865,33880,33895,33929,33970]) (.leaf [33985,34115,34139,34150,34184,34225,34255,34265,34300,34319,34525,34559])) (.node 35125 (.leaf [34649,34676,34724,34840,34856,34870,34934,34960,35005,35050,35080,35090]) (.node 35576 (.leaf [35125,35140,35170,35174,35185,35204,35290,35495,35500,35504,35515,35534]) (.leaf [35576,35620,35629,35635,35639,35695,35710,35711,35735,35759,35785,35800]))))) (.node 37739 (.node 37015 (.node 36449 (.leaf [35830,35905,35950,36040,36095,36115,36160,36205,36209,36295,36370,36374]) (.leaf [36449,36664,36671,36689,36700,36725,36775,36790,36820,36824,36989,37000])) (.node 37345 (.leaf [37015,37030,37085,37090,37105,37120,37124,37150,37270,37285,37319,37330]) (.leaf [37345,37346,37360,37384,37390,37405,37409,37435,37645,37675,37690,37720]))) (.node 38389 (.node 37990 (.leaf [37739,37765,37780,37781,37810,37811,37825,37885,37915,37930,37945,37975]) (.leaf [37990,37991,38020,38050,38095,38110,38140,38155,38174,38185,38225,38260])) (.node 39239 (.leaf [38389,38419,38474,38494,38519,38564,38800,38845,38920,38924,39130,39154]) (.node 40420 (.leaf [39239,39295,39310,39340,39790,39808,39835,39869,39925,40030,40165,40240]) (.leaf [40420,40450,40465,40480,40495,40525,40555,40585,40699]))))))))

set_option maxRecDepth 100000 in
private def t53 : Tree :=
  (.node 21284 (.node 12569 (.node 8819 (.node 5606 (.node 4784 (.leaf [2384,2669,2804,3989,4019,4154,4184,4244,4601,4619,4661,4769]) (.leaf [4784,4859,4949,5144,5174,5216,5264,5279,5474,5504,5564,5579])) (.node 6629 (.leaf [5606,5609,5636,5639,5669,5774,5999,6056,6224,6269,6299,6329]) (.leaf [6629,6764,7079,7649,7754,8144,8204,8444,8474,8489,8534,8804]))) (.node 10064 (.node 9794 (.leaf [8819,8864,8879,8909,8960,9074,9209,9215,9404,9464,9569,9764]) (.leaf [9794,9809,9839,9854,9884,9899,9929,9944,9974,10010,10019,10049])) (.node 10544 (.leaf [10064,10184,10259,10289,10355,10394,10415,10424,10430,10454,10469,10529]) (.node 11174 (.leaf [10544,10559,10625,10634,10679,10919,10949,11009,11039,11054,11114,11129]) (.leaf [11174,11219,11249,11384,11684,11714,12029,12044,12074,12164,12449,12539]))))) (.node 17114 (.node 14879 (.node 13394 (.leaf [12569,12599,12659,12674,12704,12734,12764,13064,13094,13199,13259,13364]) (.leaf [13394,13424,13514,13604,13724,13754,13841,14144,14594,14654,14714,14759])) (.node 15344 (.leaf [14879,14894,14909,14924,14969,14999,15209,15239,15254,15284,15299,15329]) (.leaf [15344,15374,15464,15569,15674,16199,16304,16454,16859,17024,17054,17069]))) (.node 19664 (.node 18614 (.leaf [17114,17144,17384,17489,17564,17609,17684,18134,18344,18389,18434,18479]) (.leaf [18614,18869,18884,18929,19004,19139,19214,19499,19529,19544,19619,19634])) (.node 19949 (.leaf [19664,19679,19694,19709,19754,19769,19784,19799,19829,19874,19904,19919]) (.node 20816 (.leaf [19949,19964,20024,20036,20039,20129,20246,20294,20591,20684,20726,20789]) (.leaf [20816,20954,20984,21011,21014,21059,21074,21089,21104,21119,21149,21239])))))) (.node 30689 (.node 24809 (.node 22754 (.node 22079 (.leaf [21284,21359,21431,21434,21734,21779,21809,21854,21905,21944,21974,22004]) (.leaf [22079,22094,22100,22109,22334,22439,22634,22649,22679,22700,22724,22739])) (.node 24149 (.leaf [22754,22769,23129,23264,23294,23315,23459,23909,23954,24059,24089,24119]) (.leaf [24149,24164,24209,24224,24254,24314,24329,24449,24494,24539,24569,24584]))) (.node 27179 (.node 25574 (.leaf [24809,24914,24944,25064,25079,25304,25319,25349,25364,25409,25439,25514]) (.leaf [25574,25634,25694,25934,25979,26099,26129,26135,26294,26684,26924,27059])) (.node 28499 (.leaf [27179,27674,27704,27749,27779,27794,27824,27839,27854,27869,28289,28439]) (.node 30224 (.leaf [28499,28544,28874,29099,29159,29354,29684,29729,29759,29819,29939,29984]) (.leaf [30224,30269,30344,30359,30389,30524,30584,30599,30629,30644,30659,30674]))))) (.node 36074 (.node 33359 (.node 32564 (.leaf [30689,30719,30929,31304,31349,31394,31409,31619,31664,31814,32009,32369]) (.leaf [32564,32609,32699,32714,32729,32744,32789,32804,32819,32834,33059,33074])) (.node 34619 (.leaf [33359,33884,34184,34214,34229,34274,34289,34304,34514,34544,34559,34604]) (.leaf [34619,34634,34649,34769,34874,34979,35054,35114,35309,35549,35639,35999]))) (.node 38999 (.node 37679 (.leaf [36074,36284,36434,36659,36794,36944,36959,36989,37079,37124,37229,37364]) (.leaf [37679,37859,37904,37934,38174,38279,38414,38594,38834,38894,38939,38969])) (.node 39539 (.leaf [38999,39059,39074,39089,39104,39134,39179,39224,39269,39464,39494,39509]) (.node 40379 (.leaf [39539,39554,39569,39599,39794,39824,39839,39914,39929,40289,40304,40334]) (.leaf [40379,40394,40409,40424,40484,40499,40529,40544,40574,40589])))))))

set_option maxRecDepth 100000 in
private def t54 : Tree :=
  (.node 22004 (.node 12238 (.node 5825 (.node 3836 (.leaf [2608,2639,2930,2965,3073,3119,3358,3604,3613,3625,3664,3755]) (.leaf [3836,3929,4159,4174,4184,4195,4819,4984,5479,5564,5608,5659])) (.node 8278 (.leaf [5825,6175,6433,6835,6959,7063,7228,7333,7384,7424,7784,8209]) (.node 9838 (.leaf [8278,8383,8384,8405,8534,8578,8785,9214,9281,9550,9553,9784]) (.leaf [9838,9943,10255,10946,10993,11129,11188,11450,11689,12118,12229,12235])))) (.node 14900 (.node 13819 (.leaf [12238,12514,12604,12838,12859,13259,13273,13405,13468,13529,13694,13814]) (.leaf [13819,13828,14069,14080,14090,14164,14209,14293,14305,14555,14623,14845])) (.node 17024 (.leaf [14900,14924,14944,15199,15734,15874,16240,16270,16430,16723,16768,16994]) (.node 18523 (.leaf [17024,17045,17059,17098,17474,17545,17726,17845,17885,17983,18139,18509]) (.leaf [18523,18539,18619,18673,18763,18800,18959,19009,19049,19166,19258,21973]))))) (.node 30673 (.node 26339 (.node 23875 (.leaf [22004,22078,22210,22339,22654,22759,22918,22975,22979,23254,23470,23479]) (.leaf [23875,24109,24133,24415,24469,24569,24815,25010,25226,25648,26069,26129])) (.node 27265 (.leaf [26339,26494,26599,26696,26924,26965,26968,26995,27049,27089,27224,27250]) (.node 29350 (.leaf [27265,27373,27839,27868,28124,28160,28361,28528,28693,28739,28825,28829]) (.leaf [29350,29368,29534,29564,29774,29981,30014,30224,30265,30358,30404,30655])))) (.node 37094 (.node 32734 (.leaf [30673,30794,30874,30928,31504,31708,31834,31985,32128,32474,32479,32645]) (.node 34975 (.leaf [32734,32815,33358,33359,33395,33469,33625,33989,34214,34309,34858,34870]) (.leaf [34975,35000,35053,35141,35579,35668,35774,35879,36328,36403,36439,37009]))) (.node 38464 (.leaf [37094,37153,37184,37244,37333,37660,37918,37919,37940,37990,38170,38264]) (.node 40078 (.leaf [38464,38488,38894,39074,39179,39310,39454,39463,39583,39595,39914,39964]) (.leaf [40078,40309,40330,40333,40475,40528]))))))

set_option maxRecDepth 100000 in
private def t55 : Tree :=
  (.node 22151 (.node 10444 (.node 5749 (.leaf [2614,2759,2900,2944,3914,3949,4024,4649,4769,4909,5171,5224]) (.leaf [5749,5875,6748,7354,7664,7829,8404,8899,9349,9559,10226,10274])) (.node 14084 (.leaf [10444,10558,10910,11434,11609,11684,12010,12184,13514,13595,13601,14080]) (.node 16528 (.leaf [14084,14120,14210,14308,14659,14680,15769,15824,15934,15950,16280,16385]) (.leaf [16528,17794,18059,18125,18664,18904,19114,19198,21745,21800,21806,21809])))) (.node 30644 (.node 26350 (.leaf [22151,22219,22679,22759,22924,24409,24410,25514,25529,25555,25979,26264]) (.leaf [26350,27169,27170,27536,27544,27860,28256,28264,28334,28579,29254,29305])) (.node 34544 (.leaf [30644,31445,31610,31864,31990,32710,33365,33529,33794,34055,34061,34195]) (.node 39994 (.leaf [34544,34601,35584,35659,36079,37249,37393,37444,37819,38134,39289,39838]) (.leaf [39994,40325,40519])))))

set_option maxRecDepth 100000 in
private def t56 : Tree :=
  (.node 21449 (.node 16244 (.node 10364 (.node 4919 (.leaf [2369,2576,2681,2699,3101,3461,3670,4094,4271,4274,4289,4739]) (.node 7135 (.leaf [4919,5189,5729,5923,6179,6344,6434,6719,6749,6764,7030,7049]) (.leaf [7135,7709,7915,8189,8549,8579,8930,9140,9179,9866,9950,10004]))) (.node 11713 (.leaf [10364,10370,10514,10670,10724,10984,11009,11084,11098,11150,11459,11624]) (.node 14320 (.leaf [11713,11984,12073,12433,12520,12524,12613,12689,12854,12869,13304,14084]) (.leaf [14320,14624,15014,15254,15319,15329,15419,15535,15584,15644,15674,15694])))) (.node 19738 (.node 17464 (.leaf [16244,16315,16489,17099,17159,17359,17374,17398,17419,17434,17440,17449]) (.node 19513 (.leaf [17464,17479,17635,17914,18059,18344,18355,18535,18838,18839,18910,19304]) (.leaf [19513,19528,19543,19588,19600,19603,19604,19633,19663,19678,19693,19708]))) (.node 20729 (.node 19963 (.leaf [19738,19753,19768,19783,19798,19825,19843,19858,19870,19903,19918,19933]) (.leaf [19963,20008,20009,20038,20081,20098,20128,20186,20188,20606,20668,20698])) (.node 21029 (.leaf [20729,20756,20758,20833,20908,20923,20981,20983,20984,20998,21013,21028]) (.leaf [21029,21058,21070,21073,21088,21163,21175,21178,21223,21356,21430,21448]))))) (.node 29503 (.node 25739 (.node 23969 (.leaf [21449,21764,21899,22394,22664,22844,23159,23549,23594,23833,23894,23945]) (.node 25049 (.leaf [23969,24125,24164,24230,24320,24349,24400,24461,24463,24479,24845,24979]) (.leaf [25049,25078,25183,25205,25229,25379,25429,25438,25439,25559,25595,25625]))) (.node 28210 (.leaf [25739,26234,26264,26458,26999,27029,27370,27689,27884,28069,28099,28114]) (.node 28774 (.leaf [28210,28334,28399,28423,28429,28564,28579,28594,28618,28639,28669,28699]) (.leaf [28774,28855,29065,29074,29089,29104,29134,29143,29164,29203,29249,29299])))) (.node 33640 (.node 30419 (.leaf [29503,29563,29584,29659,29683,29734,29794,29833,29893,29959,30029,30340]) (.node 31874 (.leaf [30419,30554,30589,30674,30970,31229,31244,31379,31454,31589,31714,31799]) (.leaf [31874,32069,32104,32174,32555,32654,32804,32819,33149,33160,33479,33494]))) (.node 37319 (.node 35683 (.leaf [33640,33724,34039,34219,34319,34559,34844,34919,34960,35099,35128,35504]) (.leaf [35683,35710,35833,36028,36043,36104,36194,36200,36329,36464,36764,37108])) (.node 40385 (.leaf [37319,37714,37759,37844,38429,38609,38969,39404,39494,40079,40199,40334]) (.leaf [40385,40544,40619,40634,40649,40664,40694,40709,40724,40739]))))))

set_option maxRecDepth 100000 in
private def t57 : Tree :=
  (.leaf [4175,10543,11450,17623,19010,22318,24988,26090,33620,36463,37738,40400])

set_option maxRecDepth 100000 in
private def t58 : Tree :=
  (.node 20695 (.node 19909 (.node 17650 (.leaf [4784,8960,9290,10019,10394,10655,11045,11240,11714,12485,12569,12605]) (.leaf [17650,19489,19519,19534,19564,19589,19675,19819,19834,19855,19864,19894])) (.node 20224 (.leaf [19909,19924,19939,19940,19990,20029,20039,20089,20159,20164,20179,20194]) (.leaf [20224,20246,20254,20260,20269,20486,20495,20524,20554,20620,20674,20675]))) (.node 24251 (.node 21139 (.leaf [20695,20789,20809,20824,20839,20854,20884,20906,20914,20929,20944,21080]) (.leaf [21139,21140,21184,21214,21265,21326,21349,21409,21424,21740,22769,23951])) (.node 30650 (.leaf [24251,24806,24986,25304,25391,25574,28405,28705,29140,29260,29440,29845]) (.node 35614 (.leaf [30650,30689,31580,31730,32030,32578,32818,33823,33943,34123,34649,35104]) (.leaf [35614,36034,36184,38158,39590,40586])))))

set_option maxRecDepth 100000 in
private def t59 : Tree :=
  (.node 25670 (.leaf [19693,19918,20263,20863,21058,21148,21448,24125,24320,24575,24800,25100]) (.leaf [25670,39170]))

set_option maxRecDepth 100000 in
private def t60 : Tree :=
  (.node 23473 (.node 12614 (.node 5548 (.leaf [3103,3118,4063,4079,4168,4274,4949,4993,5143,5144,5234,5503]) (.leaf [5548,6830,7228,8159,8444,10034,10114,10273,11284,11644,12044,12613])) (.node 17054 (.leaf [12614,13064,13723,13814,14488,14833,14999,15229,15703,16310,16333,17023]) (.leaf [17054,18434,18448,18509,18869,18959,21779,21839,22678,22753,23323,23324]))) (.node 33463 (.node 28439 (.leaf [23473,23569,24778,25394,25528,26129,27223,27515,27598,27778,27794,28409]) (.leaf [28439,29158,29729,29774,29999,30884,30905,31214,31969,32863,33359,33388])) (.node 37663 (.leaf [33463,33538,34274,35113,35128,35294,36290,36688,36823,36869,37184,37333]) (.leaf [37663,37820,37904,37919,39868,40309,40453,40744]))))

set_option maxRecDepth 100000 in
private def t61 : Tree :=
  (.node 22895 (.node 11245 (.leaf [2950,3505,4255,5051,6340,6415,7735,7819,9100,9505,10375,10984]) (.leaf [11245,11410,13639,14120,14380,14875,15830,16000,16660,17095,17800,18505])) (.node 30880 (.leaf [22895,23080,23314,23485,24250,25645,26605,27130,27460,28256,28354,29305]) (.leaf [30880,31255,32710,33821,36334,36835,37360,37810,38605,39505,40075])))

set_option maxRecDepth 100000 in
private def t62 : Tree :=
  (.node 28664 (.node 14249 (.leaf [2804,2849,3944,5504,5759,5999,7754,7889,10544,11174,11519,12164]) (.leaf [14249,14684,15509,17879,17984,21974,23174,23294,24329,24494,27419,27719])) (.node 40169 (.leaf [28664,29234,29369,30749,31964,33164,35204,35669,36824,37154,39389,39989]) (.leaf [40169,40289])))

set_option maxRecDepth 100000 in
private def t63 : Tree :=
  (.node 20815 (.node 12805 (.node 6325 (.leaf [2350,2800,2860,3565,3595,3700,4885,5020,5245,5635,5815,6265]) (.node 10660 (.leaf [6325,6364,6700,7039,7135,8320,8455,8785,9475,9925,10255,10585]) (.leaf [10660,10714,10999,11290,11314,11380,11599,11944,12529,12565,12595,12679]))) (.node 16309 (.leaf [12805,13165,13234,13414,14215,14629,14659,14875,15010,15244,15250,15949]) (.node 19789 (.leaf [16309,16429,16489,16699,16825,16879,17125,17374,17764,18910,19519,19540]) (.leaf [19789,19855,19960,20029,20065,20110,20179,20245,20524,20590,20725,20734])))) (.node 26290 (.node 22210 (.leaf [20815,20860,20974,20995,21094,21214,21310,21325,21334,21424,21445,22135]) (.node 24778 (.leaf [22210,22345,22699,22960,22975,23290,23590,23794,23950,24229,24553,24775]) (.leaf [24778,24820,24844,25123,25510,25558,25570,25600,25738,25945,26005,26044]))) (.node 32890 (.node 29803 (.leaf [26290,26470,26620,26725,27865,28090,28408,28588,28780,29098,29590,29740]) (.leaf [29803,29938,29965,29974,30904,31384,31720,31819,31915,31999,32149,32569])) (.node 38800 (.leaf [32890,32935,34024,34039,34060,34519,34585,35140,36160,36859,37069,37774]) (.leaf [38800,39100,39475,39883,40030,40315,40654,40660])))))

set_option maxRecDepth 100000 in
private def t64 : Tree :=
  (.node 20530 (.node 13768 (.leaf [4843,5713,6748,7228,7663,7813,8113,9208,10633,10948,13063,13588]) (.leaf [13768,14128,14338,14653,16408,17023,19618,19873,19945,20020,20098,20230])) (.node 29923 (.leaf [20530,20683,21145,21415,22243,23893,25603,28078,28858,29113,29338,29638]) (.leaf [29923,30505,30805,30880,30883,30913,31390,32143,32170,32818,36358,37033])))

set_option maxRecDepth 100000 in
private def t65 : Tree :=
  (.node 28450 (.node 20065 (.leaf [4030,7150,8290,10555,11410,12370,12430,15550,16660,18940,19075,19495]) (.leaf [20065,20185,20590,20785,20995,21355,21715,24355,25315,27355,27460,28090])) (.node 33355 (.leaf [28450,28735,29305,29425,29995,30025,30235,30715,32500,32710,33055,33070]) (.node 40480 (.leaf [33355,33925,35020,35665,35740,36655,37060,37195,37420,37660,37840,38275]) (.leaf [40480]))))

set_option maxRecDepth 100000 in
private def t66 : Tree :=
  (.node 17884 (.leaf [2494,4825,5149,6304,7279,7378,8470,10108,11599,12568,12814,15568]) (.node 32809 (.leaf [17884,19213,22375,22894,23359,24055,24790,24859,26989,29194,29680,32455]) (.leaf [32809,32980,34798,37390,37825,40120,40423,40585])))

set_option maxRecDepth 100000 in
private def t67 : Tree :=
  (.node 21974 (.node 12689 (.leaf [4184,5189,5504,8534,8864,9434,9869,9959,10004,10544,10964,11174]) (.leaf [12689,14954,15314,17069,19619,19739,19874,20084,20654,21089,21179,21899])) (.node 34844 (.leaf [21974,22709,24239,24494,25274,25379,27854,30659,31244,32774,34304,34634]) (.leaf [34844,38804,39014,39164,39584,39884,40364,40559])))

set_option maxRecDepth 100000 in
private def t68 : Tree :=
  (.node 40408 (.leaf [3364,5239,9238,12364,14968,16468,16699,17959,26284,28783,33514,35908]) (.leaf [40408]))

set_option maxRecDepth 100000 in
private def t69 : Tree :=
  (.node 20179 (.leaf [4603,5068,5683,5818,6073,6268,13573,18970,19525,19609,19729,20089]) (.node 28780 (.leaf [20179,20200,20485,20665,20974,21100,21139,21214,21319,21445,28210,28690]) (.leaf [28780,29230,29920])))

set_option maxRecDepth 100000 in
private def t70 : Tree :=
  (.leaf [3019,6199,10249,12019,18514,21889,26389,35044])

set_option maxRecDepth 100000 in
private def t71 : Tree :=
  (.leaf [17389,19588,19963,20068,20683,20983,21193,28084,28474,29104,29719,29914])

set_option maxRecDepth 100000 in
private def t72 : Tree :=
  (.leaf [19609,20059,20179,20899,21244,21304])

set_option maxRecDepth 100000 in
private def t73 : Tree :=
  (.node 35830 (.leaf [2569,6265,7699,8080,9109,14230,22264,23170,24145,25294,31285,35209]) (.leaf [35830,37390,37825,37924,38800]))

set_option maxRecDepth 100000 in
private def t74 : Tree :=
  (.leaf [16228,19048,35278,40408])

set_option maxRecDepth 100000 in
private def t75 : Tree :=
  (.leaf [5845,11650,14185,24955,27775])

set_option maxRecDepth 100000 in
private def t76 : Tree :=
  (.node 21244 (.node 14353 (.node 9314 (.node 6134 (.leaf [2744,3464,3599,3853,4549,4739,4843,4844,5110,5500,5774,5849]) (.leaf [6134,6139,6386,6760,6764,6929,7198,7199,7729,7753,8444,9194])) (.node 11549 (.leaf [9314,9554,9899,9958,9995,10349,10364,10454,10490,10594,11054,11275]) (.leaf [11549,11579,11593,11624,11653,11999,12434,12838,13108,13199,13495,13588]))) (.node 19069 (.node 15718 (.leaf [14353,14354,14615,14710,14788,14944,14953,14999,15325,15605,15674,15715]) (.leaf [15718,15955,16003,16004,16408,16849,17054,17353,17473,18479,18809,18868])) (.node 20939 (.leaf [19069,19244,19564,19609,19616,19768,20006,20059,20179,20534,20605,20729]) (.leaf [20939,20980,20995,21010,21025,21055,21058,21070,21074,21085,21088,21100])))) (.node 28693 (.node 24949 (.node 23480 (.leaf [21244,21304,21343,21380,21644,21649,22183,22229,22664,23263,23264,23458]) (.leaf [23480,23563,23578,23819,23893,23999,24140,24244,24254,24350,24449,24850])) (.node 27595 (.leaf [24949,25034,25318,25348,25469,25559,25570,25723,25961,27190,27193,27554]) (.leaf [27595,27794,28153,28544,28573,28579,28588,28594,28603,28618,28648,28678]))) (.node 33970 (.node 31465 (.leaf [28693,28708,28709,28804,29515,29999,30554,30724,30958,31378,31408,31409]) (.leaf [31465,31483,31498,31555,31870,31885,31915,31945,31960,31990,32005,32009])) (.node 38141 (.leaf [33970,34154,34274,35083,35125,35309,35999,36070,36208,36358,36778,36959]) (.leaf [38141,38218,38815,39920,40300,40483,40754])))))

set_option maxRecDepth 100000 in
private def t77 : Tree :=
  (.leaf [5054,17549,22904,29069,31829,36209,37409])

set_option maxRecDepth 100000 in
private def t78 : Tree :=
  (.node 23369 (.node 16285 (.node 12250 (.leaf [3745,4520,4529,5980,5984,7235,8185,8810,9899,11054,11369,12160]) (.leaf [12250,12430,12724,13105,14174,14455,15320,15565,15700,15715,15745,15835])) (.node 19870 (.leaf [16285,16631,17449,17774,18089,18700,19280,19601,19799,19825,19840,19855]) (.leaf [19870,19895,19900,19915,19930,19940,19946,19960,20749,20884,22150,22901]))) (.node 30989 (.node 28109 (.leaf [23369,23504,24220,24254,24355,25930,25975,26065,26309,26995,27355,27844]) (.leaf [28109,28349,28834,29065,29080,29095,29110,29140,29170,29200,30235,30850])) (.node 33730 (.leaf [30989,31240,31316,31744,31820,32129,32459,32801,33115,33685,33700,33715]) (.node 36685 (.leaf [33730,33760,33820,34799,34955,35770,35995,36010,36040,36070,36130,36359]) (.leaf [36685,37249,37255,37694,38230,38324,38474,38576,38935,39895])))))

set_option maxRecDepth 100000 in
private def t79 : Tree :=
  (.node 18464 (.node 9029 (.leaf [4484,4514,4529,4574,4664,5249,5831,6674,8939,8969,8984,9014]) (.leaf [9029,9044,9059,11249,11279,11294,11339,11369,12644,13154,13739,15659])) (.node 24779 (.leaf [18464,20159,20174,20189,20204,20234,20249,20264,20279,21929,22130,22709]) (.node 33464 (.leaf [24779,24809,24824,24869,24884,24899,25289,26174,28454,30659,31259,31889]) (.leaf [33464,34634,34934,35249,36689,36929,38879,39149]))))

set_option maxRecDepth 100000 in
private def t80 : Tree :=
  (.node 19078 (.leaf [4054,7616,8284,10453,10459,12400,12404,14824,16330,16858,16954,18994]) (.node 40355 (.leaf [19078,23428,27295,27598,28810,30269,31723,31993,32695,33535,36253,36289]) (.leaf [40355,40474,40498])))

set_option maxRecDepth 100000 in
private def t81 : Tree :=
  (.node 27739 (.leaf [4249,4679,8464,10379,11669,12731,12739,14944,22634,23494,25484,25684]) (.leaf [27739,34294,34720,37025,38599]))

set_option maxRecDepth 100000 in
private def t82 : Tree :=
  (.node 24890 (.node 20158 (.leaf [3656,5279,8110,9134,9500,12704,13094,15874,18389,18715,19525,20005]) (.leaf [20158,20188,20203,20233,20248,20263,20278,20293,20579,21161,21944,23789])) (.node 29863 (.leaf [24890,25409,25565,28499,29224,29239,29254,29269,29299,29329,29344,29359]) (.leaf [29863,30019,31349,31949,32824,34979,35279,36403,36794,36944])))

set_option maxRecDepth 100000 in
private def t83 : Tree :=
  (.leaf [12238])

set_option maxRecDepth 100000 in
private def t84 : Tree :=
  (.node 21400 (.leaf [10505,12185,20075,20974,20989,21004,21026,21049,21064,21079,21094,21109]) (.leaf [21400,24386,28840,33358]))

set_option maxRecDepth 100000 in
private def t85 : Tree :=
  (.leaf [20668])

set_option maxRecDepth 100000 in
private def t86 : Tree :=
  (.node 37093 (.leaf [7978,9223,13499,18740,23194,24253,26054,26308,29144,32698,33598,34849]) (.leaf [37093,39208]))

set_option maxRecDepth 100000 in
private def t87 : Tree :=
  (.leaf [6160,8410,10361,10420,14815,16294,23335,25550,31960,40465])

set_option maxRecDepth 100000 in
private def t88 : Tree :=
  (.leaf [8444,14999,17054,19244,27794,29999,34274,38489])

set_option maxRecDepth 100000 in
private def t89 : Tree :=
  (.node 21739 (.leaf [3085,4585,12670,12820,13645,14149,15469,19564,19585,19765,20254,21730]) (.leaf [21739,24163,24550,27670,30424,32794]))

set_option maxRecDepth 100000 in
private def t90 : Tree :=
  (.leaf [17368,23473,28588,31393,31900])

set_option maxRecDepth 100000 in
private def t91 : Tree :=
  (.leaf [15820,19945,26050,29185,33805,36115])

set_option maxRecDepth 100000 in
private def t92 : Tree :=
  (.leaf [2665,9970,13099,26359])

set_option maxRecDepth 100000 in
private def t93 : Tree :=
  (.leaf [4619,9074,11384,20294,24914])

set_option maxRecDepth 100000 in
private def t94 : Tree :=
  (.leaf [3988])

set_option maxRecDepth 100000 in
private def t95 : Tree :=
  (.leaf [6298,19915,20119,20569,29170])

set_option maxRecDepth 100000 in
private def t96 : Tree :=
  (.leaf [20173])

set_option maxRecDepth 100000 in
private def t97 : Tree :=
  (.leaf [21019])

set_option maxRecDepth 100000 in
private def t98 : Tree :=
  (.leaf [12829,39400])

set_option maxRecDepth 100000 in
private def t99 : Tree :=
  (.leaf [13408])

set_option maxRecDepth 100000 in
private def t100 : Tree :=
  (.leaf [38425])

set_option maxRecDepth 100000 in
private def t101 : Tree :=
  (.leaf [40754])

set_option maxRecDepth 100000 in
private def tree (r : ℕ) : Tree :=
  if r < 6113142872404227834840443898241613032969 then
    if r < 168749965921 then
      if r < 8388609 then
        if r < 417 then
          if r < 57 then
            if r < 9 then
              if r = 3 then t0 else .nil
            else
              if r < 19 then
                if r = 9 then t1 else .nil
              else
                if r = 19 then t2 else .nil
          else
            if r < 139 then
              if r = 57 then t3 else .nil
            else
              if r < 171 then
                if r = 139 then t4 else .nil
              else
                if r = 171 then t5 else .nil
        else
          if r < 7923 then
            if r < 1251 then
              if r = 417 then t6 else .nil
            else
              if r < 2641 then
                if r = 1251 then t7 else .nil
              else
                if r = 2641 then t8 else .nil
          else
            if r < 23769 then
              if r = 7923 then t9 else .nil
            else
              if r < 2796203 then
                if r = 23769 then t10 else .nil
              else
                if r = 2796203 then t11 else .nil
      else
        if r < 1166016651 then
          if r < 159383571 then
            if r < 25165827 then
              if r = 8388609 then t12 else .nil
            else
              if r < 53127857 then
                if r = 25165827 then t13 else .nil
              else
                if r = 53127857 then t14 else .nil
          else
            if r < 388672217 then
              if r = 159383571 then t15 else .nil
            else
              if r < 478150713 then
                if r = 388672217 then t16 else .nil
              else
                if r = 478150713 then t17 else .nil
        else
          if r < 7384772123 then
            if r < 1434452139 then
              if r = 1166016651 then t18 else .nil
            else
              if r < 3498049953 then
                if r = 1434452139 then t19 else .nil
              else
                if r = 3498049953 then t20 else .nil
          else
            if r < 22154316369 then
              if r < 10494149859 then
                if r = 7384772123 then t21 else .nil
              else
                if r = 10494149859 then t22 else .nil
            else
              if r < 66462949107 then
                if r = 22154316369 then t23 else .nil
              else
                if r = 66462949107 then t24 else .nil
    else
      if r < 1415577482874593889 then
        if r < 28856244172491 then
          if r < 3206249352499 then
            if r < 506249897763 then
              if r = 168749965921 then t25 else .nil
            else
              if r < 1518749693289 then
                if r = 506249897763 then t26 else .nil
              else
                if r = 1518749693289 then t27 else .nil
          else
            if r < 9618748057497 then
              if r = 3206249352499 then t28 else .nil
            else
              if r < 23456245263019 then
                if r = 9618748057497 then t29 else .nil
              else
                if r = 23456245263019 then t30 else .nil
        else
          if r < 445668659997361 then
            if r < 70368735789057 then
              if r = 28856244172491 then t31 else .nil
            else
              if r < 211106207367171 then
                if r = 70368735789057 then t32 else .nil
              else
                if r = 211106207367171 then t33 else .nil
          else
            if r < 4011017939976249 then
              if r < 1337005979992083 then
                if r = 445668659997361 then t34 else .nil
              else
                if r = 1337005979992083 then t35 else .nil
            else
              if r < 471859160958197963 then
                if r = 4011017939976249 then t36 else .nil
              else
                if r = 471859160958197963 then t37 else .nil
      else
        if r < 196765270119568550571 then
          if r < 26895972174617283891 then
            if r < 4246732448623781667 then
              if r = 1415577482874593889 then t38 else .nil
            else
              if r < 8965324058205761297 then
                if r = 4246732448623781667 then t39 else .nil
              else
                if r = 8965324058205761297 then t40 else .nil
          else
            if r < 65588423373189516857 then
              if r = 26895972174617283891 then t41 else .nil
            else
              if r < 80687916523851851673 then
                if r = 65588423373189516857 then t42 else .nil
              else
                if r = 80687916523851851673 then t43 else .nil
        else
          if r < 1246180044090600820283 then
            if r < 242063749571555555019 then
              if r = 196765270119568550571 then t44 else .nil
            else
              if r < 590295810358705651713 then
                if r = 242063749571555555019 then t45 else .nil
              else
                if r = 590295810358705651713 then t46 else .nil
          else
            if r < 3738540132271802460849 then
              if r < 1770887431076116955139 then
                if r = 1246180044090600820283 then t47 else .nil
              else
                if r = 1770887431076116955139 then t48 else .nil
            else
              if r < 11215620396815407382547 then
                if r = 3738540132271802460849 then t49 else .nil
              else
                if r = 11215620396815407382547 then t50 else .nil
  else
    if r < 1031592651388417498465644524300784591137588199449449 then
      if r < 17093588439245319084464353749594893087627016707 then
        if r < 1045347431181122959757715906599315828637699 then
          if r < 116149714575680328861968434066590647626411 then
            if r < 18339428617212683504521331694724839098907 then
              if r = 6113142872404227834840443898241613032969 then t51 else .nil
            else
              if r < 55018285851638050513563995084174517296721 then
                if r = 18339428617212683504521331694724839098907 then t52 else .nil
              else
                if r = 55018285851638050513563995084174517296721 then t53 else .nil
          else
            if r < 348449143727040986585905302199771942879233 then
              if r = 116149714575680328861968434066590647626411 then t54 else .nil
            else
              if r < 849726859264187669042821701855584211582691 then
                if r = 348449143727040986585905302199771942879233 then t55 else .nil
              else
                if r = 849726859264187669042821701855584211582691 then t56 else .nil
        else
          if r < 16144810326019565711813612335256100020071129 then
            if r < 2549180577792563007128465105566752634748073 then
              if r = 1045347431181122959757715906599315828637699 then t57 else .nil
            else
              if r < 7647541733377689021385395316700257904244219 then
                if r = 2549180577792563007128465105566752634748073 then t58 else .nil
              else
                if r = 7647541733377689021385395316700257904244219 then t59 else .nil
          else
            if r < 48434430978058697135440837005768300060213387 then
              if r = 16144810326019565711813612335256100020071129 then t60 else .nil
            else
              if r < 145303292934176091406322511017304900180640161 then
                if r = 48434430978058697135440837005768300060213387 then t61 else .nil
              else
                if r = 145303292934176091406322511017304900180640161 then t62 else .nil
      else
        if r < 2376008793055099352740545171193690139180155322273 then
          if r < 324778180345661062604822721242302968664913317433 then
            if r < 51280765317735957253393061248784679262881050121 then
              if r = 17093588439245319084464353749594893087627016707 then t63 else .nil
            else
              if r < 153842295953207871760179183746354037788643150363 then
                if r = 51280765317735957253393061248784679262881050121 then t64 else .nil
              else
                if r = 153842295953207871760179183746354037788643150363 then t65 else .nil
          else
            if r < 461526887859623615280537551239062113365929451089 then
              if r = 324778180345661062604822721242302968664913317433 then t66 else .nil
            else
              if r < 974334541036983187814468163726908905994739952299 then
                if r = 461526887859623615280537551239062113365929451089 then t67 else .nil
              else
                if r = 974334541036983187814468163726908905994739952299 then t68 else .nil
        else
          if r < 21384079137495894174664906540743211252621397900457 then
            if r < 2923003623110949563443404491180726717984219856897 then
              if r = 2376008793055099352740545171193690139180155322273 then t69 else .nil
            else
              if r < 7128026379165298058221635513581070417540465966819 then
                if r = 2923003623110949563443404491180726717984219856897 then t70 else .nil
              else
                if r = 7128026379165298058221635513581070417540465966819 then t71 else .nil
          else
            if r < 135432501204140663106211074758040337933268853369561 then
              if r < 45144167068046887702070358252680112644422951123187 then
                if r = 21384079137495894174664906540743211252621397900457 then t72 else .nil
              else
                if r = 45144167068046887702070358252680112644422951123187 then t73 else .nil
            else
              if r < 406297503612421989318633224274121013799806560108683 then
                if r = 135432501204140663106211074758040337933268853369561 then t74 else .nil
              else
                if r = 406297503612421989318633224274121013799806560108683 then t75 else .nil
    else
      if r < 2884542466590247174462130615783426776092697536065147642147 then
        if r < 143391378542990032286724588877809058168124759723473411 then
          if r < 9284333862495757486190800718707061320238293795045041 then
            if r < 1218892510837265967955899672822363041399419680326049 then
              if r = 1031592651388417498465644524300784591137588199449449 then t76 else .nil
            else
              if r < 3094777954165252495396933572902353773412764598348347 then
                if r = 1218892510837265967955899672822363041399419680326049 then t77 else .nil
              else
                if r = 3094777954165252495396933572902353773412764598348347 then t78 else .nil
          else
            if r < 19600260376379932470847245961714907231614175789539531 then
              if r = 9284333862495757486190800718707061320238293795045041 then t79 else .nil
            else
              if r < 58800781129139797412541737885144721694842527368618593 then
                if r = 19600260376379932470847245961714907231614175789539531 then t80 else .nil
              else
                if r = 58800781129139797412541737885144721694842527368618593 then t81 else .nil
        else
          if r < 1290522406886910290580521299900281523513122837511260699 then
            if r < 176402343387419392237625213655434165084527582105855779 then
              if r = 143391378542990032286724588877809058168124759723473411 then t82 else .nil
            else
              if r < 430174135628970096860173766633427174504374279170420233 then
                if r = 176402343387419392237625213655434165084527582105855779 then t83 else .nil
              else
                if r = 430174135628970096860173766633427174504374279170420233 then t84 else .nil
          else
            if r < 8173308576950431840343301566035116315583111304237984427 then
              if r < 2724436192316810613447767188678372105194370434745994809 then
                if r = 1290522406886910290580521299900281523513122837511260699 then t85 else .nil
              else
                if r = 2724436192316810613447767188678372105194370434745994809 then t86 else .nil
            else
              if r < 24519925730851295521029904698105348946749333912713953281 then
                if r = 8173308576950431840343301566035116315583111304237984427 then t87 else .nil
              else
                if r = 24519925730851295521029904698105348946749333912713953281 then t88 else .nil
      else
        if r < 400951402856044357250236155593896321876884957513055522258433 then
          if r < 54806306865214696314780481699885108745761253185237805200793 then
            if r < 8653627399770741523386391847350280328278092608195442926441 then
              if r = 2884542466590247174462130615783426776092697536065147642147 then t89 else .nil
            else
              if r < 25960882199312224570159175542050840984834277824586328779323 then
                if r = 8653627399770741523386391847350280328278092608195442926441 then t90 else .nil
              else
                if r = 25960882199312224570159175542050840984834277824586328779323 then t91 else .nil
          else
            if r < 77882646597936673710477526626152522954502833473758986337969 then
              if r = 54806306865214696314780481699885108745761253185237805200793 then t92 else .nil
            else
              if r < 164418920595644088944341445099655326237283759555713415602379 then
                if r = 77882646597936673710477526626152522954502833473758986337969 then t93 else .nil
              else
                if r = 164418920595644088944341445099655326237283759555713415602379 then t94 else .nil
        else
          if r < 7618076654264842787754486956284030115660814192748054922910227 then
            if r < 1202854208568133071750708466781688965630654872539166566775299 then
              if r = 400951402856044357250236155593896321876884957513055522258433 then t95 else .nil
            else
              if r < 3608562625704399215252125400345066896891964617617499700325897 then
                if r = 1202854208568133071750708466781688965630654872539166566775299 then t96 else .nil
              else
                if r = 3608562625704399215252125400345066896891964617617499700325897 then t97 else .nil
          else
            if r < 68562689888383585089790382606556271040947327734732494306192043 then
              if r < 22854229962794528363263460868852090346982442578244164768730681 then
                if r = 7618076654264842787754486956284030115660814192748054922910227 then t98 else .nil
              else
                if r = 22854229962794528363263460868852090346982442578244164768730681 then t99 else .nil
            else
              if r < 205688069665150755269371147819668813122841983204197482918576129 then
                if r = 68562689888383585089790382606556271040947327734732494306192043 then t100 else .nil
              else
                if r = 205688069665150755269371147819668813122841983204197482918576129 then t101 else .nil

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
private theorem s1 : checkT 9 t1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s2 : checkT 19 t2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s3 : checkT 57 t3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : checkT 139 t4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s5 : checkT 171 t5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : checkT 417 t6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s7 : checkT 1251 t7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : checkT 2641 t8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s9 : checkT 7923 t9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : checkT 23769 t10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s11 : checkT 2796203 t11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : checkT 8388609 t12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s13 : checkT 25165827 t13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : checkT 53127857 t14 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s15 : checkT 159383571 t15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : checkT 388672217 t16 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s17 : checkT 478150713 t17 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : checkT 1166016651 t18 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s19 : checkT 1434452139 t19 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : checkT 3498049953 t20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s21 : checkT 7384772123 t21 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : checkT 10494149859 t22 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s23 : checkT 22154316369 t23 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : checkT 66462949107 t24 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s25 : checkT 168749965921 t25 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : checkT 506249897763 t26 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s27 : checkT 1518749693289 t27 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : checkT 3206249352499 t28 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s29 : checkT 9618748057497 t29 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : checkT 23456245263019 t30 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s31 : checkT 28856244172491 t31 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : checkT 70368735789057 t32 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s33 : checkT 211106207367171 t33 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s34 : checkT 445668659997361 t34 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s35 : checkT 1337005979992083 t35 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : checkT 4011017939976249 t36 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s37 : checkT 471859160958197963 t37 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : checkT 1415577482874593889 t38 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s39 : checkT 4246732448623781667 t39 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : checkT 8965324058205761297 t40 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s41 : checkT 26895972174617283891 t41 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : checkT 65588423373189516857 t42 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s43 : checkT 80687916523851851673 t43 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : checkT 196765270119568550571 t44 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s45 : checkT 242063749571555555019 t45 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s46 : checkT 590295810358705651713 t46 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s47 : checkT 1246180044090600820283 t47 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : checkT 1770887431076116955139 t48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s49 : checkT 3738540132271802460849 t49 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : checkT 11215620396815407382547 t50 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s51 : checkT 6113142872404227834840443898241613032969 t51 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s52 : checkT 18339428617212683504521331694724839098907 t52 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s53 : checkT 55018285851638050513563995084174517296721 t53 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s54 : checkT 116149714575680328861968434066590647626411 t54 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s55 : checkT 348449143727040986585905302199771942879233 t55 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : checkT 849726859264187669042821701855584211582691 t56 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s57 : checkT 1045347431181122959757715906599315828637699 t57 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : checkT 2549180577792563007128465105566752634748073 t58 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s59 : checkT 7647541733377689021385395316700257904244219 t59 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : checkT 16144810326019565711813612335256100020071129 t60 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s61 : checkT 48434430978058697135440837005768300060213387 t61 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s62 : checkT 145303292934176091406322511017304900180640161 t62 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : checkT 17093588439245319084464353749594893087627016707 t63 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s64 : checkT 51280765317735957253393061248784679262881050121 t64 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s65 : checkT 153842295953207871760179183746354037788643150363 t65 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s66 : checkT 324778180345661062604822721242302968664913317433 t66 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s67 : checkT 461526887859623615280537551239062113365929451089 t67 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s68 : checkT 974334541036983187814468163726908905994739952299 t68 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s69 : checkT 2376008793055099352740545171193690139180155322273 t69 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s70 : checkT 2923003623110949563443404491180726717984219856897 t70 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s71 : checkT 7128026379165298058221635513581070417540465966819 t71 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s72 : checkT 21384079137495894174664906540743211252621397900457 t72 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s73 : checkT 45144167068046887702070358252680112644422951123187 t73 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s74 : checkT 135432501204140663106211074758040337933268853369561 t74 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s75 : checkT 406297503612421989318633224274121013799806560108683 t75 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s76 : checkT 1031592651388417498465644524300784591137588199449449 t76 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s77 : checkT 1218892510837265967955899672822363041399419680326049 t77 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s78 : checkT 3094777954165252495396933572902353773412764598348347 t78 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s79 : checkT 9284333862495757486190800718707061320238293795045041 t79 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s80 : checkT 19600260376379932470847245961714907231614175789539531 t80 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s81 : checkT 58800781129139797412541737885144721694842527368618593 t81 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s82 : checkT 143391378542990032286724588877809058168124759723473411 t82 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s83 : checkT 176402343387419392237625213655434165084527582105855779 t83 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s84 : checkT 430174135628970096860173766633427174504374279170420233 t84 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s85 : checkT 1290522406886910290580521299900281523513122837511260699 t85 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s86 : checkT 2724436192316810613447767188678372105194370434745994809 t86 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s87 : checkT 8173308576950431840343301566035116315583111304237984427 t87 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s88 : checkT 24519925730851295521029904698105348946749333912713953281 t88 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s89 : checkT 2884542466590247174462130615783426776092697536065147642147 t89 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s90 : checkT 8653627399770741523386391847350280328278092608195442926441 t90 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s91 : checkT 25960882199312224570159175542050840984834277824586328779323 t91 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s92 : checkT 54806306865214696314780481699885108745761253185237805200793 t92 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s93 : checkT 77882646597936673710477526626152522954502833473758986337969 t93 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s94 : checkT 164418920595644088944341445099655326237283759555713415602379 t94 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s95 : checkT 400951402856044357250236155593896321876884957513055522258433 t95 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s96 : checkT 1202854208568133071750708466781688965630654872539166566775299 t96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s97 : checkT 3608562625704399215252125400345066896891964617617499700325897 t97 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s98 : checkT 7618076654264842787754486956284030115660814192748054922910227 t98 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s99 : checkT 22854229962794528363263460868852090346982442578244164768730681 t99 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s100 : checkT 68562689888383585089790382606556271040947327734732494306192043 t100 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s101 : checkT 205688069665150755269371147819668813122841983204197482918576129 t101 = true := by decide +kernel

private theorem closed (r : ℕ) : checkT r (tree r) = true := by
  rw [tree]
  by_cases h2 : r < 6113142872404227834840443898241613032969
  · rw [if_pos h2]
    by_cases h4 : r < 168749965921
    · rw [if_pos h4]
      by_cases h6 : r < 8388609
      · rw [if_pos h6]
        by_cases h8 : r < 417
        · rw [if_pos h8]
          by_cases h10 : r < 57
          · rw [if_pos h10]
            by_cases h12 : r < 9
            · rw [if_pos h12]
              by_cases hD : r = 3
              · rw [if_pos hD]; subst hD; exact s0
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 19
              · rw [if_pos h14]
                by_cases hD : r = 9
                · rw [if_pos hD]; subst hD; exact s1
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 19
                · rw [if_pos hD]; subst hD; exact s2
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 139
            · rw [if_pos h12]
              by_cases hD : r = 57
              · rw [if_pos hD]; subst hD; exact s3
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 171
              · rw [if_pos h14]
                by_cases hD : r = 139
                · rw [if_pos hD]; subst hD; exact s4
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 171
                · rw [if_pos hD]; subst hD; exact s5
                · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 7923
          · rw [if_pos h10]
            by_cases h12 : r < 1251
            · rw [if_pos h12]
              by_cases hD : r = 417
              · rw [if_pos hD]; subst hD; exact s6
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 2641
              · rw [if_pos h14]
                by_cases hD : r = 1251
                · rw [if_pos hD]; subst hD; exact s7
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 2641
                · rw [if_pos hD]; subst hD; exact s8
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 23769
            · rw [if_pos h12]
              by_cases hD : r = 7923
              · rw [if_pos hD]; subst hD; exact s9
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 2796203
              · rw [if_pos h14]
                by_cases hD : r = 23769
                · rw [if_pos hD]; subst hD; exact s10
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 2796203
                · rw [if_pos hD]; subst hD; exact s11
                · rw [if_neg hD]; rfl
      · rw [if_neg h6]
        by_cases h8 : r < 1166016651
        · rw [if_pos h8]
          by_cases h10 : r < 159383571
          · rw [if_pos h10]
            by_cases h12 : r < 25165827
            · rw [if_pos h12]
              by_cases hD : r = 8388609
              · rw [if_pos hD]; subst hD; exact s12
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 53127857
              · rw [if_pos h14]
                by_cases hD : r = 25165827
                · rw [if_pos hD]; subst hD; exact s13
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 53127857
                · rw [if_pos hD]; subst hD; exact s14
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 388672217
            · rw [if_pos h12]
              by_cases hD : r = 159383571
              · rw [if_pos hD]; subst hD; exact s15
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 478150713
              · rw [if_pos h14]
                by_cases hD : r = 388672217
                · rw [if_pos hD]; subst hD; exact s16
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 478150713
                · rw [if_pos hD]; subst hD; exact s17
                · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 7384772123
          · rw [if_pos h10]
            by_cases h12 : r < 1434452139
            · rw [if_pos h12]
              by_cases hD : r = 1166016651
              · rw [if_pos hD]; subst hD; exact s18
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 3498049953
              · rw [if_pos h14]
                by_cases hD : r = 1434452139
                · rw [if_pos hD]; subst hD; exact s19
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 3498049953
                · rw [if_pos hD]; subst hD; exact s20
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 22154316369
            · rw [if_pos h12]
              by_cases h14 : r < 10494149859
              · rw [if_pos h14]
                by_cases hD : r = 7384772123
                · rw [if_pos hD]; subst hD; exact s21
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 10494149859
                · rw [if_pos hD]; subst hD; exact s22
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 66462949107
              · rw [if_pos h14]
                by_cases hD : r = 22154316369
                · rw [if_pos hD]; subst hD; exact s23
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 66462949107
                · rw [if_pos hD]; subst hD; exact s24
                · rw [if_neg hD]; rfl
    · rw [if_neg h4]
      by_cases h6 : r < 1415577482874593889
      · rw [if_pos h6]
        by_cases h8 : r < 28856244172491
        · rw [if_pos h8]
          by_cases h10 : r < 3206249352499
          · rw [if_pos h10]
            by_cases h12 : r < 506249897763
            · rw [if_pos h12]
              by_cases hD : r = 168749965921
              · rw [if_pos hD]; subst hD; exact s25
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 1518749693289
              · rw [if_pos h14]
                by_cases hD : r = 506249897763
                · rw [if_pos hD]; subst hD; exact s26
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 1518749693289
                · rw [if_pos hD]; subst hD; exact s27
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 9618748057497
            · rw [if_pos h12]
              by_cases hD : r = 3206249352499
              · rw [if_pos hD]; subst hD; exact s28
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 23456245263019
              · rw [if_pos h14]
                by_cases hD : r = 9618748057497
                · rw [if_pos hD]; subst hD; exact s29
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 23456245263019
                · rw [if_pos hD]; subst hD; exact s30
                · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 445668659997361
          · rw [if_pos h10]
            by_cases h12 : r < 70368735789057
            · rw [if_pos h12]
              by_cases hD : r = 28856244172491
              · rw [if_pos hD]; subst hD; exact s31
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 211106207367171
              · rw [if_pos h14]
                by_cases hD : r = 70368735789057
                · rw [if_pos hD]; subst hD; exact s32
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 211106207367171
                · rw [if_pos hD]; subst hD; exact s33
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 4011017939976249
            · rw [if_pos h12]
              by_cases h14 : r < 1337005979992083
              · rw [if_pos h14]
                by_cases hD : r = 445668659997361
                · rw [if_pos hD]; subst hD; exact s34
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 1337005979992083
                · rw [if_pos hD]; subst hD; exact s35
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 471859160958197963
              · rw [if_pos h14]
                by_cases hD : r = 4011017939976249
                · rw [if_pos hD]; subst hD; exact s36
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 471859160958197963
                · rw [if_pos hD]; subst hD; exact s37
                · rw [if_neg hD]; rfl
      · rw [if_neg h6]
        by_cases h8 : r < 196765270119568550571
        · rw [if_pos h8]
          by_cases h10 : r < 26895972174617283891
          · rw [if_pos h10]
            by_cases h12 : r < 4246732448623781667
            · rw [if_pos h12]
              by_cases hD : r = 1415577482874593889
              · rw [if_pos hD]; subst hD; exact s38
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 8965324058205761297
              · rw [if_pos h14]
                by_cases hD : r = 4246732448623781667
                · rw [if_pos hD]; subst hD; exact s39
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 8965324058205761297
                · rw [if_pos hD]; subst hD; exact s40
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 65588423373189516857
            · rw [if_pos h12]
              by_cases hD : r = 26895972174617283891
              · rw [if_pos hD]; subst hD; exact s41
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 80687916523851851673
              · rw [if_pos h14]
                by_cases hD : r = 65588423373189516857
                · rw [if_pos hD]; subst hD; exact s42
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 80687916523851851673
                · rw [if_pos hD]; subst hD; exact s43
                · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 1246180044090600820283
          · rw [if_pos h10]
            by_cases h12 : r < 242063749571555555019
            · rw [if_pos h12]
              by_cases hD : r = 196765270119568550571
              · rw [if_pos hD]; subst hD; exact s44
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 590295810358705651713
              · rw [if_pos h14]
                by_cases hD : r = 242063749571555555019
                · rw [if_pos hD]; subst hD; exact s45
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 590295810358705651713
                · rw [if_pos hD]; subst hD; exact s46
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 3738540132271802460849
            · rw [if_pos h12]
              by_cases h14 : r < 1770887431076116955139
              · rw [if_pos h14]
                by_cases hD : r = 1246180044090600820283
                · rw [if_pos hD]; subst hD; exact s47
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 1770887431076116955139
                · rw [if_pos hD]; subst hD; exact s48
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 11215620396815407382547
              · rw [if_pos h14]
                by_cases hD : r = 3738540132271802460849
                · rw [if_pos hD]; subst hD; exact s49
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 11215620396815407382547
                · rw [if_pos hD]; subst hD; exact s50
                · rw [if_neg hD]; rfl
  · rw [if_neg h2]
    by_cases h4 : r < 1031592651388417498465644524300784591137588199449449
    · rw [if_pos h4]
      by_cases h6 : r < 17093588439245319084464353749594893087627016707
      · rw [if_pos h6]
        by_cases h8 : r < 1045347431181122959757715906599315828637699
        · rw [if_pos h8]
          by_cases h10 : r < 116149714575680328861968434066590647626411
          · rw [if_pos h10]
            by_cases h12 : r < 18339428617212683504521331694724839098907
            · rw [if_pos h12]
              by_cases hD : r = 6113142872404227834840443898241613032969
              · rw [if_pos hD]; subst hD; exact s51
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 55018285851638050513563995084174517296721
              · rw [if_pos h14]
                by_cases hD : r = 18339428617212683504521331694724839098907
                · rw [if_pos hD]; subst hD; exact s52
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 55018285851638050513563995084174517296721
                · rw [if_pos hD]; subst hD; exact s53
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 348449143727040986585905302199771942879233
            · rw [if_pos h12]
              by_cases hD : r = 116149714575680328861968434066590647626411
              · rw [if_pos hD]; subst hD; exact s54
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 849726859264187669042821701855584211582691
              · rw [if_pos h14]
                by_cases hD : r = 348449143727040986585905302199771942879233
                · rw [if_pos hD]; subst hD; exact s55
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 849726859264187669042821701855584211582691
                · rw [if_pos hD]; subst hD; exact s56
                · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 16144810326019565711813612335256100020071129
          · rw [if_pos h10]
            by_cases h12 : r < 2549180577792563007128465105566752634748073
            · rw [if_pos h12]
              by_cases hD : r = 1045347431181122959757715906599315828637699
              · rw [if_pos hD]; subst hD; exact s57
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 7647541733377689021385395316700257904244219
              · rw [if_pos h14]
                by_cases hD : r = 2549180577792563007128465105566752634748073
                · rw [if_pos hD]; subst hD; exact s58
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 7647541733377689021385395316700257904244219
                · rw [if_pos hD]; subst hD; exact s59
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 48434430978058697135440837005768300060213387
            · rw [if_pos h12]
              by_cases hD : r = 16144810326019565711813612335256100020071129
              · rw [if_pos hD]; subst hD; exact s60
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 145303292934176091406322511017304900180640161
              · rw [if_pos h14]
                by_cases hD : r = 48434430978058697135440837005768300060213387
                · rw [if_pos hD]; subst hD; exact s61
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 145303292934176091406322511017304900180640161
                · rw [if_pos hD]; subst hD; exact s62
                · rw [if_neg hD]; rfl
      · rw [if_neg h6]
        by_cases h8 : r < 2376008793055099352740545171193690139180155322273
        · rw [if_pos h8]
          by_cases h10 : r < 324778180345661062604822721242302968664913317433
          · rw [if_pos h10]
            by_cases h12 : r < 51280765317735957253393061248784679262881050121
            · rw [if_pos h12]
              by_cases hD : r = 17093588439245319084464353749594893087627016707
              · rw [if_pos hD]; subst hD; exact s63
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 153842295953207871760179183746354037788643150363
              · rw [if_pos h14]
                by_cases hD : r = 51280765317735957253393061248784679262881050121
                · rw [if_pos hD]; subst hD; exact s64
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 153842295953207871760179183746354037788643150363
                · rw [if_pos hD]; subst hD; exact s65
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 461526887859623615280537551239062113365929451089
            · rw [if_pos h12]
              by_cases hD : r = 324778180345661062604822721242302968664913317433
              · rw [if_pos hD]; subst hD; exact s66
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 974334541036983187814468163726908905994739952299
              · rw [if_pos h14]
                by_cases hD : r = 461526887859623615280537551239062113365929451089
                · rw [if_pos hD]; subst hD; exact s67
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 974334541036983187814468163726908905994739952299
                · rw [if_pos hD]; subst hD; exact s68
                · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 21384079137495894174664906540743211252621397900457
          · rw [if_pos h10]
            by_cases h12 : r < 2923003623110949563443404491180726717984219856897
            · rw [if_pos h12]
              by_cases hD : r = 2376008793055099352740545171193690139180155322273
              · rw [if_pos hD]; subst hD; exact s69
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 7128026379165298058221635513581070417540465966819
              · rw [if_pos h14]
                by_cases hD : r = 2923003623110949563443404491180726717984219856897
                · rw [if_pos hD]; subst hD; exact s70
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 7128026379165298058221635513581070417540465966819
                · rw [if_pos hD]; subst hD; exact s71
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 135432501204140663106211074758040337933268853369561
            · rw [if_pos h12]
              by_cases h14 : r < 45144167068046887702070358252680112644422951123187
              · rw [if_pos h14]
                by_cases hD : r = 21384079137495894174664906540743211252621397900457
                · rw [if_pos hD]; subst hD; exact s72
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 45144167068046887702070358252680112644422951123187
                · rw [if_pos hD]; subst hD; exact s73
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 406297503612421989318633224274121013799806560108683
              · rw [if_pos h14]
                by_cases hD : r = 135432501204140663106211074758040337933268853369561
                · rw [if_pos hD]; subst hD; exact s74
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 406297503612421989318633224274121013799806560108683
                · rw [if_pos hD]; subst hD; exact s75
                · rw [if_neg hD]; rfl
    · rw [if_neg h4]
      by_cases h6 : r < 2884542466590247174462130615783426776092697536065147642147
      · rw [if_pos h6]
        by_cases h8 : r < 143391378542990032286724588877809058168124759723473411
        · rw [if_pos h8]
          by_cases h10 : r < 9284333862495757486190800718707061320238293795045041
          · rw [if_pos h10]
            by_cases h12 : r < 1218892510837265967955899672822363041399419680326049
            · rw [if_pos h12]
              by_cases hD : r = 1031592651388417498465644524300784591137588199449449
              · rw [if_pos hD]; subst hD; exact s76
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 3094777954165252495396933572902353773412764598348347
              · rw [if_pos h14]
                by_cases hD : r = 1218892510837265967955899672822363041399419680326049
                · rw [if_pos hD]; subst hD; exact s77
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 3094777954165252495396933572902353773412764598348347
                · rw [if_pos hD]; subst hD; exact s78
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 19600260376379932470847245961714907231614175789539531
            · rw [if_pos h12]
              by_cases hD : r = 9284333862495757486190800718707061320238293795045041
              · rw [if_pos hD]; subst hD; exact s79
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 58800781129139797412541737885144721694842527368618593
              · rw [if_pos h14]
                by_cases hD : r = 19600260376379932470847245961714907231614175789539531
                · rw [if_pos hD]; subst hD; exact s80
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 58800781129139797412541737885144721694842527368618593
                · rw [if_pos hD]; subst hD; exact s81
                · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 1290522406886910290580521299900281523513122837511260699
          · rw [if_pos h10]
            by_cases h12 : r < 176402343387419392237625213655434165084527582105855779
            · rw [if_pos h12]
              by_cases hD : r = 143391378542990032286724588877809058168124759723473411
              · rw [if_pos hD]; subst hD; exact s82
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 430174135628970096860173766633427174504374279170420233
              · rw [if_pos h14]
                by_cases hD : r = 176402343387419392237625213655434165084527582105855779
                · rw [if_pos hD]; subst hD; exact s83
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 430174135628970096860173766633427174504374279170420233
                · rw [if_pos hD]; subst hD; exact s84
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 8173308576950431840343301566035116315583111304237984427
            · rw [if_pos h12]
              by_cases h14 : r < 2724436192316810613447767188678372105194370434745994809
              · rw [if_pos h14]
                by_cases hD : r = 1290522406886910290580521299900281523513122837511260699
                · rw [if_pos hD]; subst hD; exact s85
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 2724436192316810613447767188678372105194370434745994809
                · rw [if_pos hD]; subst hD; exact s86
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 24519925730851295521029904698105348946749333912713953281
              · rw [if_pos h14]
                by_cases hD : r = 8173308576950431840343301566035116315583111304237984427
                · rw [if_pos hD]; subst hD; exact s87
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 24519925730851295521029904698105348946749333912713953281
                · rw [if_pos hD]; subst hD; exact s88
                · rw [if_neg hD]; rfl
      · rw [if_neg h6]
        by_cases h8 : r < 400951402856044357250236155593896321876884957513055522258433
        · rw [if_pos h8]
          by_cases h10 : r < 54806306865214696314780481699885108745761253185237805200793
          · rw [if_pos h10]
            by_cases h12 : r < 8653627399770741523386391847350280328278092608195442926441
            · rw [if_pos h12]
              by_cases hD : r = 2884542466590247174462130615783426776092697536065147642147
              · rw [if_pos hD]; subst hD; exact s89
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 25960882199312224570159175542050840984834277824586328779323
              · rw [if_pos h14]
                by_cases hD : r = 8653627399770741523386391847350280328278092608195442926441
                · rw [if_pos hD]; subst hD; exact s90
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 25960882199312224570159175542050840984834277824586328779323
                · rw [if_pos hD]; subst hD; exact s91
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 77882646597936673710477526626152522954502833473758986337969
            · rw [if_pos h12]
              by_cases hD : r = 54806306865214696314780481699885108745761253185237805200793
              · rw [if_pos hD]; subst hD; exact s92
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 164418920595644088944341445099655326237283759555713415602379
              · rw [if_pos h14]
                by_cases hD : r = 77882646597936673710477526626152522954502833473758986337969
                · rw [if_pos hD]; subst hD; exact s93
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 164418920595644088944341445099655326237283759555713415602379
                · rw [if_pos hD]; subst hD; exact s94
                · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 7618076654264842787754486956284030115660814192748054922910227
          · rw [if_pos h10]
            by_cases h12 : r < 1202854208568133071750708466781688965630654872539166566775299
            · rw [if_pos h12]
              by_cases hD : r = 400951402856044357250236155593896321876884957513055522258433
              · rw [if_pos hD]; subst hD; exact s95
              · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 3608562625704399215252125400345066896891964617617499700325897
              · rw [if_pos h14]
                by_cases hD : r = 1202854208568133071750708466781688965630654872539166566775299
                · rw [if_pos hD]; subst hD; exact s96
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 3608562625704399215252125400345066896891964617617499700325897
                · rw [if_pos hD]; subst hD; exact s97
                · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 68562689888383585089790382606556271040947327734732494306192043
            · rw [if_pos h12]
              by_cases h14 : r < 22854229962794528363263460868852090346982442578244164768730681
              · rw [if_pos h14]
                by_cases hD : r = 7618076654264842787754486956284030115660814192748054922910227
                · rw [if_pos hD]; subst hD; exact s98
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 22854229962794528363263460868852090346982442578244164768730681
                · rw [if_pos hD]; subst hD; exact s99
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 205688069665150755269371147819668813122841983204197482918576129
              · rw [if_pos h14]
                by_cases hD : r = 68562689888383585089790382606556271040947327734732494306192043
                · rw [if_pos hD]; subst hD; exact s100
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 205688069665150755269371147819668813122841983204197482918576129
                · rw [if_pos hD]; subst hD; exact s101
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

private theorem quietBlock (pos : Fin primes.length → Fin 207) :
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

theorem obstruction (primes_prime : ∀ p ∈ primes, Nat.Prime p) (d : Fin 207 → ℕ) (hprod : (∏ i, d i) = total)
    (xs : ∀ q ∈ ({3,5,11,13,19} : Finset ℕ), ∃ x : Fin 207 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i+1) + 1 = (d i : ZMod q) * x i)) : False := by
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes primes_prime d (hprod.trans (by decide +kernel))
  obtain ⟨t, ht, hquiet⟩ := quietBlock pos
  let s : Fin 207 := ⟨17*t, by omega⟩
  let idx (j : ℕ) : Fin 207 := ⟨(17*t+j)%207, Nat.mod_lt _ (by decide)⟩
  have quiet (j : ℕ) (hj : j < 17) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 17*t+j := by
        change ((17*t+j)%207) = _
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
      change (17*t+(i+1))%207 = ((17*t+i)%207+1)%207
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
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k 207, d (idx j)
  have rzero : rem 0 = total := by
    change (∏ j ∈ Finset.Ico 0 207, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin 207, d (s+j) := by rfl
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  have trace (k : ℕ) (hk : k ≤ 207) : allowed (rem k) (X k) := by
    induction k with
    | zero => simpa [rzero,seed] using initial
    | succ k ih =>
      have hk' : k < 207 := by omega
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
  have last := trace 207 (by omega)
  have endx : X 207 = X 0 := by simp [X,idx]
  have endr : rem 207 = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact final_bad last

end Case207

namespace Case319

private abbrev primes : List ℕ := [3, 59, 683, 3033169, 121333341977, 169523514238420211, 25925516494438382632167017, 5461859373498087771053790065009]
private abbrev total : ℕ := 2^319+1

private def divisors : List ℕ := [1, 3, 59, 177, 683, 2049, 40297, 120891, 3033169, 9099507, 178956971, 536870913, 2071654427, 6214963281, 121333341977, 122227611193, 364000025931, 366682833579, 7158667176643, 21476001529929, 82870672570291, 248612017710873, 4889369681647169, 14668109044941507, 169523514238420211, 368024531551035113, 508570542715260633, 1104073594653105339, 10001887340066792449, 21713447361511071667, 30005662020200377347, 65140342084533215001, 115784560224841004113, 251360755049356982179, 347353680674523012339, 754082265148070946537, 6831289053265619242667, 14830284547912061948561, 20493867159796857728001, 44490853643736185845683, 514193468159034792978659, 1542580404477104378935977, 25925516494438382632167017, 30337414621383052785740881, 77776549483315147896501051, 91012243864149158357222643, 351194138752620763604424097, 1053582416257862290813272291, 1529605473171864575297854003, 4588816419515593725893562009, 17707127765701415337770072611, 20568854526233068173491497147, 20720454186404625052661021723, 53121383297104246013310217833, 61706563578699204520474491441, 62161362559213875157983065169, 1044720538176383504928434284049, 1213562417047751022235998331673, 3134161614529150514785302852147, 3640687251143253066707994995019, 5461859373498087771053790065009, 14048527641417185562494692551401, 16385578120494263313161370195027, 42145582924251556687484077654203, 78636472939919174610027398786873, 235909418819757523830082196360619, 322249703036387178492173613835531, 828863130843613948187186860532659, 966749109109161535476520841506593, 2486589392530841844561560581597977, 3730449952099193947629738614401147, 4639551903455231301991616528425507, 11191349856297581842889215843203441, 13918655710365693905974849585276521, 53708711017964796258648713371434259, 62388811914479829158721030909868843, 161126133053894388775946140114302777, 187166435743439487476163092729606529, 220096547173852442910154578249667673, 660289641521557328730463734749003019, 3145629558750046498463498074240972609, 3168813950059922979260274088914621281, 3680939902954309920364540823682261737, 9436888676250139495390494222722917827, 9506441850179768937780822266743863843, 11042819708862929761093622471046785211, 16566742534053821386439453357693283521, 42611558537589723315406464111440419769, 49700227602161464159318360073079850563, 127834675612769169946219392334321259307, 185592143966252743409346386380217383931, 556776431898758230228039159140652151793, 977437809509175461799927748103903727739, 2148464988626281758450569184706584291947, 2514081953717793675608981382574984766371, 2932313428527526385399783244311711183217, 6445394965878845275351707554119752875841, 7542245861153381026826944147724954299113, 11315085150758760006938146643304512644843, 33945255452276280020814439929913537934529, 126759434328950623748583581897688473224873, 380278302986851871245750745693065419674619, 662705651194926454280831191619702058582793, 667590023894766840409350651954966246045737, 1988116953584779362842493574859106175748379, 2002770071684300521228051955864898738137211, 4394984664583323193169501670397733580380587, 9541226063084319787698029990347416647467921, 13184953993749969579508505011193200741141761, 28623678189252959363094089971042249942403763, 39099633420500660802569040305562421456384787, 117298900261501982407707120916687264369154361, 259304095210416068397000598553466281242454633, 452627959766134768273807703876256506012047619, 562932337721974867474183769430497582200607339, 777912285631248205191001795660398843727363899, 1357883879298404304821423111628769518036142857, 1688797013165924602422551308291492746601822017, 3001774525910409740934769640881652035399940921, 6516657401086590414997754483407285570220590043, 9005323577731229222804308922644956106199822763, 19549972203259771244993263450221856710661770129, 26705049626201951328154654528699133854710809521, 80115148878605853984463963586097401564132428563, 177104697028714174715151408812017470088596514339, 384482786664108834484867514521029848643014812537, 531314091086142524145454226436052410265789543017, 925913595271451975511207869309778441275149496899, 1153448359992326503454602543563089545929044437611, 2010098237329263878404534464653940073329511661017, 2777740785814355926533623607929335323825448490697, 6030294711987791635213603393961820219988534983051, 13330731240089533826502744212098623166269404690203, 39992193720268601479508232636295869498808214070609, 54628902121015666555161264289276928035233820317041, 118595796002426568825867533414582464326441188000003, 163886706363046999665483792867830784105701460951123, 355787388007279706477602600243747392979323564000009, 632398985570401699274154974738578675390927106382017, 786513143165282495763661908513818766809894876721977, 1372897096095887228950297039358641070084056464474611, 1897196956711205097822464924215736026172781319146051, 2359539429495847487290985725541456300429684630165931, 4118691288287661686850891118075923210252169393423833, 9104889436981151603501374296863359622562003403408649, 27314668310943454810504122890590078867686010210225947, 37311540148653700257175143509576141848064699276539003, 81000928669657346508067525322159823134959331404002049, 111934620445961100771525430528728425544194097829617009, 243002786008972039524202575966479469404877994212006147, 533258177291558993207950776701040946114054380283000499, 537188476781887944606581083514938217731158200801110291, 1599774531874676979623852330103122838342163140849001497, 1611565430345663833819743250544814653193474602403330873, 2808452413855914717109354861746471364944103924359642931, 8425357241567744151328064585239414094832311773078928793, 31462232460201980599269095825361415820729208436697029441, 94386697380605941797807287476084247462187625310091088323, 141601525277927565274594916222629265785978187378975608153, 165698692417498968309451936843041810531702131537218932929, 364215335090134792361030380486810966195899141733289340817, 424804575833782695823784748667887797357934562136926824459, 497096077252496904928355810529125431595106394611656798787, 1092646005270404377083091141460432898587697425199868022451, 1918172998663589751785689370572839942256822980337636121873, 5754518995990769255357068111718519826770468941012908365619, 8354489991397726351201100057135126681372713055359560881027, 21488704770317952749300792448721847005558049362264071108203, 25063469974193179053603300171405380044118139166078682643081, 64466114310953858247902377346165541016674148086792213324609, 96713841764824527082548327780055788531823101979840340368499, 112344190896224652690033613803296870565339725859045868029323, 113172206921151795355355672863797556593152555839920531190507, 290141525294473581247644983340167365595469305939521021105497, 337032572688673958070100841409890611696019177577137604087969, 339516620763455386066067018591392669779457667519761593571521, 1617462172357260699869566849415519665483820210588608340551331, 4852386517071782099608700548246558996451460631765825021653993, 5706116664124647097870351339023291523377563016810580081741441, 6628307262877254508711983214394515363355043825683706213730057, 17118349992373941293611054017069874570132689050431740245224323, 19884921788631763526135949643183546090065131477051118641190171, 76731082382121437787292958227651762596127032761728327864027609, 95430268169078381292304444115515660263545392424727892092528529, 230193247146364313361878874682955287788381098285184983592082827, 286290804507235143876913332346546980790636177274183676277585587, 429501356825726275236377787444076187474789672634100066405826857, 1104726663720009058010914158150799931525449203832019496596559073, 1288504070477178825709133362332228562424369017902300199217480571, 3314179991160027174032742474452399794576347611496058489789677219, 4527133860545164829450284535431453993171494932941971343977628931, 13581401581635494488350853606294361979514484798825914031932886793, 25340580052717850238946289459200495061012590685411903917943784563, 65178873159480534422643935330897195960001503026089150299196985307, 76021740158153550716838868377601485183037772056235711753831353689, 195536619478441603267931805992691587880004509078267450897590955921, 293349426711971045986446028824304036045281346409090345355179743331, 340758917156510833575176566346132165595800930944156296484633614587, 880048280135913137959338086472912108135844039227271036065539229993, 1022276751469532500725529699038396496787402792832468889453900843761, 17180986291011595247297414880185941771698517100715832763969498338481, 17307616176006291713200315700633938126671599438136330375955604856529, 20104776112234139180935417414421797770152254925705221492593383260633, 51542958873034785741892244640557825315095551302147498291908495015443, 51922848528018875139600947101901814380014798314408991127866814569587, 60314328336702417542806252243265393310456764777115664477780149781899, 232738340417896899331845594814408269101932035834858750499004758762921, 698215021253690697995536784443224807305796107504576251497014276288763, 1013678191169684119590547477930970564530212508942234133074200401970379, 3041034573509052358771642433792911693590637526826702399222601205911137, 11734613636760919553904134363166998230070087179788913777791167365182523, 13731562084655917060578890094050087877013990114256666279441280767012339, 35203840910282758661712403089500994690210261539366741333373502095547569, 41194686253967751181736670282150263631041970342769998838323842301037017, 692342204568894253680343927426852895574135143607545912889678874545768857, 2077026613706682761041031782280558686722405430822637738669036623637306571, 24004788186634773037499028880080912320605586775302395090676511101691580283, 52112835007321349344649852594718712817721019415861141748856599305832076289, 72014364559904319112497086640242736961816760325907185272029533305074740849, 156338505021964048033949557784156138453163058247583425246569797917496228867, 1416282503011451609212442703924773826915729619742841310349914154999803236697, 3074657265431959611334341303088404056245540145535807363182539359044092501051, 4248847509034354827637328111774321480747188859228523931049742464999409710091, 9223971796295878834003023909265212168736620436607422089547618077132277503153, 16395270331471549984611836725095263114973615767531535846932057082455349333289, 35593066310000481602395849322192880854503456261033159814469057325883308105387, 49185810994414649953835510175285789344920847302594607540796171247366047999867, 106779198930001444807187547966578642563510368783099479443407171977649924316161, 967320949556821449092098366780620523783443330284360614968991367864865610664051, 2099990912290028414541355110009379970415703919400956429053674382227115178217833, 2901962848670464347276295100341861571350329990853081844906974103594596831992153, 6299972736870085243624065330028139911247111758202869287161023146681345534653499, 72810579379266807899377891929166140742578927033657190414792182501806748875406827, 218431738137800423698133675787498422227736781100971571244376547505420246626220481, 4295824183376741666063295623820802303812156694985774234472738767606598183649002793, 12887472550130224998189886871462406911436470084957322703418216302819794550947008379, 49729625716039229795275100187620474127181407163987861053303060648734009481902862841, 149188877148117689385825300562861422381544221491963583159909181946202028445708588523, 2912581174134406617758648715912256658026190323944514161124219045782781533658789439491, 2934047917246314557921230911069607973503703022675283802144880578275306559432268907619, 8737743522403219853275946147736769974078570971833542483372657137348344600976368318473, 8802143751738943673763692733208823920511109068025851406434641734825919678296806722857, 171842289273929990447760274238823142823545229112726335506328923701184110485868576929969, 515526867821789971343280822716469428470635687338179006518986771103552331457605730789907, 1989292941933799719929157072968071297431887991254103172047841608269639787488953187172353, 5967878825801399159787471218904213892295663973762309516143524824808919362466859561517059, 117368283574094183475820267305116206548481391483992087150822654887908747461848238043168827, 352104850722282550427460801915348619645444174451976261452467964663726242385544714129506481, 8834350927368083986380382766994863615168641678688458073582986358877913681666296705391476979, 26503052782104251959141148300984590845505925036065374220748959076633741044998890116174430937, 521226704714716955196442583252696953294949859042619026341396195173796907218311505618097141761, 1563680114144150865589327749758090859884849577127857079024188585521390721654934516854291425283, 6033861683392401362697801429857491849160182266544216864257179683113615044578080649782378776657, 18101585050177204088093404289572475547480546799632650592771539049340845133734241949347136329971, 355997839320151680399170284361592019100450753726108794991173601303703287630106758337160347822763, 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468289]

set_option maxRecDepth 100000 in
private def t0 : Tree :=
  (.node 22259 (.node 11981 (.node 6719 (.node 4091 (.node 2999 (.node 2681 (.leaf [2339,2369,2429,2450,2471,2474,2504,2534,2546,2630,2639,2669]) (.leaf [2681,2699,2774,2795,2801,2804,2825,2909,2915,2930,2990,2996])) (.node 3485 (.leaf [2999,3020,3035,3089,3119,3125,3134,3320,3359,3431,3455,3464]) (.leaf [3485,3560,3575,3776,3824,3950,3956,3959,3989,4025,4034,4079]))) (.node 4991 (.node 4550 (.leaf [4091,4100,4115,4121,4124,4145,4226,4256,4280,4289,4475,4484]) (.leaf [4550,4589,4619,4670,4676,4745,4751,4760,4835,4859,4910,4946])) (.node 5609 (.leaf [4991,5006,5090,5114,5171,5189,5210,5279,5480,5504,5561,5600]) (.node 6095 (.leaf [5609,5645,5660,5681,5741,5765,5846,5891,5900,5909,5936,5969]) (.leaf [6095,6104,6179,6206,6245,6269,6290,6389,6404,6434,6629,6665]))))) (.node 8309 (.node 7379 (.node 6989 (.leaf [6719,6734,6749,6755,6761,6764,6800,6821,6884,6920,6926,6929]) (.leaf [6989,7004,7049,7085,7094,7121,7136,7151,7166,7289,7319,7370])) (.node 7919 (.leaf [7379,7424,7619,7649,7694,7709,7715,7754,7784,7814,7895,7910]) (.leaf [7919,7964,7970,7976,7991,8195,8225,8231,8234,8240,8246,8249]))) (.node 9521 (.node 8840 (.leaf [8309,8324,8366,8384,8396,8411,8414,8471,8576,8579,8789,8801]) (.leaf [8840,8861,8909,8945,9041,9074,9179,9194,9296,9440,9461,9509])) (.node 10541 (.leaf [9521,9779,9806,9881,10004,10019,10124,10166,10175,10280,10340,10391]) (.node 11216 (.leaf [10541,10544,10550,10559,10916,10940,10985,11024,11174,11180,11195,11210]) (.leaf [11216,11219,11261,11276,11279,11384,11435,11501,11510,11579,11666,11681])))))) (.node 15950 (.node 13859 (.node 12779 (.node 12404 (.leaf [11981,11996,12029,12035,12065,12104,12200,12206,12209,12236,12341,12374]) (.leaf [12404,12485,12506,12515,12524,12539,12569,12581,12665,12689,12704,12761])) (.node 13484 (.leaf [12779,12869,13100,13145,13175,13181,13184,13190,13196,13199,13259,13310]) (.leaf [13484,13499,13520,13529,13625,13634,13685,13691,13694,13745,13769,13826]))) (.node 14726 (.node 14351 (.leaf [13859,14045,14081,14144,14150,14165,14174,14180,14219,14294,14306,14345]) (.leaf [14351,14381,14399,14486,14519,14549,14570,14591,14639,14654,14669,14681])) (.node 15005 (.leaf [14726,14729,14789,14801,14804,14819,14840,14849,14879,14951,14981,14990]) (.node 15539 (.leaf [15005,15014,15215,15245,15290,15314,15329,15404,15419,15464,15509,15530]) (.leaf [15539,15560,15584,15644,15665,15674,15695,15734,15806,15839,15869,15914]))))) (.node 17714 (.node 16880 (.node 16466 (.leaf [15950,15995,16001,16004,16244,16289,16319,16331,16334,16364,16385,16406]) (.leaf [16466,16469,16475,16496,16499,16529,16610,16655,16814,16820,16829,16865])) (.node 17384 (.leaf [16880,16889,16904,16925,16949,16994,17030,17090,17159,17345,17354,17381]) (.leaf [17384,17399,17441,17450,17486,17489,17549,17606,17639,17645,17654,17681]))) (.node 18641 (.node 18014 (.leaf [17714,17759,17765,17774,17786,17804,17819,17849,17891,17936,17969,17975]) (.leaf [18014,18026,18134,18146,18341,18470,18479,18524,18539,18581,18626,18629])) (.node 19169 (.leaf [18641,18644,18701,18740,18764,18770,18866,18944,18974,19049,19070,19121]) (.node 21899 (.leaf [19169,19199,19250,19295,19304,21671,21734,21740,21770,21776,21800,21821]) (.leaf [21899,21935,21941,21944,21974,21995,22064,22106,22109,22160,22211,22220]))))))) (.node 30749 (.node 26714 (.node 24200 (.node 23141 (.node 22745 (.leaf [22259,22265,22271,22331,22394,22400,22436,22439,22625,22655,22664,22736]) (.leaf [22745,22790,22829,22865,22910,22931,22934,22994,23054,23090,23096,23126])) (.node 23591 (.leaf [23141,23201,23210,23225,23240,23300,23324,23420,23426,23429,23489,23579]) (.leaf [23591,23594,23819,23891,23894,23921,23945,23975,24059,24080,24155,24194]))) (.node 25469 (.node 24785 (.leaf [24200,24215,24245,24284,24365,24380,24410,24419,24485,24494,24581,24584]) (.leaf [24785,24869,24890,24914,24935,24974,25046,25115,25304,25379,25400,25409])) (.node 26114 (.leaf [25469,25520,25565,25601,25724,25739,25925,25964,26030,26054,26066,26069]) (.node 26294 (.leaf [26114,26126,26129,26165,26189,26204,26210,26225,26234,26255,26276,26291]) (.leaf [26294,26309,26396,26504,26540,26564,26615,26624,26660,26669,26699,26711]))))) (.node 28535 (.node 27755 (.node 27224 (.leaf [26714,26720,26726,26729,26924,26939,27050,27056,27194,27209,27215,27221]) (.leaf [27224,27344,27389,27440,27524,27545,27551,27614,27629,27665,27704,27710])) (.node 28214 (.leaf [27755,27761,27770,27845,27860,27884,28079,28109,28124,28175,28184,28190]) (.leaf [28214,28271,28289,28310,28316,28346,28349,28370,28376,28505,28511,28514]))) (.node 29414 (.node 29144 (.leaf [28535,28541,28544,28565,28580,28604,28775,28781,28829,29069,29090,29114]) (.leaf [29144,29180,29195,29201,29204,29255,29264,29279,29315,29321,29339,29411])) (.node 29699 (.leaf [29414,29525,29531,29534,29564,29600,29609,29639,29645,29660,29690,29696]) (.node 30335 (.leaf [29699,29720,29765,29849,29864,29894,29924,29996,30029,30236,30254,30314]) (.leaf [30335,30350,30359,30380,30419,30515,30524,30554,30665,30689,30719,30725])))))) (.node 35036 (.node 32669 (.node 31835 (.node 31349 (.leaf [30749,30794,30809,30845,30884,30911,30914,31010,31019,31244,31280,31340]) (.leaf [31349,31376,31385,31409,31424,31475,31505,31511,31631,31646,31709,31805])) (.node 32396 (.leaf [31835,31844,31940,31970,32009,32039,32084,32159,32165,32174,32360,32369]) (.leaf [32396,32435,32459,32495,32504,32531,32534,32570,32579,32639,32654,32660]))) (.node 33629 (.node 33149 (.leaf [32669,32774,32804,32816,32825,32894,32945,32966,32999,33029,33074,33119]) (.leaf [33149,33155,33164,33350,33359,33386,33389,33434,33446,33479,33491,33494])) (.node 34100 (.leaf [33629,33656,33659,33716,33779,33866,33899,33944,33974,33980,33989,34061]) (.node 34646 (.leaf [34100,34139,34145,34151,34196,34250,34310,34319,34520,34541,34550,34625]) (.leaf [34646,34649,34670,34679,34799,34814,34841,34844,34910,34955,34979,35030]))))) (.node 37739 (.node 36341 (.node 35699 (.leaf [35036,35120,35270,35285,35309,35504,35516,35609,35630,35639,35669,35675]) (.leaf [35699,35774,35786,35945,35999,36026,36089,36110,36125,36185,36290,36299])) (.node 37055 (.leaf [36341,36374,36410,36419,36464,36755,36794,36815,36890,36950,36959,37019]) (.leaf [37055,37079,37109,37115,37124,37280,37289,37451,37454,37655,37691,37694]))) (.node 38969 (.node 38339 (.leaf [37739,37745,37754,37784,37805,37820,38009,38144,38156,38180,38264,38300]) (.leaf [38339,38414,38480,38504,38516,38540,38564,38609,38834,38885,38936,38939])) (.node 39485 (.leaf [38969,39071,39080,39089,39095,39101,39224,39269,39425,39431,39455,39464]) (.node 40280 (.leaf [39485,39494,39566,39569,39596,39839,39905,39920,39986,40085,40250,40256]) (.leaf [40280,40379,40481,40484]))))))))

set_option maxRecDepth 100000 in
private def t1 : Tree :=
  (.node 23009 (.node 12419 (.node 6884 (.node 4289 (.node 3329 (.node 2549 (.leaf [2329,2330,2339,2366,2383,2414,2429,2471,2474,2500,2504,2534]) (.node 2879 (.leaf [2549,2579,2639,2710,2711,2714,2771,2774,2786,2801,2804,2825]) (.leaf [2879,2924,2999,3029,3041,3044,3074,3080,3110,3125,3130,3134]))) (.node 3746 (.leaf [3329,3359,3370,3374,3434,3449,3484,3530,3538,3569,3575,3629]) (.node 4085 (.leaf [3746,3845,3869,3935,3944,3959,3979,3989,4010,4019,4033,4064]) (.leaf [4085,4094,4100,4106,4115,4124,4145,4151,4154,4274,4280,4288])))) (.node 5803 (.node 4934 (.leaf [4289,4474,4519,4529,4571,4679,4769,4784,4844,4850,4901,4925]) (.node 5480 (.leaf [4934,4949,4970,5024,5060,5066,5144,5165,5210,5276,5279,5474]) (.leaf [5480,5504,5609,5675,5684,5726,5729,5741,5744,5756,5765,5774]))) (.node 6179 (.leaf [5803,5839,5846,5924,5999,6013,6014,6050,6059,6094,6104,6134]) (.node 6434 (.leaf [6179,6209,6224,6239,6254,6260,6289,6329,6344,6410,6419,6424]) (.leaf [6434,6650,6671,6674,6725,6764,6800,6815,6824,6830,6869,6875]))))) (.node 9551 (.node 7919 (.node 7166 (.leaf [6884,6914,6920,6950,6989,7003,7004,7070,7094,7124,7139,7160]) (.node 7694 (.leaf [7166,7190,7258,7259,7280,7304,7319,7325,7370,7379,7409,7424]) (.leaf [7694,7700,7739,7745,7784,7805,7865,7871,7886,7889,7904,7910]))) (.node 8279 (.leaf [7919,7976,7994,8069,8083,8129,8180,8186,8189,8201,8246,8249]) (.node 8474 (.leaf [8279,8294,8309,8360,8369,8381,8399,8413,8414,8443,8444,8465]) (.leaf [8474,8485,8549,8576,8579,8786,8981,9026,9131,9235,9449,9500])))) (.node 11180 (.node 10205 (.leaf [9551,9554,9809,9971,10031,10040,10046,10054,10138,10169,10184,10199]) (.node 10559 (.leaf [10205,10214,10274,10289,10379,10394,10414,10415,10466,10505,10541,10544]) (.leaf [10559,10585,10679,10691,10709,10724,10949,10961,11114,11119,11165,11174]))) (.node 11579 (.leaf [11180,11219,11255,11270,11285,11330,11459,11489,11495,11534,11540,11549]) (.node 12044 (.leaf [11579,11585,11645,11669,11684,11704,11714,11999,12014,12020,12026,12035]) (.leaf [12044,12065,12073,12074,12116,12119,12164,12185,12194,12266,12281,12359])))))) (.node 16664 (.node 14429 (.node 13310 (.node 12665 (.leaf [12419,12434,12449,12479,12515,12524,12529,12559,12569,12581,12599,12656]) (.node 13070 (.leaf [12665,12704,12734,12755,12770,12815,12824,12839,12845,12854,12869,13064]) (.leaf [13070,13094,13105,13106,13109,13139,13145,13169,13184,13199,13220,13229]))) (.node 13555 (.leaf [13310,13319,13340,13360,13364,13409,13415,13421,13475,13496,13505,13514]) (.node 14090 (.leaf [13555,13559,13580,13586,13739,13751,13760,13811,13849,13858,13859,14075]) (.leaf [14090,14099,14141,14156,14165,14188,14189,14306,14324,14381,14383,14420])))) (.node 15626 (.node 14849 (.leaf [14429,14471,14489,14519,14549,14594,14630,14675,14720,14759,14804,14819]) (.node 15314 (.leaf [14849,14909,14915,14920,14945,14969,14990,14999,15005,15014,15209,15290]) (.leaf [15314,15326,15341,15344,15374,15389,15395,15410,15455,15479,15506,15575]))) (.node 15884 (.leaf [15626,15659,15674,15695,15734,15746,15770,15779,15785,15791,15809,15839]) (.node 16319 (.leaf [15884,15911,15914,15959,15974,15986,16189,16199,16205,16226,16243,16289]) (.leaf [16319,16334,16379,16408,16445,16460,16475,16499,16541,16559,16564,16655]))))) (.node 18860 (.node 17711 (.node 16976 (.leaf [16664,16694,16724,16784,16799,16829,16880,16886,16894,16904,16949,16970]) (.node 17354 (.leaf [16976,16994,17015,17024,17045,17054,17099,17105,17111,17135,17159,17350]) (.leaf [17354,17381,17384,17444,17474,17480,17486,17489,17519,17563,17600,17644]))) (.node 18044 (.leaf [17711,17726,17765,17774,17801,17809,17810,17819,17939,17945,17975,18014]) (.node 18524 (.leaf [18044,18056,18095,18119,18125,18149,18344,18374,18434,18449,18455,18479]) (.leaf [18524,18590,18596,18611,18614,18629,18643,18644,18680,18755,18761,18799])))) (.node 21944 (.node 19094 (.leaf [18860,18875,18920,18941,18950,18974,19003,19031,19034,19039,19040,19046]) (.node 21665 (.leaf [19094,19124,19129,19136,19139,19160,19166,19168,19214,19244,19304,21644]) (.leaf [21665,21689,21746,21749,21755,21775,21779,21845,21851,21890,21929,21935]))) (.node 22334 (.leaf [21944,21964,21974,22061,22106,22109,22184,22220,22229,22256,22265,22331]) (.node 22754 (.leaf [22334,22349,22385,22391,22394,22409,22424,22625,22634,22678,22679,22724]) (.leaf [22754,22769,22795,22796,22820,22871,22880,22889,22901,22925,22955,22991]))))))) (.node 31841 (.node 27416 (.node 25130 (.node 24029 (.node 23249 (.leaf [23009,23069,23081,23089,23090,23099,23150,23159,23165,23219,23240,23246]) (.node 23549 (.leaf [23249,23264,23294,23324,23381,23384,23426,23429,23459,23474,23501,23504]) (.leaf [23549,23561,23584,23594,23779,23780,23876,23891,23920,23953,23990,23999]))) (.node 24389 (.leaf [24029,24056,24086,24089,24125,24209,24245,24281,24311,24314,24329,24365]) (.node 24815 (.leaf [24389,24404,24439,24446,24485,24491,24494,24530,24539,24584,24776,24800]) (.leaf [24815,24820,24860,24940,24941,24959,25025,25034,25055,25078,25108,25124])))) (.node 26234 (.node 25484 (.leaf [25130,25229,25241,25274,25310,25355,25364,25385,25439,25451,25469,25483]) (.node 25979 (.leaf [25484,25514,25574,25634,25649,25706,25709,25715,25721,25739,25925,25961]) (.leaf [25979,26009,26021,26045,26090,26120,26134,26140,26174,26186,26210,26233]))) (.node 26501 (.leaf [26234,26285,26291,26294,26354,26360,26375,26399,26426,26444,26450,26471]) (.node 26960 (.leaf [26501,26519,26531,26546,26549,26564,26624,26684,26714,26728,26729,26954]) (.leaf [26960,26966,27026,27050,27056,27059,27080,27131,27209,27253,27365,27379]))))) (.node 29699 (.node 28520 (.node 27794 (.leaf [27416,27434,27440,27539,27599,27619,27674,27686,27716,27739,27749,27779]) (.node 28288 (.leaf [27794,27881,27884,28070,28075,28094,28106,28109,28115,28160,28214,28244]) (.leaf [28288,28325,28331,28346,28355,28364,28379,28400,28409,28424,28439,28450]))) (.node 28784 (.leaf [28520,28529,28544,28564,28571,28595,28609,28700,28730,28739,28766,28769]) (.node 29276 (.leaf [28784,28820,28835,28841,28865,28874,29066,29111,29156,29165,29174,29264]) (.leaf [29276,29354,29366,29368,29399,29429,29486,29585,29609,29639,29675,29684])))) (.node 30710 (.node 30220 (.leaf [29699,29840,29846,29864,29906,29939,29984,29996,29999,30011,30026,30029]) (.node 30479 (.leaf [30220,30236,30245,30335,30349,30350,30359,30380,30389,30410,30419,30434]) (.leaf [30479,30509,30569,30584,30590,30596,30599,30620,30644,30665,30688,30689]))) (.node 30905 (.leaf [30710,30755,30763,30791,30809,30821,30824,30839,30844,30854,30881,30884]) (.node 31421 (.leaf [30905,30914,30965,31010,31016,31019,31259,31295,31349,31400,31409,31415]) (.leaf [31421,31466,31469,31511,31571,31574,31700,31708,31739,31775,31805,31820])))))) (.node 35951 (.node 33731 (.node 32825 (.node 32080 (.leaf [31841,31874,31904,31910,31915,31919,31964,31976,32009,32045,32069,32074]) (.node 32503 (.leaf [32080,32114,32120,32126,32129,32150,32174,32360,32369,32399,32410,32494]) (.leaf [32503,32504,32534,32564,32575,32579,32660,32669,32699,32741,32780,32810]))) (.node 33104 (.leaf [32825,32833,32834,32870,32885,32906,32966,32990,33026,33059,33065,33071]) (.node 33560 (.leaf [33104,33116,33140,33146,33155,33380,33395,33400,33464,33485,33494,33554]) (.leaf [33560,33569,33599,33605,33614,33620,33635,33649,33658,33659,33704,33716])))) (.node 34934 (.node 34184 (.leaf [33731,33733,33824,33875,33899,33935,33941,33989,34064,34094,34130,34139]) (.node 34541 (.leaf [34184,34199,34211,34226,34265,34271,34274,34286,34310,34319,34514,34529]) (.leaf [34541,34544,34555,34589,34595,34604,34649,34679,34706,34781,34805,34814]))) (.node 35261 (.leaf [34934,34946,34975,34978,34979,35000,35006,35009,35144,35174,35204,35209]) (.node 35665 (.leaf [35261,35264,35285,35294,35309,35504,35534,35546,35549,35594,35624,35639]) (.leaf [35665,35699,35704,35711,35714,35765,35780,35789,35801,35804,35869,35875]))))) (.node 38309 (.node 37019 (.node 36290 (.leaf [35951,35960,35989,35999,36020,36029,36080,36101,36125,36133,36164,36254]) (.node 36823 (.leaf [36290,36329,36341,36350,36359,36410,36434,36463,36464,36689,36770,36794]) (.leaf [36823,36824,36845,36854,36859,36869,36899,36926,36935,36950,36959,36989]))) (.node 37640 (.leaf [37019,37024,37034,37070,37079,37094,37121,37124,37190,37259,37289,37349]) (.node 37901 (.leaf [37640,37648,37670,37694,37730,37760,37781,37784,37811,37813,37849,37856]) (.leaf [37901,37931,37949,38000,38051,38144,38189,38225,38234,38261,38270,38279])))) (.node 39596 (.node 38825 (.leaf [38309,38339,38399,38411,38420,38474,38489,38540,38555,38594,38609,38804]) (.node 39170 (.leaf [38825,38834,38849,38879,38891,38929,39004,39014,39089,39095,39149,39164]) (.leaf [39170,39221,39224,39245,39254,39311,39341,39380,39395,39545,39584,39590]))) (.node 40166 (.leaf [39596,39815,39835,39839,39884,39896,39911,39974,39994,40025,40040,40114]) (.node 40730 (.leaf [40166,40205,40319,40364,40421,40444,40454,40496,40559,40580,40618,40654]) (.leaf [40730,40745,40751]))))))))

set_option maxRecDepth 100000 in
private def t2 : Tree :=
  (.node 22370 (.node 11420 (.node 6764 (.node 4226 (.node 3404 (.node 2699 (.leaf [2336,2339,2381,2444,2459,2500,2519,2531,2549,2620,2639,2666]) (.leaf [2699,2756,2759,2774,2804,2825,2930,2969,2999,3029,3065,3320])) (.node 3899 (.leaf [3404,3434,3485,3560,3575,3610,3620,3761,3763,3769,3785,3854]) (.leaf [3899,3905,3980,4085,4100,4105,4121,4124,4145,4151,4160,4175]))) (.node 5159 (.node 4670 (.leaf [4226,4235,4244,4274,4289,4505,4574,4601,4604,4610,4640,4646]) (.leaf [4670,4678,4679,4685,4690,4715,4730,4754,4775,5000,5053,5144])) (.node 5758 (.leaf [5159,5174,5254,5264,5276,5279,5599,5600,5635,5669,5704,5705]) (.node 6254 (.leaf [5758,5801,5831,5923,5939,5999,6035,6056,6146,6209,6239,6253]) (.leaf [6254,6299,6320,6329,6344,6401,6425,6629,6649,6710,6719,6755]))))) (.node 8579 (.node 7745 (.node 7136 (.leaf [6764,6869,6875,6905,6950,6959,6989,6995,7033,7034,7040,7064]) (.leaf [7136,7151,7166,7235,7243,7256,7289,7409,7619,7694,7709,7715])) (.node 8210 (.leaf [7745,7754,7784,7874,7894,7948,7969,8059,8084,8114,8135,8186]) (.leaf [8210,8216,8249,8270,8279,8291,8309,8369,8444,8471,8524,8549]))) (.node 9875 (.node 9209 (.leaf [8579,8771,8773,8801,8840,8861,8884,9035,9041,9101,9115,9140]) (.leaf [9209,9236,9239,9284,9290,9355,9365,9401,9425,9431,9755,9874])) (.node 10115 (.leaf [9875,9883,9899,9926,9956,9965,9974,10010,10039,10049,10055,10108]) (.node 10946 (.leaf [10115,10259,10286,10355,10415,10421,10445,10490,10550,10610,10616,10919]) (.leaf [10946,11023,11054,11173,11180,11203,11216,11270,11285,11354,11360,11381])))))) (.node 15506 (.node 13559 (.node 12509 (.node 11990 (.leaf [11420,11504,11525,11539,11570,11591,11606,11666,11711,11900,11909,11975]) (.leaf [11990,12086,12100,12140,12164,12260,12265,12326,12395,12419,12478,12479])) (.node 13064 (.leaf [12509,12523,12599,12605,12659,12695,12704,12764,12805,12824,12854,13060]) (.leaf [13064,13091,13109,13136,13181,13199,13325,13364,13394,13421,13475,13550]))) (.node 14345 (.node 13790 (.leaf [13559,13586,13600,13601,13640,13655,13660,13670,13715,13724,13754,13789]) (.leaf [13790,13856,14084,14159,14174,14189,14219,14249,14255,14305,14336,14338])) (.node 14900 (.leaf [14345,14381,14396,14576,14636,14639,14660,14675,14684,14711,14735,14879]) (.node 15245 (.leaf [14900,14905,14909,14924,14960,14969,14999,15013,15014,15200,15230,15236]) (.leaf [15245,15254,15281,15299,15304,15344,15379,15389,15404,15419,15454,15493]))))) (.node 17629 (.node 16499 (.node 15860 (.leaf [15506,15509,15539,15569,15581,15584,15674,15695,15725,15734,15769,15830]) (.leaf [15860,15884,15940,16196,16226,16241,16274,16280,16289,16316,16355,16451])) (.node 16819 (.leaf [16499,16549,16550,16631,16655,16663,16685,16721,16724,16760,16775,16790]) (.node 17354 (.leaf [16819,16820,16889,16925,16955,17024,17053,17054,17110,17120,17159,17353]) (.leaf [17354,17384,17420,17444,17459,17474,17480,17488,17489,17519,17549,17609])))) (.node 18881 (.node 18148 (.leaf [17629,17645,17714,17800,17816,17920,17921,17936,17975,18005,18044,18059]) (.leaf [18148,18149,18425,18434,18449,18479,18710,18764,18800,18836,18839,18866])) (.node 19244 (.leaf [18881,18929,19015,19031,19091,19115,19129,19139,19169,19190,19199,19214]) (.node 21935 (.leaf [19244,19250,19256,19259,19274,19289,21635,21680,21754,21809,21854,21884]) (.leaf [21935,21944,21974,22040,22084,22130,22154,22175,22220,22235,22274,22349]))))))) (.node 32129 (.node 27419 (.node 24971 (.node 23495 (.node 22925 (.leaf [22370,22391,22394,22409,22415,22424,22436,22634,22754,22813,22865,22889]) (.leaf [22925,22991,23080,23081,23129,23219,23284,23291,23294,23315,23366,23459])) (.node 24149 (.leaf [23495,23549,23570,23885,23909,23915,23924,23944,23960,23981,23984,23996]) (.leaf [24149,24245,24254,24296,24394,24475,24521,24865,24866,24881,24890,24910]))) (.node 25709 (.node 25364 (.leaf [24971,24980,25010,25019,25070,25075,25138,25145,25154,25180,25265,25319]) (.leaf [25364,25375,25409,25430,25450,25459,25466,25535,25555,25595,25694,25700])) (.node 26264 (.leaf [25709,25925,26038,26099,26120,26126,26201,26216,26218,26225,26234,26255]) (.node 26683 (.leaf [26264,26285,26300,26309,26374,26384,26399,26458,26495,26525,26548,26668]) (.leaf [26683,26921,26998,27029,27044,27059,27080,27086,27155,27170,27251,27341]))))) (.node 29755 (.node 28330 (.node 27776 (.leaf [27419,27446,27455,27575,27590,27605,27614,27689,27719,27740,27749,27770]) (.leaf [27776,27779,27794,27839,27859,27884,28079,28106,28145,28205,28235,28244])) (.node 28760 (.leaf [28330,28334,28379,28439,28520,28529,28535,28544,28594,28604,28664,28730]) (.node 29336 (.leaf [28760,28850,28874,29069,29099,29111,29195,29230,29231,29255,29279,29330]) (.leaf [29336,29360,29395,29398,29425,29426,29441,29495,29501,29660,29720,29741])))) (.node 30584 (.node 30014 (.leaf [29755,29756,29759,29810,29894,29915,29924,29936,29939,29981,29984,29999]) (.leaf [30014,30320,30334,30410,30419,30434,30479,30505,30509,30515,30524,30580])) (.node 31235 (.leaf [30584,30590,30596,30599,30641,30710,30746,30755,30829,30896,30980,31234]) (.node 31555 (.leaf [31235,31241,31301,31304,31319,31346,31349,31421,31454,31514,31535,31544]) (.leaf [31555,31649,31735,31739,31753,31774,31829,31904,31955,32029,32054,32069])))))) (.node 36329 (.node 34019 (.node 33145 (.node 32630 (.leaf [32129,32149,32366,32414,32459,32471,32504,32534,32540,32549,32579,32615]) (.leaf [32630,32720,32726,32744,32786,32819,32834,32885,32999,33020,33029,33040])) (.node 33566 (.leaf [33145,33149,33164,33350,33359,33385,33389,33395,33470,33478,33485,33494]) (.leaf [33566,33596,33656,33716,33725,33776,33815,33875,33926,33944,33980,34010]))) (.node 34970 (.node 34604 (.leaf [34019,34063,34145,34175,34184,34214,34274,34319,34514,34534,34535,34595]) (.leaf [34604,34610,34699,34706,34709,34745,34835,34865,34874,34934,34963,34964])) (.node 35594 (.leaf [34970,34979,35105,35128,35129,35174,35203,35309,35504,35534,35549,35584]) (.node 36080 (.leaf [35594,35639,35660,35690,35699,35765,35779,35800,35876,35906,36041,36071]) (.leaf [36080,36104,36125,36134,36155,36164,36170,36209,36250,36274,36275,36290]))))) (.node 38519 (.node 37079 (.node 36704 (.leaf [36329,36344,36350,36359,36371,36404,36433,36434,36448,36659,36665,36689]) (.leaf [36704,36770,36794,36869,36895,36899,36959,36980,36989,37001,37019,37034])) (.node 37640 (.leaf [37079,37094,37124,37151,37235,37250,37310,37340,37349,37409,37438,37451]) (.node 38210 (.leaf [37640,37649,37745,37859,37880,37930,38015,38023,38135,38141,38144,38173]) (.leaf [38210,38240,38246,38279,38336,38390,38405,38429,38444,38474,38489,38516])))) (.node 39335 (.node 38924 (.leaf [38519,38545,38549,38555,38564,38579,38593,38594,38600,38846,38849,38900]) (.leaf [38924,38939,38960,38999,39044,39050,39239,39244,39254,39269,39299,39326])) (.node 39794 (.leaf [39335,39371,39374,39455,39479,39485,39491,39506,39530,39554,39568,39574]) (.node 40250 (.leaf [39794,39869,39890,39899,39910,39950,40055,40064,40123,40139,40145,40189]) (.leaf [40250,40375,40378,40409,40451,40466,40481,40495,40499,40541,40661,40700]))))))))

set_option maxRecDepth 100000 in
private def t3 : Tree :=
  (.node 18851 (.node 10093 (.node 4609 (.leaf [2465,2699,3035,3134,3434,3464,3484,3655,3704,4010,4100,4511]) (.node 7220 (.leaf [4609,4649,5185,5770,5774,6269,6343,6395,6869,6929,7091,7160]) (.leaf [7220,7685,7709,7828,8201,8216,8396,8410,8900,9404,9478,9805]))) (.node 13184 (.leaf [10093,10301,10349,10370,10420,11549,11579,11609,12350,12539,12604,13085]) (.node 15884 (.leaf [13184,13199,13556,13691,13724,14306,14570,14875,14966,15010,15386,15419]) (.leaf [15884,16325,16640,16646,16693,16819,17486,17489,17765,18050,18479,18838])))) (.node 30883 (.node 25309 (.leaf [18851,18965,21761,21964,22105,22439,22640,23264,23335,24085,25079,25244]) (.node 28115 (.leaf [25309,25469,25520,25715,26066,26690,27214,27215,27440,27689,27718,27770]) (.leaf [28115,28325,28496,28544,29225,29321,29759,29795,30524,30581,30596,30851]))) (.node 37946 (.node 34871 (.leaf [30883,31280,31586,32000,32009,32555,32666,32885,33149,33349,34505,34595]) (.leaf [34871,35090,35309,35639,35795,35840,35876,36650,36959,37124,37235,37444])) (.node 39794 (.leaf [37946,38014,38924,38969,38999,39215,39239,39320,39374,39494,39554,39790]) (.leaf [39794,39836,40064,40139,40211,40334,40409,40499,40544,40580])))))

set_option maxRecDepth 100000 in
private def t4 : Tree :=
  (.node 17054 (.leaf [2504,3815,6386,6791,7319,7811,8444,11906,11990,13724,16850,16949]) (.node 37154 (.leaf [17054,18539,18929,23480,26921,29225,29564,29759,33881,34274,35666,35864]) (.leaf [37154,37244])))

set_option maxRecDepth 100000 in
private def t5 : Tree :=
  (.node 22394 (.node 11159 (.node 6629 (.node 4265 (.node 3134 (.node 2636 (.leaf [2369,2420,2429,2465,2474,2504,2534,2549,2570,2606,2615,2629]) (.leaf [2636,2639,2690,2713,2774,2795,2801,2804,2831,2968,3040,3119])) (.node 3659 (.leaf [3134,3319,3419,3431,3455,3461,3464,3491,3500,3506,3605,3614]) (.leaf [3659,3694,3700,3779,3794,3823,3944,4109,4121,4124,4154,4244]))) (.node 5279 (.node 4754 (.leaf [4265,4289,4496,4519,4580,4589,4610,4619,4649,4664,4670,4693]) (.leaf [4754,4760,4784,4844,4904,5105,5114,5135,5240,5246,5249,5264])) (.node 5969 (.leaf [5279,5504,5519,5579,5591,5600,5609,5684,5765,5794,5894,5966]) (.leaf [5969,5984,6010,6089,6164,6179,6260,6269,6295,6329,6389,6434])))) (.node 8384 (.node 7289 (.node 6955 (.leaf [6629,6641,6644,6719,6734,6755,6761,6784,6839,6905,6920,6926]) (.leaf [6955,6959,7004,7025,7049,7091,7093,7094,7226,7229,7250,7255])) (.node 7889 (.leaf [7289,7301,7319,7324,7391,7409,7424,7609,7619,7685,7706,7754]) (.leaf [7889,7910,7993,8083,8114,8135,8195,8219,8249,8269,8270,8275]))) (.node 9898 (.node 8906 (.leaf [8384,8405,8414,8434,8474,8489,8555,8579,8765,8770,8855,8900]) (.leaf [8906,9139,9148,9209,9259,9394,9395,9401,9515,9854,9889,9895])) (.node 10550 (.leaf [9898,9919,9935,9964,9995,10055,10109,10166,10361,10391,10394,10414]) (.leaf [10550,10694,10709,10720,10721,10724,10918,10919,11015,11045,11054,11080]))))) (.node 15404 (.node 13361 (.node 12005 (.node 11534 (.leaf [11159,11174,11210,11218,11219,11245,11248,11330,11375,11384,11404,11458]) (.leaf [11534,11540,11575,11579,11609,11654,11666,11705,11714,11950,11954,11999])) (.node 12674 (.leaf [12005,12104,12179,12200,12208,12371,12374,12485,12530,12565,12575,12644]) (.leaf [12674,12695,12734,12779,12800,12815,12824,12869,13169,13331,13334,13355]))) (.node 14390 (.node 14084 (.leaf [13361,13385,13505,13529,13555,13559,13679,13754,13759,13790,13811,14050]) (.leaf [14084,14096,14144,14186,14189,14216,14219,14254,14344,14345,14375,14383])) (.node 14945 (.leaf [14390,14515,14539,14675,14714,14729,14825,14834,14846,14849,14879,14909]) (.leaf [14945,14966,15011,15014,15208,15299,15314,15335,15341,15343,15371,15386])))) (.node 17519 (.node 16529 (.node 16001 (.leaf [15404,15500,15509,15539,15569,15584,15671,15830,15836,15971,15989,16000]) (.leaf [16001,16198,16211,16229,16244,16319,16324,16334,16363,16439,16451,16499])) (.node 16990 (.leaf [16529,16573,16604,16661,16790,16826,16829,16889,16949,16955,16964,16985]) (.leaf [16990,16994,17014,17024,17114,17126,17144,17159,17398,17459,17489,17510]))) (.node 18674 (.node 18149 (.leaf [17519,17525,17549,17651,17654,17728,17729,17774,17804,17846,17975,18140]) (.leaf [18149,18344,18359,18374,18379,18431,18469,18470,18506,18550,18644,18665])) (.node 19303 (.leaf [18674,18800,18839,18905,18935,18965,19048,19165,19214,19259,19294,19301]) (.node 21974 (.leaf [19303,19304,21644,21665,21674,21685,21850,21854,21920,21929,21934,21944]) (.leaf [21974,22010,22064,22094,22109,22151,22169,22180,22211,22303,22304,22348]))))))) (.node 31445 (.node 27044 (.node 25235 (.node 23489 (.node 22963 (.leaf [22394,22436,22438,22439,22669,22709,22754,22769,22795,22889,22933,22934]) (.leaf [22963,23089,23119,23164,23173,23219,23249,23338,23339,23369,23459,23474])) (.node 24253 (.leaf [23489,23591,23594,23779,23909,23953,24074,24080,24149,24154,24245,24251]) (.leaf [24253,24359,24374,24380,24410,24464,24911,24914,25070,25078,25105,25214]))) (.node 26099 (.node 25649 (.leaf [25235,25240,25349,25435,25469,25483,25550,25565,25574,25604,25646,25648]) (.leaf [25649,25724,25730,25739,25931,25978,26009,26021,26039,26060,26069,26095])) (.node 26390 (.leaf [26099,26120,26171,26186,26189,26204,26264,26294,26345,26354,26360,26375]) (.leaf [26390,26395,26399,26546,26594,26639,26669,26675,26720,26726,26729,27035])))) (.node 29525 (.node 28109 (.node 27716 (.leaf [27044,27050,27104,27130,27134,27215,27221,27386,27409,27463,27583,27625]) (.leaf [27716,27719,27739,27748,27749,27770,27839,27869,27875,27881,27884,28094])) (.node 28535 (.leaf [28109,28124,28169,28205,28211,28213,28334,28370,28379,28409,28430,28484]) (.leaf [28535,28570,28865,29069,29113,29171,29195,29204,29360,29366,29398,29504]))) (.node 30515 (.node 29984 (.leaf [29525,29530,29563,29564,29666,29669,29699,29735,29819,29885,29906,29924]) (.leaf [29984,30020,30029,30239,30245,30254,30269,30314,30350,30359,30419,30461])) (.node 30974 (.leaf [30515,30520,30524,30589,30595,30599,30659,30686,30689,30754,30845,30874]) (.leaf [30974,30989,31010,31016,31018,31249,31259,31304,31346,31349,31378,31379]))))) (.node 35795 (.node 33725 (.node 32639 (.node 32039 (.leaf [31445,31475,31588,31739,31750,31844,31864,31871,31904,31919,32006,32036]) (.leaf [32039,32051,32114,32144,32165,32173,32174,32369,32399,32495,32504,32624])) (.node 33164 (.leaf [32639,32660,32669,32698,32744,32774,32795,32825,32831,32990,32998,33155]) (.leaf [33164,33358,33380,33389,33449,33455,33479,33485,33560,33596,33659,33679]))) (.node 34709 (.node 34175 (.leaf [33725,33815,33895,33898,33929,33944,33980,33988,33989,34063,34144,34145]) (.leaf [34175,34214,34229,34289,34310,34319,34514,34549,34604,34634,34640,34649])) (.node 35174 (.leaf [34709,34784,34799,34805,34874,34934,34970,34979,34999,35005,35044,35165]) (.leaf [35174,35219,35261,35264,35300,35306,35504,35519,35600,35639,35660,35750])))) (.node 38305 (.node 36914 (.node 36464 (.leaf [35795,35930,35999,36154,36164,36254,36299,36319,36326,36395,36434,36449]) (.leaf [36464,36649,36659,36689,36701,36740,36785,36791,36794,36821,36845,36854])) (.node 37649 (.leaf [36914,36950,36956,37064,37115,37124,37154,37325,37349,37409,37445,37454]) (.leaf [37649,37694,37754,37769,37811,37826,37940,37946,38075,38143,38144,38299]))) (.node 39569 (.node 39074 (.leaf [38305,38350,38353,38440,38509,38519,38594,38609,38834,38894,38900,38936]) (.leaf [39074,39089,39101,39179,39224,39245,39268,39380,39419,39454,39464,39539])) (.node 39994 (.leaf [39569,39595,39784,39830,39839,39896,39914,39920,39949,39950,39956,39971]) (.node 40454 (.leaf [39994,40004,40049,40085,40145,40229,40250,40285,40295,40319,40355,40379]) (.leaf [40454,40469,40484,40580,40700,40745,40751]))))))))

set_option maxRecDepth 100000 in
private def t6 : Tree :=
  (.node 22334 (.node 9794 (.node 6296 (.leaf [2525,2534,2990,3326,3524,3656,4511,4970,4976,5465,5501,5999]) (.leaf [6296,6329,6629,6950,7949,8105,8135,8300,8306,8435,8930,9431])) (.node 14570 (.leaf [9794,10121,10616,10916,11111,11405,11576,12266,12401,13715,14210,14540]) (.leaf [14570,15239,15371,15890,16190,16220,16361,16391,17849,18374,21641,21965]))) (.node 32066 (.node 27611 (.leaf [22334,23294,23459,23810,24110,24119,24140,24275,25595,26615,27281,27449]) (.leaf [27611,27776,28409,28601,29261,29390,29756,30215,30389,30746,31565,31895])) (.node 36989 (.leaf [32066,32855,33020,33545,34019,34175,35195,35534,35660,35996,36185,36320]) (.leaf [36989,37319,37640,37835,38009,38165,39320,40610,40619,40646,40649]))))

set_option maxRecDepth 100000 in
private def t7 : Tree :=
  (.node 21974 (.node 11038 (.node 6014 (.node 3866 (.leaf [2369,2429,2669,2699,2750,2924,2999,3410,3584,3746,3824,3854]) (.leaf [3866,4010,4019,4070,4571,5009,5144,5174,5501,5504,5720,5999])) (.node 7814 (.leaf [6014,6125,6179,6244,6329,6380,6836,7049,7169,7649,7661,7709]) (.node 8819 (.leaf [7814,7865,7874,7903,7946,7994,8030,8156,8201,8204,8309,8398]) (.leaf [8819,9029,9223,9379,9974,10121,10378,10466,10543,10625,10670,11000])))) (.node 15539 (.node 12650 (.leaf [11038,11174,11249,11495,11900,11990,12025,12095,12164,12329,12431,12599]) (.node 13769 (.leaf [12650,12659,12685,12776,12824,12853,13100,13229,13339,13424,13550,13649]) (.leaf [13769,13843,14054,14144,14249,14255,14630,14804,15290,15299,15419,15464]))) (.node 16940 (.leaf [15539,15658,15746,15785,15794,16244,16318,16355,16364,16409,16685,16784]) (.node 18104 (.leaf [16940,17024,17345,17390,17549,17564,17600,17638,17729,17794,17959,18044]) (.leaf [18104,18425,18625,18701,18710,18995,19034,19094,19250,19288,21809,21965]))))) (.node 30965 (.node 25714 (.node 24238 (.leaf [21974,22394,22799,23045,23294,23336,23384,23459,23549,23569,23780,23981]) (.leaf [24238,24275,24329,24494,24530,24809,25151,25310,25364,25558,25649,25685])) (.node 27839 (.leaf [25714,25934,26189,26294,26380,26624,26630,27005,27119,27131,27170,27419]) (.node 28769 (.leaf [27839,28124,28169,28244,28265,28274,28445,28519,28528,28565,28664,28739]) (.leaf [28769,29069,29159,29270,29276,29426,29444,29518,29609,30266,30419,30914])))) (.node 37409 (.node 33551 (.leaf [30965,31739,31790,31895,32069,32369,32534,32891,33074,33148,33389,33478]) (.node 35504 (.leaf [33551,33569,33734,33854,33896,33935,33973,34214,34535,34679,34795,35284]) (.leaf [35504,35714,35779,35785,35953,35999,36044,36164,36245,36329,37016,37361]))) (.node 38999 (.leaf [37409,37835,38098,38171,38189,38234,38260,38354,38399,38516,38584,38804]) (.node 40075 (.leaf [38999,39014,39125,39164,39320,39341,39455,39554,39580,39794,39884,40040]) (.leaf [40075,40481,40499]))))))

set_option maxRecDepth 100000 in
private def t8 : Tree :=
  (.node 18104 (.node 8456 (.node 4690 (.leaf [2420,2609,2639,2846,3029,3454,3494,3599,3656,3821,4220,4589]) (.leaf [4690,4976,5225,5819,6164,6265,6374,6754,6920,7199,7424,8369])) (.node 12109 (.leaf [8456,8510,9095,9560,9830,9866,10090,10421,10909,11255,11324,12020]) (.node 14675 (.leaf [12109,12364,12404,12494,12724,12749,13076,13394,13529,14054,14306,14615]) (.leaf [14675,14713,15374,15745,16544,16994,17036,17389,17609,17681,17684,17719])))) (.node 31376 (.node 22999 (.leaf [18104,18500,18964,18970,18995,19199,21806,22214,22303,22304,22429,22925]) (.node 26681 (.leaf [22999,23564,23951,24056,24230,24281,24794,24820,24940,25109,26069,26606]) (.leaf [26681,27440,27581,28175,28241,28274,28325,29099,29200,29204,29854,29894]))) (.node 34309 (.leaf [31376,31484,31504,31675,31970,32080,32159,32555,32600,33026,33059,33989]) (.node 39089 (.leaf [34309,35531,35636,35831,36119,36125,36374,36980,37115,38354,38564,38834]) (.leaf [39089,39224,39569,39839,40091,40304,40391,40415,40529,40565])))))

set_option maxRecDepth 100000 in
private def t9 : Tree :=
  (.node 23324 (.node 12236 (.node 6884 (.node 4016 (.node 2831 (.node 2639 (.leaf [2330,2336,2450,2459,2474,2495,2504,2546,2549,2594,2606,2624]) (.leaf [2639,2660,2669,2684,2696,2699,2744,2759,2774,2786,2801,2804])) (.node 3109 (.leaf [2831,2849,2855,2863,2945,2950,2954,2990,3026,3029,3089,3104]) (.node 3734 (.leaf [3109,3125,3131,3359,3395,3410,3464,3524,3665,3686,3701,3731]) (.leaf [3734,3761,3778,3854,3869,3899,3920,3944,3950,3980,3989,4010])))) (.node 5540 (.node 4495 (.leaf [4016,4055,4070,4091,4109,4154,4199,4235,4244,4259,4289,4490]) (.node 5054 (.leaf [4495,4549,4595,4649,4664,4685,4745,4760,4814,4844,4859,4970]) (.leaf [5054,5081,5114,5144,5186,5210,5234,5249,5465,5474,5489,5519]))) (.node 5840 (.leaf [5540,5564,5593,5599,5600,5684,5774,5795,5800,5810,5824,5831]) (.node 6394 (.leaf [5840,5894,5974,5981,6089,6134,6179,6239,6245,6254,6299,6329]) (.leaf [6394,6419,6431,6434,6629,6700,6704,6746,6764,6791,6794,6836]))))) (.node 8900 (.node 7664 (.node 7286 (.leaf [6884,6910,6929,6959,6986,7061,7064,7094,7115,7165,7214,7280]) (.leaf [7286,7289,7316,7319,7334,7385,7394,7400,7409,7424,7639,7646])) (.node 8114 (.leaf [7664,7709,7745,7754,7784,7790,7850,7874,7916,8036,8051,8105]) (.node 8369 (.leaf [8114,8135,8141,8144,8156,8201,8275,8299,8306,8324,8350,8360]) (.leaf [8369,8411,8444,8465,8474,8486,8489,8519,8560,8564,8579,8899])))) (.node 11029 (.node 9536 (.leaf [8900,9101,9131,9176,9223,9236,9238,9260,9314,9356,9431,9434]) (.node 10091 (.leaf [9536,9550,9791,9794,9836,9860,9874,9929,9971,10055,10061,10063]) (.leaf [10091,10259,10375,10451,10511,10589,10604,10669,10709,10715,10945,10991]))) (.node 11360 (.leaf [11029,11096,11111,11114,11129,11194,11195,11216,11249,11315,11351,11359]) (.node 11929 (.leaf [11360,11405,11524,11540,11549,11645,11651,11675,11681,11689,11696,11705]) (.leaf [11929,11990,11999,12020,12040,12065,12074,12095,12155,12184,12200,12230])))))) (.node 16640 (.node 13859 (.node 12839 (.node 12581 (.leaf [12236,12254,12266,12349,12374,12425,12434,12440,12506,12509,12524,12560]) (.leaf [12581,12599,12614,12635,12650,12679,12680,12685,12695,12725,12734,12824])) (.node 13196 (.leaf [12839,12844,12869,13091,13094,13106,13109,13151,13166,13184,13190,13195]) (.node 13499 (.leaf [13196,13199,13244,13250,13319,13339,13340,13364,13391,13424,13439,13474]) (.leaf [13499,13505,13520,13529,13550,13601,13640,13664,13754,13811,13820,13844])))) (.node 15284 (.node 14354 (.leaf [13859,14054,14075,14081,14099,14135,14144,14150,14180,14249,14255,14306]) (.node 14834 (.leaf [14354,14404,14405,14411,14429,14459,14564,14585,14639,14675,14744,14759]) (.leaf [14834,14869,14876,14879,14906,14924,14960,14981,15014,15200,15205,15254]))) (.node 15569 (.leaf [15284,15305,15329,15344,15419,15463,15485,15494,15500,15509,15530,15539]) (.node 16229 (.leaf [15569,15674,15716,15734,15830,15869,15899,15914,15950,15995,16004,16199]) (.leaf [16229,16265,16334,16391,16394,16400,16430,16451,16454,16490,16556,16574]))))) (.node 18590 (.node 17129 (.node 16961 (.leaf [16640,16645,16685,16694,16739,16790,16820,16850,16886,16931,16934,16949]) (.leaf [16961,16963,16964,16970,16985,16994,17021,17024,17045,17054,17111,17114])) (.node 17549 (.leaf [17129,17150,17159,17351,17354,17390,17420,17425,17444,17459,17509,17516]) (.node 17935 (.leaf [17549,17564,17606,17615,17654,17714,17729,17804,17819,17846,17915,17930]) (.leaf [17935,17981,18041,18050,18104,18119,18365,18371,18374,18419,18461,18479])))) (.node 21895 (.node 19001 (.leaf [18590,18595,18611,18614,18626,18628,18665,18695,18719,18809,18839,18865]) (.node 19259 (.leaf [19001,19025,19106,19124,19136,19160,19166,19181,19190,19196,19199,19211]) (.leaf [19259,19280,19286,19304,21644,21718,21719,21734,21745,21836,21839,21890]))) (.node 22390 (.leaf [21895,21929,22001,22004,22016,22049,22064,22130,22169,22211,22334,22349]) (.node 22934 (.leaf [22390,22394,22424,22625,22679,22709,22768,22769,22889,22903,22904,22910]) (.leaf [22934,22993,23060,23143,23174,23219,23234,23246,23264,23300,23306,23321]))))))) (.node 32624 (.node 28340 (.node 26024 (.node 24275 (.node 23870 (.leaf [23324,23339,23360,23410,23459,23471,23504,23549,23585,23594,23780,23803]) (.leaf [23870,23885,23915,23924,23950,23954,24035,24065,24110,24119,24193,24215])) (.node 25031 (.leaf [24275,24311,24326,24371,24394,24440,24470,24575,24791,24875,24941,24965]) (.node 25400 (.leaf [25031,25034,25049,25106,25136,25225,25244,25286,25355,25363,25364,25376]) (.leaf [25400,25451,25453,25468,25571,25595,25631,25649,25679,25685,25933,25934])))) (.node 27251 (.node 26294 (.leaf [26024,26054,26069,26099,26120,26126,26144,26180,26209,26234,26255,26284]) (.node 26684 (.leaf [26294,26330,26354,26366,26369,26380,26420,26519,26534,26594,26621,26639]) (.leaf [26684,26915,26951,26954,26995,26999,27059,27089,27104,27170,27209,27224]))) (.node 27659 (.leaf [27251,27266,27374,27419,27440,27464,27545,27551,27554,27595,27605,27614]) (.node 28120 (.leaf [27659,27671,27740,27749,27776,27839,27860,27869,27884,28079,28105,28106]) (.leaf [28120,28124,28169,28181,28204,28214,28235,28244,28274,28286,28289,28316]))))) (.node 30235 (.node 29090 (.node 28565 (.leaf [28340,28364,28376,28400,28409,28429,28445,28499,28514,28529,28541,28544]) (.leaf [28565,28579,28664,28690,28709,28784,28826,28841,28850,28865,29066,29069])) (.node 29426 (.leaf [29090,29104,29144,29159,29201,29204,29299,29329,29351,29360,29366,29425]) (.node 29924 (.leaf [29426,29441,29500,29600,29675,29684,29765,29819,29834,29864,29885,29894]) (.leaf [29924,29930,29936,29960,29975,29990,29998,30013,30014,30029,30215,30224])))) (.node 31379 (.node 30479 (.leaf [30235,30251,30254,30305,30329,30335,30356,30386,30389,30419,30434,30475]) (.node 30806 (.leaf [30479,30494,30508,30596,30635,30641,30644,30659,30689,30719,30754,30800]) (.leaf [30806,30875,30884,30950,30971,30974,31001,31205,31214,31241,31259,31295]))) (.node 31864 (.leaf [31379,31385,31409,31466,31475,31511,31616,31738,31739,31826,31829,31844]) (.node 32069 (.leaf [31864,31901,31904,31910,31961,31964,31976,31984,31994,32006,32009,32039]) (.leaf [32069,32105,32129,32174,32369,32395,32396,32399,32480,32489,32525,32564])))))) (.node 36914 (.node 34634 (.node 33386 (.node 32954 (.leaf [32624,32650,32669,32690,32699,32714,32771,32804,32834,32861,32909,32930]) (.leaf [32954,32981,33029,33050,33095,33125,33131,33134,33149,33161,33350,33359])) (.node 33899 (.leaf [33386,33445,33449,33494,33551,33554,33644,33686,33815,33821,33869,33881]) (.node 34175 (.leaf [33899,33929,33956,33989,34009,34040,34049,34061,34109,34139,34145,34154]) (.leaf [34175,34184,34214,34229,34270,34316,34319,34535,34544,34559,34595,34616])))) (.node 35621 (.node 34835 (.leaf [34634,34646,34649,34700,34706,34709,34715,34753,34754,34760,34784,34795]) (.node 35239 (.leaf [34835,34841,34871,34934,35099,35105,35165,35171,35174,35195,35204,35219]) (.leaf [35239,35284,35285,35290,35293,35300,35309,35504,35534,35585,35594,35615]))) (.node 36161 (.leaf [35621,35624,35630,35690,35696,35756,35855,35876,35999,36020,36026,36125]) (.node 36359 (.leaf [36161,36164,36191,36194,36200,36209,36260,36269,36299,36326,36329,36356]) (.leaf [36359,36401,36416,36460,36464,36650,36689,36761,36824,36839,36890,36905]))))) (.node 39058 (.node 37924 (.node 37319 (.leaf [36914,36959,36989,37001,37019,37025,37034,37055,37115,37229,37235,37310]) (.leaf [37319,37409,37439,37454,37640,37649,37754,37769,37775,37811,37844,37895])) (.node 38465 (.leaf [37924,37991,38135,38141,38165,38249,38300,38354,38375,38384,38395,38426]) (.node 38816 (.leaf [38465,38474,38495,38501,38519,38560,38561,38564,38570,38576,38609,38804]) (.leaf [38816,38834,38849,38923,38924,38960,38969,38984,38990,39014,39041,39044])))) (.node 40004 (.node 39329 (.leaf [39058,39059,39095,39134,39164,39224,39239,39244,39254,39260,39320,39326]) (.node 39598 (.leaf [39329,39379,39404,39410,39419,39431,39464,39479,39491,39494,39584,39596]) (.leaf [39598,39824,39839,39869,39880,39884,39890,39899,39950,39959,39964,39979]))) (.node 40334 (.leaf [40004,40075,40079,40085,40121,40124,40129,40211,40214,40226,40229,40250]) (.node 40739 (.leaf [40334,40379,40405,40451,40484,40544,40549,40559,40619,40649,40664,40709]) (.leaf [40739]))))))))

set_option maxRecDepth 100000 in
private def t10 : Tree :=
  (.node 25961 (.node 12734 (.leaf [2360,3374,4574,5225,5675,6085,6409,7046,7115,10511,12190,12611]) (.leaf [12734,14500,15740,16556,17140,17606,18425,22796,24235,24470,25054,25634])) (.node 39956 (.leaf [25961,26710,29090,29353,30416,31330,32414,32809,35495,36866,38914,38920]) (.leaf [39956])))

set_option maxRecDepth 100000 in
private def t11 : Tree :=
  (.leaf [5774,10550,13190,13199,17975,18479,23264,28544,32009,35309,36959,38111])

set_option maxRecDepth 100000 in
private def t12 : Tree :=
  (.node 18539 (.node 8081 (.node 4070 (.leaf [2329,2534,2639,2780,2960,3029,3359,3434,3590,3770,3854,3926]) (.node 5803 (.leaf [4070,4085,4109,4123,4160,4289,4694,4855,4948,5015,5510,5515]) (.leaf [5803,5969,6089,6674,6860,6884,6959,7196,7379,7424,7874,7910]))) (.node 14180 (.node 11905 (.leaf [8081,8219,8369,8413,8443,8579,9224,9281,9313,10139,11201,11699]) (.leaf [11905,12104,12356,12395,13250,13415,13429,13525,13634,13739,13754,14156])) (.node 16495 (.leaf [14180,14315,14350,14414,15014,15344,15500,15659,15881,15914,16229,16439]) (.leaf [16495,16654,16739,16904,16994,17159,17420,17474,17516,17600,17879,18455])))) (.node 32834 (.node 27194 (.node 23834 (.leaf [18539,18596,19000,19130,19199,21659,22724,22811,23324,23329,23339,23570]) (.leaf [23834,24374,25010,25070,26099,26174,26305,26375,26429,26534,26621,26639])) (.node 29894 (.leaf [27194,27224,27521,27665,27884,28376,28826,29234,29414,29564,29585,29819]) (.leaf [29894,30404,30584,30599,30844,30884,30974,31421,31513,31775,32525,32624]))) (.node 37244 (.node 34834 (.leaf [32834,32879,33464,33568,33644,33974,33989,34130,34319,34514,34604,34709]) (.leaf [34834,35579,35629,35801,36080,36176,36329,36416,36686,36926,37001,37094])) (.node 38900 (.leaf [37244,37360,37385,37649,37810,37835,38069,38270,38276,38495,38605,38879]) (.leaf [38900,38929,38968,38999,39431,39794,40085,40495])))))

set_option maxRecDepth 100000 in
private def t13 : Tree :=
  (.node 27749 (.leaf [2330,3749,4241,6164,12494,17045,17516,18044,19034,22304,24530,25430]) (.leaf [27749,28244,28565,28739,28760,34271,34925,38234,38330,39389,39989,40289]))

set_option maxRecDepth 100000 in
private def t14 : Tree :=
  (.node 19189 (.node 11984 (.node 7169 (.leaf [2429,2875,3134,3359,3584,4001,4195,4679,4919,5651,6884,7004]) (.leaf [7169,7286,7400,7630,8414,9269,10390,10391,10415,10946,11669,11909])) (.node 15236 (.leaf [11984,12355,12475,12845,13180,13850,14045,14054,14126,14249,14519,14729]) (.node 17555 (.leaf [15236,15329,15704,15730,16220,16300,16319,16534,16829,16961,17359,17450]) (.leaf [17555,17645,17755,17795,18005,18080,18125,18140,18379,18634,18739,18934])))) (.node 33719 (.node 25706 (.leaf [19189,21673,21761,21764,22385,22634,23195,23969,23984,24295,25390,25565]) (.node 29365 (.leaf [25706,26005,26360,26456,26564,26669,27040,27266,27280,27419,28274,28664]) (.leaf [29365,30221,30835,32621,32639,32740,32773,32804,32930,33349,33515,33659]))) (.node 37451 (.leaf [33719,34184,34604,34930,35174,35500,35509,35578,36100,36821,37061,37436]) (.node 39884 (.leaf [37451,37751,38336,38804,39011,39155,39164,39268,39373,39823,39875,39881]) (.leaf [39884,39985,40138,40213])))))

set_option maxRecDepth 100000 in
private def t15 : Tree :=
  (.node 26195 (.node 13496 (.leaf [2699,2864,4589,4724,7709,8039,10454,10526,11195,11324,11594,13346]) (.leaf [13496,13796,14261,14396,14801,15419,21944,22739,24449,24551,24560,26045])) (.node 34979 (.leaf [26195,26495,26615,26930,26960,27500,27689,28211,30674,31349,33149,34559]) (.leaf [34979,36794])))

set_option maxRecDepth 100000 in
private def t16 : Tree :=
  (.node 16904 (.leaf [2420,2534,4604,7001,7379,8954,10384,11354,13259,13310,13439,13670]) (.node 30476 (.leaf [16904,19001,22826,24854,25408,26024,26531,26924,27130,28829,29501,30424]) (.leaf [30476,30926,31700,33635,33974,34760,35525,35539])))

set_option maxRecDepth 100000 in
private def t17 : Tree :=
  (.node 23083 (.node 12044 (.node 6884 (.node 4616 (.node 3419 (.node 2639 (.leaf [2336,2405,2459,2465,2471,2474,2546,2594,2615,2620,2630,2636]) (.node 2966 (.leaf [2639,2660,2684,2699,2711,2759,2786,2795,2854,2900,2924,2960]) (.leaf [2966,2999,3020,3029,3119,3125,3134,3325,3329,3359,3365,3374]))) (.node 3869 (.leaf [3419,3464,3494,3524,3599,3656,3659,3686,3764,3793,3839,3854]) (.node 4169 (.leaf [3869,3914,3950,3995,4055,4076,4094,4108,4124,4145,4154,4160]) (.leaf [4169,4184,4226,4229,4244,4250,4259,4264,4289,4484,4574,4589])))) (.node 5729 (.node 4894 (.leaf [4616,4619,4649,4670,4679,4694,4721,4736,4784,4814,4859,4889]) (.node 5465 (.leaf [4894,4933,4949,4985,5096,5111,5135,5144,5189,5219,5234,5246]) (.leaf [5465,5471,5474,5504,5590,5594,5609,5639,5666,5681,5705,5726]))) (.node 6224 (.leaf [5729,5773,5774,5794,5981,5999,6005,6134,6164,6178,6215,6221]) (.node 6629 (.leaf [6224,6239,6245,6250,6269,6311,6329,6334,6380,6433,6434,6626]) (.leaf [6629,6659,6710,6745,6749,6755,6764,6794,6823,6824,6839,6860]))))) (.node 9209 (.node 8180 (.node 7289 (.leaf [6884,6913,6914,6929,6959,7064,7091,7094,7115,7154,7199,7280]) (.node 7790 (.leaf [7289,7334,7391,7421,7424,7640,7646,7655,7664,7709,7774,7775]) (.leaf [7790,7805,7829,7865,7874,7904,7961,8045,8059,8060,8126,8135]))) (.node 8411 (.leaf [8180,8189,8203,8224,8240,8249,8279,8309,8369,8375,8384,8398]) (.node 8765 (.leaf [8411,8414,8444,8459,8465,8471,8474,8510,8516,8519,8560,8579]) (.leaf [8765,8864,8900,8909,8984,9019,9035,9049,9130,9134,9194,9200])))) (.node 11009 (.node 9794 (.leaf [9209,9229,9230,9431,9461,9470,9476,9478,9479,9538,9550,9569]) (.node 10334 (.leaf [9794,9884,9896,9958,9971,10034,10045,10085,10114,10205,10219,10259]) (.leaf [10334,10394,10420,10454,10505,10534,10589,10631,10691,10721,10940,10961]))) (.node 11279 (.leaf [11009,11030,11045,11104,11114,11150,11174,11185,11189,11219,11249,11270]) (.node 11549 (.leaf [11279,11285,11294,11324,11345,11384,11414,11444,11450,11459,11480,11495]) (.leaf [11549,11615,11645,11666,11669,11699,11714,11900,11924,11939,12029,12043])))))) (.node 16364 (.node 14309 (.node 13229 (.node 12539 (.leaf [12044,12178,12184,12340,12403,12434,12446,12449,12479,12506,12514,12530]) (.node 12815 (.leaf [12539,12568,12596,12599,12614,12689,12724,12731,12734,12755,12770,12776]) (.leaf [12815,12860,12869,13054,13055,13064,13085,13094,13151,13184,13199,13220]))) (.node 13529 (.leaf [13229,13259,13334,13349,13364,13385,13394,13430,13475,13499,13514,13528]) (.node 13844 (.leaf [13529,13559,13565,13574,13595,13648,13685,13694,13724,13754,13766,13769]) (.leaf [13844,13859,14051,14053,14054,14075,14083,14144,14159,14164,14174,14248])))) (.node 15344 (.node 14639 (.leaf [14309,14345,14354,14380,14411,14459,14480,14489,14504,14549,14564,14584]) (.node 14924 (.leaf [14639,14668,14675,14681,14714,14749,14756,14759,14794,14834,14849,14909]) (.leaf [14924,14960,14969,14981,14984,14996,15011,15014,15239,15251,15254,15299]))) (.node 15629 (.leaf [15344,15394,15419,15448,15455,15461,15494,15499,15500,15539,15569,15581]) (.node 15935 (.leaf [15629,15644,15658,15665,15671,15674,15731,15823,15869,15881,15899,15914]) (.leaf [15935,15959,15974,15980,15989,16004,16199,16229,16265,16274,16280,16334]))))) (.node 18800 (.node 17549 (.node 16724 (.leaf [16364,16376,16385,16438,16453,16496,16499,16544,16556,16610,16619,16715]) (.node 17114 (.leaf [16724,16739,16769,16775,16784,16829,16886,16889,16940,16979,16994,17024]) (.leaf [17114,17150,17159,17354,17375,17381,17396,17399,17465,17489,17515,17534]))) (.node 17816 (.leaf [17549,17599,17600,17609,17615,17654,17684,17711,17720,17726,17729,17785]) (.node 18419 (.leaf [17816,17846,17876,17960,18044,18104,18110,18124,18134,18146,18380,18389]) (.leaf [18419,18431,18434,18479,18523,18530,18539,18575,18614,18704,18709,18794])))) (.node 21914 (.node 19136 (.leaf [18800,18809,18859,18869,18914,18973,18974,19004,19030,19049,19094,19100]) (.node 21734 (.leaf [19136,19139,19160,19169,19184,19211,19274,19295,19304,21650,21680,21719]) (.leaf [21734,21749,21763,21776,21779,21799,21824,21835,21839,21845,21854,21899]))) (.node 22334 (.leaf [21914,21919,21920,21928,21944,21970,21974,22019,22109,22169,22304,22325]) (.node 22730 (.leaf [22334,22384,22414,22424,22439,22625,22634,22655,22676,22679,22706,22724]) (.leaf [22730,22739,22769,22795,22835,22904,22925,22931,22934,22963,22991,23006]))))))) (.node 32524 (.node 27770 (.node 25465 (.node 24281 (.node 23495 (.leaf [23083,23120,23150,23159,23210,23264,23294,23330,23360,23384,23389,23459]) (.node 23951 (.leaf [23495,23525,23561,23570,23594,23780,23789,23819,23831,23909,23924,23945]) (.leaf [23951,23981,24035,24044,24080,24089,24119,24164,24206,24221,24230,24245]))) (.node 24898 (.leaf [24281,24449,24461,24494,24515,24524,24539,24584,24794,24851,24866,24869]) (.node 25199 (.leaf [24898,24914,24941,24959,25034,25054,25076,25079,25108,25115,25139,25151]) (.leaf [25199,25229,25234,25244,25265,25270,25310,25355,25379,25384,25394,25451])))) (.node 26534 (.node 25730 (.leaf [25465,25484,25544,25564,25574,25595,25625,25646,25685,25691,25700,25715]) (.node 26189 (.leaf [25730,25739,25934,25979,26044,26045,26050,26054,26069,26099,26144,26180]) (.leaf [26189,26200,26210,26234,26291,26294,26309,26374,26384,26420,26464,26474]))) (.node 27044 (.leaf [26534,26549,26555,26585,26636,26639,26675,26684,26720,26729,26924,26969]) (.node 27521 (.leaf [27044,27050,27059,27085,27133,27164,27215,27224,27434,27449,27464,27506]) (.leaf [27521,27539,27554,27614,27620,27626,27659,27686,27689,27710,27749,27761]))))) (.node 29969 (.node 28769 (.node 28160 (.leaf [27770,27779,27785,27814,27839,27860,27866,27868,27869,27875,27884,28070]) (.node 28399 (.leaf [28160,28169,28205,28211,28214,28244,28265,28274,28280,28289,28360,28370]) (.leaf [28399,28430,28436,28439,28496,28499,28514,28544,28574,28619,28709,28736]))) (.node 29225 (.leaf [28769,28829,28844,28865,28874,29060,29069,29099,29144,29174,29186,29204]) (.node 29560 (.leaf [29225,29234,29264,29279,29308,29330,29365,29420,29429,29525,29531,29534]) (.leaf [29560,29564,29600,29660,29684,29699,29725,29729,29834,29864,29915,29936])))) (.node 31379 (.node 30521 (.leaf [29969,29975,29984,29995,30014,30029,30215,30251,30314,30359,30389,30434]) (.node 30875 (.leaf [30521,30524,30584,30635,30644,30650,30674,30689,30710,30731,30800,30815]) (.leaf [30875,30880,30905,30914,30929,30971,31214,31244,31289,31304,31334,31349]))) (.node 31634 (.leaf [31379,31394,31414,31421,31453,31495,31499,31511,31574,31580,31588,31631]) (.node 32084 (.leaf [31634,31660,31796,31814,31829,31835,31844,31874,31990,32009,32030,32083]) (.leaf [32084,32126,32135,32150,32174,32360,32369,32399,32405,32414,32459,32474])))))) (.node 36944 (.node 34784 (.node 33644 (.node 32834 (.leaf [32524,32525,32546,32549,32564,32576,32615,32624,32669,32696,32744,32789]) (.node 33149 (.leaf [32834,32894,32951,32974,32980,32998,32999,33029,33071,33110,33134,33140]) (.leaf [33149,33160,33389,33449,33491,33494,33521,33566,33569,33611,33613,33614]))) (.node 34109 (.leaf [33644,33679,33851,33889,33896,33959,33973,33989,34019,34040,34064,34094]) (.node 34514 (.leaf [34109,34124,34130,34139,34154,34184,34214,34220,34229,34250,34319,34505]) (.leaf [34514,34544,34559,34634,34649,34669,34679,34700,34705,34708,34769,34775])))) (.node 36044 (.node 35030 (.leaf [34784,34798,34811,34844,34874,34889,34949,34963,34976,34979,35009,35021]) (.node 35594 (.leaf [35030,35039,35090,35111,35144,35204,35279,35293,35309,35531,35540,35546]) (.leaf [35594,35609,35620,35630,35639,35659,35735,35759,35825,35879,35921,35999]))) (.node 36299 (.leaf [36044,36074,36080,36115,36119,36125,36131,36185,36209,36250,36260,36284]) (.node 36674 (.leaf [36299,36320,36344,36349,36350,36356,36359,36419,36431,36455,36464,36659]) (.leaf [36674,36701,36749,36779,36785,36794,36815,36824,36838,36839,36869,36920]))))) (.node 39239 (.node 38279 (.node 37244 (.leaf [36944,36959,36980,37019,37070,37076,37091,37109,37115,37124,37154,37175]) (.node 37813 (.leaf [37244,37249,37310,37361,37364,37400,37409,37454,37679,37750,37769,37775]) (.leaf [37813,37814,37829,37850,37880,37925,37949,38095,38144,38174,38216,38263]))) (.node 38549 (.leaf [38279,38300,38354,38399,38414,38419,38435,38465,38474,38488,38501,38504]) (.node 38990 (.leaf [38549,38563,38585,38609,38795,38804,38834,38894,38921,38924,38939,38960]) (.leaf [38990,39059,39074,39095,39104,39130,39134,39155,39164,39179,39215,39224])))) (.node 40288 (.node 39509 (.leaf [39239,39244,39260,39269,39290,39299,39335,39344,39419,39424,39434,39464]) (.node 39929 (.leaf [39509,39551,39590,39596,39599,39791,39820,39824,39836,39839,39884,39914]) (.leaf [39929,39949,39973,40004,40046,40049,40094,40151,40229,40241,40259,40286]))) (.node 40489 (.leaf [40288,40310,40319,40325,40331,40370,40375,40379,40394,40424,40454,40484]) (.node 40724 (.leaf [40489,40535,40574,40586,40589,40609,40610,40619,40646,40649,40664,40709]) (.leaf [40724,40739]))))))))

set_option maxRecDepth 100000 in
private def t18 : Tree :=
  (.node 26204 (.node 12860 (.node 5015 (.leaf [2471,2600,2669,2780,2795,3335,3629,4288,4289,4730,4775,4814]) (.node 7751 (.leaf [5015,5240,5270,5279,5609,6059,6080,6230,6434,6719,7259,7649]) (.leaf [7751,7910,8579,10063,10199,10259,10724,11219,12119,12641,12701,12704]))) (.node 18776 (.node 15664 (.leaf [12860,12869,13235,13325,13469,13625,13811,14189,14804,15014,15464,15584]) (.leaf [15664,16324,16664,17159,17345,17690,17705,17786,17845,17846,17974,18149])) (.node 23594 (.leaf [18776,18839,19135,19294,19304,21806,21944,22109,22160,23089,23126,23324]) (.leaf [23594,23779,24404,24584,25439,25729,25736,25739,25970,26039,26069,26120])))) (.node 32825 (.node 27884 (.leaf [26204,26399,26624,27056,27214,27251,27416,27431,27440,27665,27709,27881]) (.node 30359 (.leaf [27884,28160,28190,28379,28685,28736,29231,29234,29240,29411,30029,30236]) (.leaf [30359,30595,30710,30763,30884,31349,31541,31775,32174,32413,32504,32534]))) (.node 37811 (.node 34979 (.leaf [32825,32855,32960,33400,33479,33985,34085,34310,34319,34670,34676,34835]) (.leaf [34979,35255,35959,36155,36289,36464,36650,36794,37070,37160,37400,37690])) (.node 40610 (.leaf [37811,37835,37849,37969,37978,38225,38444,38609,38900,38929,39260,39919]) (.leaf [40610,40646])))))

set_option maxRecDepth 100000 in
private def t19 : Tree :=
  (.node 22304 (.node 12689 (.node 7235 (.node 4280 (.leaf [2384,2519,2594,2615,2789,2804,3320,3404,3464,3614,3785,3859]) (.leaf [4280,4724,4783,4975,5014,5189,5938,6164,6809,6929,7079,7229])) (.node 8444 (.leaf [7235,7258,7334,7400,7415,7619,7724,7754,8045,8320,8360,8404]) (.leaf [8444,9356,9389,10054,10228,11525,11548,11594,12109,12275,12494,12565]))) (.node 16694 (.node 14683 (.leaf [12689,12695,13199,13346,13439,13484,13769,14144,14180,14495,14590,14669]) (.leaf [14683,14909,14999,15404,15509,15539,15910,16004,16304,16310,16364,16631])) (.node 18950 (.leaf [16694,16979,16990,17054,17384,17444,17555,17630,17639,17924,18479,18944]) (.leaf [18950,19135,19169,19214,21656,21679,21899,21911,21920,22091,22099,22211])))) (.node 31244 (.node 26960 (.node 24965 (.leaf [22304,22346,22409,22739,23006,23290,23561,23579,23824,23861,24154,24200]) (.leaf [24965,24989,25211,25964,26024,26051,26189,26294,26561,26609,26696,26728])) (.node 28820 (.leaf [26960,27049,27085,27344,27625,27629,27719,27749,27794,28289,28544,28739]) (.leaf [28820,29114,29189,29339,29849,29984,30214,30260,30470,30509,30674,30800]))) (.node 34811 (.node 33119 (.leaf [31244,31325,31475,31675,32084,32114,32150,32369,32609,32636,32645,32894]) (.leaf [33119,33164,33389,33554,33650,33658,34154,34183,34265,34274,34526,34559])) (.node 37079 (.leaf [34811,34844,34879,35024,35309,35549,35945,36419,36434,36460,36649,36959]) (.node 38353 (.leaf [37079,37198,37421,37775,37780,37889,37994,38015,38020,38140,38165,38299]) (.leaf [38353,38504,38509,38594,38906,38935,38981,39005,39259,39860,40370,40489]))))))

set_option maxRecDepth 100000 in
private def t20 : Tree :=
  (.node 25063 (.node 14741 (.leaf [2369,2785,3940,4640,7049,7075,7370,8560,10045,10210,13271,14306]) (.leaf [14741,15245,15823,16244,16901,17045,17729,17774,18625,22226,22420,22750])) (.node 34271 (.leaf [25063,26044,26585,27005,27440,28109,28169,28430,30305,30664,31400,33770]) (.leaf [34271,37685,39085,39244,39580])))

set_option maxRecDepth 100000 in
private def t21 : Tree :=
  (.node 29975 (.node 17024 (.leaf [3350,5225,5969,6329,6881,8195,10346,12104,12824,13154,14795,15230]) (.leaf [17024,17684,17705,22061,23150,23459,24374,25190,25460,27839,29090,29420])) (.node 39794 (.leaf [29975,30245,32786,34214,34769,37679,37736,38795,38999,39161,39320,39554]) (.leaf [39794,40211,40610])))

set_option maxRecDepth 100000 in
private def t22 : Tree :=
  (.node 31841 (.leaf [3464,4124,4610,6929,8249,11381,14354,14840,16004,16499,27389,27554]) (.leaf [31841,32999,34154,36290]))

set_option maxRecDepth 100000 in
private def t23 : Tree :=
  (.node 23144 (.node 11609 (.node 6824 (.node 4559 (.leaf [2501,2950,2960,3020,3131,3329,3359,3854,3895,3959,4010,4184]) (.leaf [4559,4649,4970,5060,5089,5110,5546,5555,5879,6154,6155,6386])) (.node 8965 (.leaf [6824,6884,7286,7315,7735,7784,7919,8081,8201,8240,8534,8765]) (.leaf [8965,9115,9524,10120,10226,10375,10949,11045,11245,11248,11264,11275]))) (.node 16694 (.node 14744 (.leaf [11609,11909,12266,12281,13094,13421,13424,13724,13850,14240,14249,14414]) (.leaf [14744,14818,14909,15539,15568,15734,15839,15914,15955,16000,16385,16496])) (.node 18836 (.leaf [16694,17366,17441,17540,17651,17800,18011,18044,18140,18344,18389,18784]) (.leaf [18836,18839,18929,19114,19159,21769,21809,22070,22106,22244,22870,23080])))) (.node 34139 (.node 27749 (.node 25925 (.leaf [23144,23293,23450,23480,23801,23984,24209,24251,24410,24850,25354,25529]) (.leaf [25925,25934,26429,26519,26594,26989,27130,27190,27296,27419,27524,27580])) (.node 31016 (.leaf [27749,27881,28244,28499,28661,29195,29359,29759,29833,29861,30350,30851]) (.leaf [31016,31499,31555,31949,32809,32945,33065,33389,33554,33779,33824,34039]))) (.node 38441 (.node 36775 (.leaf [34139,34310,34805,35264,35279,35299,35606,35771,35795,36044,36086,36296]) (.leaf [36775,36854,36944,37100,37270,37406,37445,37844,38255,38260,38330,38399])) (.node 40655 (.leaf [38441,38795,38936,38990,39056,39793,39815,39913,40075,40144,40204,40445]) (.leaf [40655,40736])))))

set_option maxRecDepth 100000 in
private def t24 : Tree :=
  (.node 18478 (.leaf [2774,4144,4784,4904,6755,7984,10394,10985,11714,14759,15671,16199]) (.node 29684 (.leaf [18478,18614,21674,22730,22769,23090,24116,24131,25574,26255,26684,28079]) (.leaf [29684,30689,31834,32564,34649,35630,35849,37229,38819])))

set_option maxRecDepth 100000 in
private def t25 : Tree :=
  (.node 13721 (.leaf [2804,3044,3434,3764,5240,5984,5999,7754,8399,10655,12164,13295]) (.node 28109 (.leaf [13721,14411,14684,15509,16799,17774,19235,23294,23369,26225,26420,27719]) (.leaf [28109,30989,33164,34799,37694,38486,38939,39269])))

set_option maxRecDepth 100000 in
private def t26 : Tree :=
  (.leaf [2825,7976,32555])

set_option maxRecDepth 100000 in
private def t27 : Tree :=
  (.node 17441 (.node 10205 (.leaf [2704,3029,3491,4280,4505,4850,5921,6101,6260,7279,8369,9476]) (.leaf [10205,11336,12026,12590,13415,13439,13684,14249,14261,15665,16190,16739])) (.node 28664 (.leaf [17441,17624,17870,18719,22175,23420,24035,25361,26024,26534,27419,27500]) (.leaf [28664,29156,29189,32561,33491,33644,36289,36454,38066])))

set_option maxRecDepth 100000 in
private def t28 : Tree :=
  (.leaf [2585,4600,14744,15251,15299,18554,26594,29654,32744])

set_option maxRecDepth 100000 in
private def t29 : Tree :=
  (.node 22436 (.node 9964 (.node 4085 (.leaf [2339,2429,2470,2474,2503,2594,2699,2825,3374,3404,3434,3674]) (.node 6838 (.leaf [4085,4550,4649,4895,5165,5630,5909,6146,6431,6754,6764,6809]) (.leaf [6838,6869,6914,6959,6989,7004,7619,7709,7948,9148,9179,9929]))) (.node 15670 (.node 13394 (.leaf [9964,10390,10685,11180,11261,11270,12070,12245,12485,12656,12703,12800]) (.leaf [13394,13859,14579,14624,14669,14720,14729,14758,14819,14834,15404,15419])) (.node 17845 (.leaf [15670,15674,15884,15974,16229,16289,16319,16663,16693,16940,17459,17681]) (.leaf [17845,17879,17924,18014,18524,18964,18974,19204,21845,22259,22370,22429])))) (.node 30515 (.node 26030 (.leaf [22436,23338,23585,23804,23819,23894,23951,24110,24866,24910,25535,25616]) (.node 28075 (.leaf [26030,26234,26263,26294,26639,26669,26714,27434,27545,27584,27629,27689]) (.leaf [28075,28205,29065,29234,29249,29278,29324,29339,29639,29669,29864,29893]))) (.node 35519 (.node 33026 (.leaf [30515,30674,30884,31424,31504,31640,32365,32369,32579,32624,32639,32990]) (.leaf [33026,33119,33149,33494,33655,34094,34183,34559,34834,35144,35204,35270])) (.node 38069 (.leaf [35519,35600,36043,36089,36824,37064,37250,37400,37948,37949,37994,38023]) (.leaf [38069,38339,38891,39928])))))

set_option maxRecDepth 100000 in
private def t30 : Tree :=
  (.node 22844 (.node 11606 (.node 6425 (.node 4166 (.node 2999 (.node 2578 (.leaf [2330,2339,2366,2426,2456,2459,2471,2474,2524,2534,2546,2549]) (.node 2789 (.leaf [2578,2591,2594,2615,2636,2669,2684,2699,2735,2756,2759,2765]) (.leaf [2789,2801,2804,2834,2855,2864,2876,2915,2950,2954,2966,2990]))) (.node 3584 (.node 3359 (.leaf [2999,3020,3026,3064,3074,3101,3104,3119,3131,3134,3329,3356]) (.leaf [3359,3374,3434,3440,3455,3461,3464,3515,3521,3524,3539,3566])) (.node 3950 (.leaf [3584,3590,3599,3664,3689,3740,3749,3824,3845,3869,3899,3944]) (.leaf [3950,3959,3980,3989,4015,4019,4034,4064,4070,4124,4151,4154])))) (.node 5144 (.node 4514 (.leaf [4166,4175,4184,4199,4244,4259,4265,4274,4279,4280,4289,4504]) (.node 4676 (.leaf [4514,4529,4556,4586,4604,4610,4615,4639,4640,4649,4661,4664]) (.leaf [4676,4679,4685,4769,4781,4811,4814,4919,4979,5015,5024,5053]))) (.node 5831 (.node 5635 (.leaf [5144,5158,5231,5276,5279,5465,5504,5555,5564,5579,5584,5600]) (.leaf [5635,5666,5684,5705,5729,5741,5750,5755,5765,5795,5801,5804])) (.node 6125 (.leaf [5831,5846,5870,5876,5894,5914,5923,5960,5969,5996,6050,6059]) (.leaf [6125,6161,6221,6224,6245,6254,6260,6268,6296,6299,6329,6404]))))) (.node 8546 (.node 7709 (.node 6929 (.leaf [6425,6659,6734,6754,6761,6764,6815,6824,6869,6875,6890,6914]) (.node 7244 (.leaf [6929,6959,6986,6989,6994,7040,7064,7094,7160,7169,7196,7199]) (.leaf [7244,7280,7286,7289,7310,7334,7379,7391,7409,7610,7649,7691]))) (.node 8141 (.node 7904 (.leaf [7709,7715,7724,7754,7774,7775,7781,7799,7805,7871,7880,7889]) (.leaf [7904,7916,7919,7939,7946,7979,8030,8036,8039,8054,8075,8129])) (.node 8354 (.leaf [8141,8144,8156,8180,8210,8240,8249,8294,8300,8306,8309,8315]) (.leaf [8354,8360,8405,8414,8434,8441,8444,8474,8489,8519,8531,8534])))) (.node 10379 (.node 8954 (.leaf [8546,8549,8564,8570,8576,8579,8795,8876,8899,8909,8936,8950]) (.node 9889 (.leaf [8954,9029,9059,9071,9149,9424,9425,9446,9479,9790,9836,9866]) (.leaf [9889,9919,9926,9956,10039,10045,10121,10189,10204,10280,10304,10349]))) (.node 11111 (.node 10708 (.leaf [10379,10424,10444,10466,10505,10514,10586,10601,10616,10631,10676,10705]) (.leaf [10708,10721,10939,10961,10985,11000,11024,11039,11045,11050,11075,11084])) (.node 11339 (.leaf [11111,11128,11129,11159,11165,11174,11210,11215,11216,11249,11270,11285]) (.leaf [11339,11354,11369,11405,11411,11426,11459,11516,11534,11540,11576,11579])))))) (.node 16361 (.node 14411 (.node 13151 (.node 12104 (.leaf [11606,11609,11669,11684,11696,11713,11900,11908,11915,11939,12065,12095]) (.node 12605 (.leaf [12104,12119,12155,12269,12425,12500,12506,12509,12515,12536,12590,12599]) (.leaf [12605,12704,12734,12764,12770,12809,12815,12866,13060,13064,13079,13091]))) (.node 13724 (.node 13394 (.leaf [13151,13220,13225,13229,13241,13271,13274,13294,13325,13334,13349,13364]) (.leaf [13394,13406,13414,13484,13496,13510,13550,13574,13589,13640,13649,13721])) (.node 14141 (.leaf [13724,13754,13760,13814,13819,13856,13859,14044,14045,14054,14066,14084]) (.leaf [14141,14144,14216,14219,14224,14249,14264,14306,14324,14338,14345,14354])))) (.node 15014 (.node 14645 (.leaf [14411,14464,14465,14516,14540,14549,14561,14576,14579,14585,14594,14630]) (.node 14876 (.leaf [14645,14681,14684,14710,14714,14735,14800,14804,14816,14819,14834,14849]) (.leaf [14876,14879,14899,14909,14915,14921,14960,14966,14968,14984,15004,15011]))) (.node 15629 (.node 15401 (.leaf [15014,15209,15239,15253,15299,15311,15335,15341,15344,15365,15374,15395]) (.leaf [15401,15419,15440,15446,15449,15464,15493,15509,15530,15535,15536,15625])) (.node 15884 (.leaf [15629,15674,15731,15770,15776,15785,15793,15800,15809,15823,15839,15869]) (.leaf [15884,15911,15959,15965,15974,16004,16190,16228,16229,16289,16334,16355]))))) (.node 18344 (.node 17015 (.node 16645 (.leaf [16361,16376,16430,16436,16445,16454,16490,16496,16499,16526,16544,16634]) (.node 16859 (.leaf [16645,16646,16709,16736,16781,16784,16820,16826,16828,16829,16850,16858]) (.leaf [16859,16864,16886,16889,16904,16925,16940,16946,16964,16979,16985,16993]))) (.node 17585 (.node 17354 (.leaf [17015,17038,17039,17045,17065,17069,17099,17114,17125,17144,17156,17159]) (.leaf [17354,17359,17381,17390,17435,17444,17509,17510,17516,17519,17539,17549])) (.node 17954 (.leaf [17585,17711,17714,17729,17774,17786,17810,17819,17839,17894,17915,17945]) (.leaf [17954,17959,17984,18005,18014,18044,18059,18080,18101,18110,18146,18343])))) (.node 21664 (.node 19004 (.node 18629 (.leaf [18344,18365,18374,18434,18500,18506,18521,18524,18530,18598,18599,18626]) (.leaf [18629,18644,18674,18703,18809,18839,18859,18866,18869,18884,18929,18959])) (.node 19139 (.leaf [19004,19019,19040,19046,19070,19079,19094,19100,19109,19114,19115,19120]) (.leaf [19139,19169,19181,19190,19214,19250,19259,19264,19265,19271,19295,19304]))) (.node 22264 (.node 21974 (.leaf [21664,21764,21779,21800,21829,21830,21839,21850,21911,21914,21935,21944]) (.leaf [21974,22004,22015,22084,22093,22094,22100,22130,22166,22169,22220,22235])) (.node 22679 (.leaf [22264,22295,22325,22330,22334,22349,22376,22384,22625,22634,22661,22676]) (.leaf [22679,22700,22709,22724,22735,22736,22760,22766,22805,22820,22826,22834]))))))) (.node 31706 (.node 27584 (.node 25595 (.node 23951 (.node 23240 (.leaf [22844,22889,22961,22976,22990,23006,23009,23099,23120,23159,23219,23231]) (.node 23486 (.leaf [23240,23246,23261,23285,23324,23366,23389,23390,23410,23450,23459,23485]) (.leaf [23486,23530,23579,23594,23786,23816,23824,23830,23834,23876,23879,23894]))) (.node 24905 (.node 24374 (.leaf [23951,24020,24044,24109,24215,24224,24230,24251,24275,24311,24364,24371]) (.leaf [24374,24476,24479,24494,24530,24559,24581,24809,24824,24854,24884,24896])) (.node 25235 (.leaf [24905,25009,25016,25031,25046,25100,25105,25109,25130,25136,25190,25214]) (.leaf [25235,25241,25265,25270,25355,25361,25369,25391,25469,25484,25529,25555])))) (.node 26351 (.node 25946 (.leaf [25595,25601,25604,25609,25619,25625,25634,25646,25670,25685,25694,25730]) (.node 26165 (.leaf [25946,25964,25976,26000,26021,26024,26045,26090,26099,26120,26126,26129]) (.leaf [26165,26209,26225,26231,26234,26255,26264,26279,26285,26294,26309,26330]))) (.node 27044 (.node 26639 (.leaf [26351,26396,26420,26426,26450,26456,26495,26500,26546,26555,26624,26636]) (.leaf [26639,26681,26705,26714,26729,26924,26969,26990,26995,27005,27014,27034])) (.node 27284 (.leaf [27044,27050,27059,27086,27089,27104,27116,27119,27164,27221,27244,27251]) (.leaf [27284,27341,27389,27419,27440,27446,27461,27491,27509,27539,27554,27575]))))) (.node 29594 (.node 28289 (.node 27830 (.leaf [27584,27650,27674,27700,27704,27710,27718,27719,27749,27770,27776,27824]) (.node 28169 (.leaf [27830,27869,27875,27881,27884,28070,28076,28079,28109,28124,28144,28154]) (.leaf [28169,28190,28196,28211,28214,28234,28235,28244,28255,28265,28271,28274]))) (.node 29114 (.node 28709 (.leaf [28289,28334,28370,28406,28409,28439,28519,28535,28571,28640,28654,28706]) (.leaf [28709,28736,28766,28769,28814,28820,28844,28859,28865,28874,29069,29110])) (.node 29360 (.leaf [29114,29179,29225,29234,29255,29261,29264,29276,29308,29324,29351,29354]) (.leaf [29360,29369,29390,29396,29426,29441,29444,29470,29489,29560,29561,29590])))) (.node 30326 (.node 29750 (.leaf [29594,29600,29609,29630,29639,29650,29651,29669,29695,29699,29720,29729]) (.node 29936 (.leaf [29750,29759,29774,29810,29819,29839,29840,29846,29848,29864,29894,29924]) (.leaf [29936,29960,29969,29975,29984,29995,30005,30029,30224,30269,30290,30311]))) (.node 30851 (.node 30635 (.leaf [30326,30334,30380,30389,30416,30469,30479,30485,30515,30545,30584,30599]) (.leaf [30635,30641,30644,30649,30659,30665,30671,30680,30754,30785,30800,30809])) (.node 31325 (.leaf [30851,30854,30884,30949,30980,31019,31214,31235,31289,31301,31310,31316]) (.leaf [31325,31334,31349,31370,31379,31406,31421,31454,31496,31574,31618,31700])))))) (.node 36029 (.node 33845 (.node 32614 (.node 31993 (.leaf [31706,31736,31739,31799,31805,31813,31871,31874,31901,31904,31910,31985]) (.node 32369 (.leaf [31993,31994,32000,32006,32030,32060,32066,32081,32084,32135,32171,32174]) (.leaf [32369,32390,32399,32444,32459,32489,32495,32530,32534,32555,32561,32579]))) (.node 33074 (.node 32834 (.leaf [32614,32615,32624,32644,32669,32699,32705,32720,32729,32744,32789,32831]) (.leaf [32834,32864,32876,32885,32891,32906,32999,33035,33041,33044,33056,33059])) (.node 33520 (.leaf [33074,33094,33164,33350,33359,33373,33440,33478,33485,33494,33514,33515]) (.leaf [33520,33560,33569,33619,33620,33643,33656,33686,33701,33761,33814,33824])))) (.node 34724 (.node 34049 (.leaf [33845,33854,33866,33896,33929,33944,33959,33980,33986,34010,34016,34024]) (.node 34319 (.leaf [34049,34064,34091,34094,34100,34115,34154,34175,34211,34229,34289,34310]) (.leaf [34319,34514,34528,34535,34544,34550,34559,34604,34630,34634,34640,34679]))) (.node 35219 (.node 34955 (.leaf [34724,34781,34784,34805,34814,34841,34864,34865,34871,34889,34910,34949]) (.leaf [34955,34979,35009,35020,35021,35039,35114,35126,35165,35174,35195,35201])) (.node 35780 (.leaf [35219,35276,35299,35300,35495,35534,35591,35669,35690,35696,35699,35756]) (.leaf [35780,35795,35801,35804,35840,35845,35936,35969,35990,35995,35996,36020]))))) (.node 38309 (.node 36935 (.node 36296 (.leaf [36029,36035,36080,36086,36089,36104,36155,36164,36176,36194,36206,36229]) (.node 36650 (.leaf [36296,36320,36329,36335,36401,36410,36419,36434,36454,36455,36464,36649]) (.leaf [36650,36656,36749,36779,36785,36794,36815,36854,36869,36911,36914,36928]))) (.node 37769 (.node 37289 (.leaf [36935,36989,37010,37031,37034,37106,37181,37199,37219,37241,37265,37288]) (.leaf [37289,37319,37324,37346,37349,37385,37400,37409,37445,37694,37739,37760])) (.node 38054 (.leaf [37769,37781,37784,37814,37844,37850,37859,37880,37904,37934,37939,37999]) (.leaf [38054,38099,38114,38135,38144,38165,38189,38216,38246,38260,38270,38279])))) (.node 39491 (.node 38924 (.node 38546 (.leaf [38309,38330,38336,38339,38381,38399,38405,38429,38434,38471,38504,38509]) (.leaf [38546,38561,38570,38593,38594,38606,38609,38804,38831,38834,38906,38923])) (.node 39154 (.leaf [38924,38936,38939,38960,38996,38999,39059,39085,39089,39100,39104,39134]) (.leaf [39154,39164,39224,39269,39296,39314,39320,39374,39410,39416,39431,39464]))) (.node 40211 (.node 39929 (.leaf [39491,39509,39554,39560,39569,39599,39785,39794,39824,39839,39884,39904]) (.leaf [39929,39989,39995,40001,40031,40034,40061,40064,40085,40121,40124,40153])) (.node 40574 (.leaf [40211,40226,40289,40324,40370,40385,40394,40400,40409,40424,40484,40499]) (.leaf [40574,40589,40619,40640,40661,40700,40706,40721,40730]))))))))

set_option maxRecDepth 100000 in
private def t31 : Tree :=
  (.node 24491 (.node 12349 (.leaf [2699,2788,4736,4856,6085,6329,7040,7408,7709,8864,10955,11165]) (.leaf [12349,12824,14096,14500,15725,16241,16280,16648,21725,22655,22909,23459])) (.node 34624 (.leaf [24491,24568,26345,27043,27529,28325,30431,30740,31489,32576,32983,33395]) (.leaf [34624,35585,38920,39088])))

set_option maxRecDepth 100000 in
private def t32 : Tree :=
  (.node 33656 (.leaf [4121,5276,5600,9236,11216,13199,16820,18479,21935,23915,27380,28544]) (.leaf [33656,36125]))

set_option maxRecDepth 100000 in
private def t33 : Tree :=
  (.node 18343 (.leaf [2519,4150,4289,6890,8579,10226,10550,11710,13199,15700,17159,17719]) (.node 35504 (.leaf [18343,18479,21940,22760,24410,24985,27080,28534,28544,30550,31010,34319]) (.leaf [35504,36040,36959,40093])))

set_option maxRecDepth 100000 in
private def t34 : Tree :=
  (.leaf [2834,7979,11249,27605,31739,36164])

set_option maxRecDepth 100000 in
private def t35 : Tree :=
  (.node 25273 (.node 11548 (.node 6674 (.node 4184 (.leaf [2338,2360,2690,2804,3119,3575,3614,3911,3989,4094,4124,4169]) (.leaf [4184,4195,4514,4934,4940,5099,5140,5609,5635,6095,6124,6664])) (.node 8384 (.leaf [6674,6830,7046,7166,7258,7706,7754,7910,8144,8189,8195,8249]) (.leaf [8384,8534,8894,9059,9449,10361,10670,10706,11219,11339,11374,11410]))) (.node 15700 (.node 14165 (.leaf [11548,12014,12185,12206,12275,12700,13334,13715,13724,13765,14129,14150]) (.leaf [14165,14516,14579,14758,14831,14920,14969,15299,15374,15509,15583,15659])) (.node 17474 (.leaf [15700,15815,15836,15986,16199,16240,16379,16499,16660,16769,17384,17399]) (.node 21689 (.leaf [17474,17531,17563,17683,17885,17983,18095,18929,19000,19289,21656,21679]) (.leaf [21689,22079,22109,22844,23494,23824,23990,24029,24386,24584,24824,25153]))))) (.node 34184 (.node 30344 (.node 27584 (.leaf [25273,25480,25550,25640,26210,26369,26555,26630,26914,27044,27250,27460]) (.leaf [27584,27719,27779,28346,29135,29324,29564,29756,29759,29939,30005,30311])) (.node 32054 (.leaf [30344,30359,30404,30509,30656,30815,30974,31646,31699,31799,31820,31870]) (.leaf [32054,32170,32414,32489,32525,32564,32744,32999,33059,33164,33539,33820]))) (.node 37948 (.node 36404 (.leaf [34184,34625,34709,34975,35120,35549,35579,35771,35794,35966,36040,36194]) (.leaf [36404,36985,37024,37079,37094,37265,37280,37319,37450,37649,37855,37859])) (.node 39560 (.leaf [37948,38096,38255,38344,38443,38579,38804,38935,39014,39103,39164,39410]) (.node 40739 (.leaf [39560,39584,39884,40070,40295,40415,40495,40559,40619,40649,40664,40709]) (.leaf [40739,40754]))))))

set_option maxRecDepth 100000 in
private def t36 : Tree :=
  (.node 28655 (.node 15725 (.leaf [2864,4649,5135,5504,8039,9029,11174,11249,11609,13154,14909,15230]) (.leaf [15725,18509,18839,19160,21974,23375,23549,24809,26351,27275,27581,27749])) (.node 37844 (.leaf [28655,29984,30245,30416,32069,32390,33680,33776,35495,35924,36329,37184]) (.leaf [37844,40049,40319,40376,40454,40475,40640])))

set_option maxRecDepth 100000 in
private def t37 : Tree :=
  (.node 23285 (.node 10660 (.node 5809 (.leaf [2990,3010,3134,3326,3329,3464,3730,3775,3914,4930,5005,5639]) (.node 7870 (.leaf [5809,5984,6071,6175,6299,6815,6824,6895,6929,7240,7289,7789]) (.leaf [7870,7900,8306,8414,8465,8930,8966,9236,9790,9791,9845,9880]))) (.node 15956 (.node 13529 (.leaf [10660,10948,11008,11084,11444,11683,12043,12118,12583,12640,12764,12808]) (.leaf [13529,13769,14128,14335,14801,14845,14870,14921,14969,15539,15575,15658])) (.node 18521 (.leaf [15956,15959,16829,16889,17111,17375,17654,17684,17774,18088,18130,18454]) (.leaf [18521,18701,18944,18955,21760,21770,21839,22064,22075,22090,22934,23159])))) (.node 29764 (.node 24454 (.leaf [23285,23366,23369,23405,23786,23900,23914,23915,23950,24034,24109,24110]) (.node 26954 (.leaf [24454,24770,24964,25144,25450,25694,25720,25723,26069,26189,26564,26615]) (.leaf [26954,27034,27086,27610,27779,27830,28109,28565,28699,29204,29224,29630]))) (.node 37694 (.node 33476 (.leaf [29764,29849,30254,30980,30989,30994,31000,31214,31844,31874,32699,33389]) (.leaf [33476,33659,34015,34184,34799,34969,35276,36299,36935,37076,37310,37454])) (.node 40564 (.leaf [37694,38834,38969,39035,39089,39224,39326,39476,39494,39839,39950,40240]) (.leaf [40564,40735])))))

set_option maxRecDepth 100000 in
private def t38 : Tree :=
  (.node 24530 (.node 10466 (.node 5593 (.leaf [2531,2944,3041,3491,3854,3905,4055,4070,4565,4940,5171,5585]) (.leaf [5593,6043,6085,6785,7826,8126,8240,8305,8884,9761,10378,10435])) (.node 14500 (.leaf [10466,10949,12190,12395,12610,12755,13196,13475,13625,13721,14135,14411]) (.node 19091 (.leaf [14500,14659,15238,15239,15290,15374,15470,15896,16474,16655,17891,18800]) (.leaf [19091,19105,21731,21800,21881,22258,23171,23365,23486,23893,24209,24235])))) (.node 31663 (.node 27715 (.leaf [24530,24971,25070,25435,25714,25723,26195,26420,26594,26696,27529,27674]) (.leaf [27715,28760,28870,29111,29195,29315,29755,30560,30994,31310,31330,31370])) (.node 33565 (.leaf [31663,31865,31955,31961,32030,32389,32645,32696,32741,32789,33059,33101]) (.node 39380 (.leaf [33565,34090,34556,34840,35195,35293,36175,36680,37108,37759,38435,38920]) (.leaf [39380,39455,40159,40166,40540,40564,40579,40745])))))

set_option maxRecDepth 100000 in
private def t39 : Tree :=
  (.leaf [6674,8975,15245,15814,38015])

set_option maxRecDepth 100000 in
private def t40 : Tree :=
  (.node 23576 (.node 16874 (.leaf [2609,2639,3614,5270,7229,7364,7424,12701,13364,15005,15344,16604]) (.leaf [16874,16994,17630,19139,19199,21716,22016,22241,22391,22811,23156,23564])) (.node 31775 (.leaf [23576,27059,27191,27224,28184,28874,29894,30305,30410,30851,30854,31490]) (.node 38564 (.leaf [31775,31865,32075,32159,32834,33965,33989,35795,35804,36374,37421,38279]) (.leaf [38564]))))

set_option maxRecDepth 100000 in
private def t41 : Tree :=
  (.node 27764 (.node 13250 (.leaf [2795,4199,6389,6755,7751,8564,10289,10694,10991,12530,12779,13199]) (.leaf [13250,15005,15671,17129,18146,18446,18479,23096,23489,25076,25439,25724])) (.node 34811 (.leaf [27764,28370,28520,28544,28826,30026,30236,30845,30851,32009,32039,34259]) (.leaf [34811,35309,35795,36959,37775,39590,40586])))

set_option maxRecDepth 100000 in
private def t42 : Tree :=
  (.node 26299 (.node 14189 (.leaf [2381,2794,4241,4760,5600,5939,7286,9568,11216,11681,12155,14144]) (.leaf [14189,15200,15329,18134,18149,22184,22274,23329,23540,24326,26051,26294])) (.node 32659 (.leaf [26299,26399,26473,28289,28379,31394,31469,31481,31514,32369,32504,32645]) (.node 39914 (.leaf [32659,32726,36029,36074,36110,36134,37969,38309,38414,38444,38894,39179]) (.leaf [39914]))))

set_option maxRecDepth 100000 in
private def t43 : Tree :=
  (.node 25010 (.leaf [2966,6410,7168,9281,9545,11120,12836,14516,15485,17930,22241,24244]) (.leaf [25010,26555,27385,28865,30635,31490,32810,33131,34790,36373,38608]))

set_option maxRecDepth 100000 in
private def t44 : Tree :=
  (.node 22205 (.node 11459 (.node 6340 (.node 3989 (.node 2861 (.node 2638 (.leaf [2339,2345,2365,2405,2420,2429,2441,2495,2525,2594,2630,2636]) (.leaf [2638,2639,2669,2675,2696,2735,2741,2743,2759,2804,2849,2855])) (.node 3134 (.leaf [2861,2906,2921,2929,2951,2960,2990,2999,3080,3089,3104,3131]) (.node 3568 (.leaf [3134,3356,3358,3416,3418,3419,3425,3464,3494,3508,3536,3566]) (.leaf [3568,3574,3620,3626,3731,3739,3746,3794,3824,3845,3854,3919])))) (.node 5231 (.node 4289 (.leaf [3989,4016,4055,4124,4175,4190,4196,4199,4255,4258,4274,4280]) (.node 4895 (.leaf [4289,4574,4586,4610,4619,4640,4649,4670,4694,4715,4739,4814]) (.leaf [4895,4919,4924,4925,4940,4975,4994,5000,5024,5090,5150,5186]))) (.node 5606 (.leaf [5231,5246,5264,5270,5465,5474,5486,5519,5549,5555,5564,5594]) (.node 6059 (.leaf [5606,5635,5729,5735,5774,5795,5810,5840,5981,5983,6005,6044]) (.leaf [6059,6104,6133,6134,6146,6179,6215,6224,6245,6259,6269,6314]))))) (.node 8485 (.node 7334 (.node 6815 (.leaf [6340,6365,6431,6620,6629,6656,6665,6674,6710,6719,6764,6790]) (.node 7078 (.leaf [6815,6830,6839,6890,6913,6920,6929,6958,6971,6989,7001,7004]) (.leaf [7078,7115,7154,7160,7190,7243,7256,7258,7280,7286,7289,7316]))) (.node 7754 (.leaf [7334,7360,7370,7376,7408,7421,7424,7631,7649,7660,7664,7745]) (.node 8233 (.leaf [7754,7805,7814,7820,7871,7874,8068,8075,8081,8114,8126,8144]) (.leaf [8233,8245,8249,8270,8279,8309,8315,8321,8324,8354,8398,8444])))) (.node 10001 (.node 8930 (.leaf [8485,8531,8549,8563,8564,8576,8579,8771,8795,8816,8870,8884]) (.node 9431 (.leaf [8930,8936,9071,9116,9134,9146,9149,9190,9191,9283,9311,9314]) (.leaf [9431,9461,9521,9761,9793,9794,9806,9809,9839,9926,9941,9944]))) (.node 10445 (.leaf [10001,10016,10019,10025,10031,10055,10090,10256,10271,10340,10385,10439]) (.node 11099 (.leaf [10445,10528,10669,10699,10708,10910,10949,11039,11045,11051,11053,11084]) (.leaf [11099,11114,11120,11129,11189,11204,11294,11330,11360,11381,11384,11450])))))) (.node 15635 (.node 13760 (.node 12485 (.node 11929 (.leaf [11459,11486,11549,11576,11578,11591,11609,11615,11624,11666,11699,11909]) (.node 12094 (.leaf [11929,11939,11945,11951,11984,12005,12011,12035,12041,12071,12074,12089]) (.leaf [12094,12191,12200,12205,12209,12230,12236,12326,12365,12404,12434,12446]))) (.node 13064 (.leaf [12485,12506,12524,12535,12569,12575,12590,12634,12650,12674,12746,12755]) (.node 13484 (.leaf [13064,13070,13159,13199,13244,13259,13340,13361,13385,13394,13414,13424]) (.leaf [13484,13528,13529,13601,13649,13669,13694,13715,13724,13745,13751,13754])))) (.node 14801 (.node 14186 (.leaf [13760,13790,13804,13805,13820,13826,13859,14084,14096,14135,14144,14156]) (.node 14570 (.leaf [14186,14210,14225,14264,14285,14293,14351,14374,14399,14420,14450,14569]) (.leaf [14570,14578,14579,14585,14630,14654,14684,14729,14744,14750,14759,14795]))) (.node 15284 (.leaf [14801,14810,14819,14879,14891,14921,14924,15199,15209,15221,15230,15235]) (.node 15494 (.leaf [15284,15290,15296,15320,15328,15329,15335,15365,15388,15418,15463,15464]) (.leaf [15494,15506,15509,15530,15539,15559,15560,15566,15569,15575,15584,15613]))))) (.node 17765 (.node 16784 (.node 16199 (.leaf [15635,15656,15674,15745,15791,15794,15800,15869,15956,15989,16004,16190]) (.node 16549 (.leaf [16199,16289,16319,16325,16355,16364,16394,16454,16459,16490,16499,16541]) (.leaf [16549,16556,16564,16565,16610,16646,16694,16709,16715,16724,16775,16780]))) (.node 17054 (.leaf [16784,16805,16814,16880,16886,16889,16979,16985,16993,16994,17024,17038]) (.node 17441 (.leaf [17054,17099,17104,17120,17129,17159,17345,17354,17368,17384,17426,17429]) (.leaf [17441,17489,17515,17519,17525,17564,17585,17609,17630,17654,17714,17764])))) (.node 18866 (.node 18118 (.leaf [17765,17774,17779,17795,17815,17819,17840,17864,17951,17960,18005,18116]) (.node 18500 (.leaf [18118,18134,18140,18374,18385,18416,18434,18446,18455,18470,18479,18499]) (.leaf [18500,18521,18530,18536,18554,18635,18641,18643,18670,18674,18748,18839]))) (.node 19115 (.leaf [18866,18884,18905,18934,18950,18971,19001,19016,19031,19034,19085,19100]) (.node 21905 (.leaf [19115,19165,19169,19198,19259,19274,19295,21764,21809,21830,21854,21890]) (.leaf [21905,21920,22001,22004,22019,22039,22040,22064,22076,22079,22100,22181]))))))) (.node 30785 (.node 26441 (.node 23950 (.node 22915 (.node 22649 (.leaf [22205,22211,22256,22300,22301,22334,22370,22391,22394,22435,22439,22634]) (.leaf [22649,22664,22724,22729,22736,22750,22754,22769,22790,22826,22874,22889])) (.node 23360 (.leaf [22915,22919,22934,22976,23006,23045,23074,23083,23159,23239,23264,23324]) (.node 23534 (.leaf [23360,23366,23374,23384,23399,23419,23420,23426,23429,23456,23465,23489]) (.leaf [23534,23585,23591,23786,23789,23810,23855,23870,23876,23878,23879,23945])))) (.node 25295 (.node 24224 (.leaf [23950,23954,23969,23975,23983,24026,24071,24086,24119,24146,24200,24209]) (.node 24785 (.leaf [24224,24251,24283,24314,24416,24419,24440,24446,24524,24566,24575,24776]) (.leaf [24785,24821,24881,24899,24905,24980,25025,25034,25049,25235,25243,25271]))) (.node 25505 (.leaf [25295,25304,25316,25340,25349,25355,25370,25385,25405,25429,25439,25483]) (.node 26090 (.leaf [25505,25529,25544,25604,25691,25700,25738,25934,25949,25964,26060,26069]) (.leaf [26090,26096,26099,26186,26210,26234,26264,26294,26330,26345,26375,26390]))))) (.node 28805 (.node 27785 (.node 26720 (.leaf [26441,26450,26504,26519,26549,26590,26594,26615,26666,26669,26684,26714]) (.node 27373 (.leaf [26720,26923,26924,26999,27050,27116,27119,27164,27170,27224,27266,27344]) (.leaf [27373,27380,27386,27509,27521,27545,27581,27584,27703,27704,27719,27764]))) (.node 28333 (.leaf [27785,27815,27830,27839,27881,27884,28079,28100,28109,28214,28289,28325]) (.node 28564 (.leaf [28333,28334,28355,28370,28400,28409,28439,28505,28513,28520,28535,28544]) (.leaf [28564,28565,28586,28601,28610,28640,28708,28730,28736,28739,28745,28759])))) (.node 29815 (.node 29315 (.leaf [28805,28829,28841,29099,29105,29114,29143,29159,29200,29204,29276,29309]) (.node 29570 (.leaf [29315,29321,29345,29351,29405,29420,29435,29444,29470,29525,29555,29561]) (.leaf [29570,29593,29630,29639,29654,29690,29720,29735,29741,29759,29771,29810]))) (.node 30251 (.leaf [29815,29816,29819,29855,29864,29908,29914,29924,30013,30014,30215,30224]) (.node 30554 (.leaf [30251,30254,30314,30334,30335,30344,30389,30410,30419,30430,30431,30524]) (.leaf [30554,30584,30599,30629,30641,30643,30665,30671,30680,30689,30715,30748])))))) (.node 35284 (.node 33431 (.node 32009 (.node 31316 (.leaf [30785,30800,30884,30914,30980,31004,31010,31019,31214,31244,31250,31304]) (.node 31645 (.leaf [31316,31340,31375,31415,31460,31475,31483,31544,31588,31616,31631,31640]) (.leaf [31645,31700,31709,31739,31754,31814,31820,31844,31873,31874,31886,31961]))) (.node 32564 (.leaf [32009,32039,32081,32083,32111,32144,32165,32369,32396,32501,32548,32561]) (.node 32990 (.leaf [32564,32579,32630,32639,32729,32740,32786,32801,32804,32831,32894,32930]) (.leaf [32990,32999,33019,33056,33065,33074,33134,33139,33164,33359,33380,33389])))) (.node 34544 (.node 33761 (.leaf [33431,33449,33476,33494,33545,33554,33568,33569,33590,33614,33626,33629]) (.node 34124 (.leaf [33761,33823,33845,33854,33928,33941,33959,33989,34009,34019,34049,34055]) (.leaf [34124,34130,34199,34214,34256,34259,34280,34310,34319,34511,34514,34535]))) (.node 34706 (.leaf [34544,34550,34586,34604,34619,34624,34631,34646,34649,34670,34676,34679]) (.node 35030 (.leaf [34706,34714,34724,34789,34814,34835,34841,34844,34874,34934,34955,35000]) (.leaf [35030,35045,35075,35099,35105,35128,35165,35195,35218,35240,35270,35276]))))) (.node 38104 (.node 36914 (.node 35795 (.leaf [35284,35306,35309,35504,35524,35585,35591,35630,35639,35696,35756,35765]) (.node 36319 (.leaf [35795,35824,35936,35953,35960,36035,36125,36164,36245,36254,36284,36299]) (.leaf [36319,36344,36350,36410,36416,36425,36449,36659,36689,36740,36824,36869]))) (.node 37280 (.leaf [36914,36919,36926,36935,36950,36959,37010,37019,37124,37181,37265,37279]) (.node 37691 (.leaf [37280,37286,37310,37331,37349,37364,37384,37445,37454,37640,37670,37685]) (.leaf [37691,37694,37739,37760,37784,37810,37814,37826,37844,37895,37976,38006])))) (.node 39791 (.node 38504 (.leaf [38104,38135,38165,38188,38234,38246,38300,38375,38414,38474,38495,38503]) (.node 39305 (.leaf [38504,38519,38549,38606,38846,38939,39056,39095,39104,39215,39269,39290]) (.leaf [39305,39416,39418,39430,39434,39464,39485,39500,39560,39590,39596,39599]))) (.node 40289 (.leaf [39791,39815,39836,39913,39929,39995,40040,40046,40091,40094,40234,40259]) (.node 40586 (.leaf [40289,40310,40325,40415,40424,40454,40484,40526,40535,40541,40564,40565]) (.leaf [40586,40589,40619,40649,40754]))))))))

set_option maxRecDepth 100000 in
private def t45 : Tree :=
  (.node 25964 (.leaf [3455,4750,6074,7610,12149,13484,15401,16199,17639,17684,23414,24299]) (.leaf [25964,29114,30929,32035,34769,36824,37679,38879,39149]))

set_option maxRecDepth 100000 in
private def t46 : Tree :=
  (.node 24245 (.node 13685 (.node 6299 (.node 4151 (.leaf [2666,2735,2804,2989,3124,3464,3539,3703,3794,3865,4079,4124]) (.leaf [4151,4496,4565,4619,4646,4648,4775,4949,4970,4975,5609,6101])) (.node 8435 (.leaf [6299,6625,6929,7145,7220,7244,7385,7631,7660,7754,8159,8249]) (.node 11711 (.leaf [8435,8951,8980,9259,9275,9350,9434,9569,10670,11219,11615,11705]) (.leaf [11711,12044,12275,12515,12815,13094,13259,13334,13361,13364,13394,13529])))) (.node 16691 (.node 15344 (.leaf [13685,13814,14054,14150,14174,14180,14540,14561,14684,14714,14744,15299]) (.leaf [15344,15509,15539,15670,15860,16004,16243,16484,16520,16601,16625,16634])) (.node 18599 (.leaf [16691,16931,17024,17563,17609,17654,18095,18104,18380,18389,18425,18550]) (.node 22061 (.leaf [18599,18695,18800,18959,18965,19136,19139,19196,19295,21679,21746,21779]) (.leaf [22061,22109,22214,22304,22669,23005,23384,23420,23465,23555,23894,24089]))))) (.node 32459 (.node 27761 (.node 26594 (.leaf [24245,24845,25046,25355,25556,25571,26015,26065,26069,26129,26189,26309]) (.leaf [26594,26924,27044,27050,27059,27085,27089,27176,27590,27650,27671,27719])) (.node 29204 (.leaf [27761,27839,28274,28349,28499,28565,28730,28829,28865,28874,29075,29099]) (.node 30554 (.leaf [29204,29234,29360,29369,29594,29654,29689,29774,29885,29891,30245,30359]) (.leaf [30554,30635,30914,31211,31295,31370,31484,31814,31870,31874,31901,32384])))) (.node 35635 (.node 33875 (.leaf [32459,32525,32665,32744,32834,32969,33050,33164,33359,33389,33649,33710]) (.leaf [33875,34010,34015,34154,34214,34250,34526,34555,34601,34679,35165,35279])) (.node 37199 (.leaf [35635,35675,35804,35968,36119,36164,36284,36299,36650,36785,36944,37144]) (.node 39410 (.leaf [37199,37364,37454,37639,37640,37919,38279,38354,38606,38800,39311,39340]) (.leaf [39410,39925,40025,40423,40715]))))))

set_option maxRecDepth 100000 in
private def t47 : Tree :=
  (.node 22795 (.node 13190 (.node 5765 (.leaf [2699,2750,2869,2876,3119,3319,3655,3854,4100,4244,5225,5726]) (.node 8894 (.leaf [5765,5803,6004,6629,7330,7709,7874,7915,8110,8413,8485,8489]) (.leaf [8894,9440,9760,9805,9809,10393,10915,10949,11024,11905,13108,13109]))) (.node 14969 (.leaf [13190,13334,13390,13394,13475,13601,14518,14570,14749,14879,14894,14906]) (.node 17885 (.leaf [14969,15299,15419,15575,15700,16495,16825,17045,17144,17465,17609,17684]) (.leaf [17885,18044,18110,18449,18715,18799,19040,19259,19289,19300,22015,22300])))) (.node 31414 (.node 25055 (.leaf [22795,23150,23329,23414,23995,24050,24185,24209,24253,24415,24455,24580]) (.node 28541 (.leaf [25055,25475,25931,26305,26470,27044,27170,27740,27779,27824,28244,28529]) (.leaf [28541,28805,29099,29321,29533,29725,29924,29939,30265,30844,30929,31249]))) (.node 37315 (.node 34769 (.leaf [31414,31420,31814,32008,32744,33140,33149,33476,33889,34184,34271,34289]) (.leaf [34769,34949,35111,35189,35960,36284,36364,36449,36779,36790,36899,37091])) (.node 39215 (.leaf [37315,37364,37679,37925,38096,38261,38270,38399,38515,38519,38894,39179]) (.leaf [39215,39329,39499,39590,39925,39959,40586])))))

set_option maxRecDepth 100000 in
private def t48 : Tree :=
  (.leaf [4094,5179,8189,12185,15013,16379,17354,22424,30434,35594,37019])

set_option maxRecDepth 100000 in
private def t49 : Tree :=
  (.node 32894 (.node 16889 (.leaf [2504,2690,4844,6164,7289,7706,9785,12494,13814,14240,16364,16694]) (.leaf [16889,17045,17516,18365,21644,22304,26129,26519,28661,30644,31469,31961])) (.node 36911 (.leaf [32894,33359,33554,33944,34271,34544,34925,35195,35834,36029,36416,36686]) (.leaf [36911,38309,38495,38894,39329,39959])))

set_option maxRecDepth 100000 in
private def t50 : Tree :=
  (.leaf [18530,37241])

set_option maxRecDepth 100000 in
private def t51 : Tree :=
  (.node 25070 (.node 12365 (.node 5651 (.leaf [2705,2864,2870,2924,2999,3019,3506,3685,4109,4930,5021,5564]) (.node 9890 (.leaf [5651,5669,5755,6764,7240,7805,8039,8230,8309,8890,9094,9536]) (.leaf [9890,10256,10624,10693,10939,11120,11129,11209,11504,11584,11689,12139]))) (.node 18974 (.node 14989 (.leaf [12365,12649,12808,13364,13490,13859,14180,14285,14335,14570,14735,14966]) (.leaf [14989,14990,15344,15674,16460,16784,16850,17375,18011,18140,18790,18955])) (.node 22160 (.leaf [18974,19139,19190,21671,21740,21760,21971,21989,22004,22100,22130,22136]) (.leaf [22160,22255,22843,22880,22985,23129,23195,23219,23240,23458,24065,24454])))) (.node 33494 (.node 29360 (.leaf [25070,25625,25720,26234,27059,27596,27611,27710,27770,27776,28874,29321]) (.node 31739 (.leaf [29360,29864,30224,30299,30311,30470,30854,30971,31000,31241,31379,31574]) (.leaf [31739,31904,31964,32171,32503,32660,32720,32834,32938,33020,33095,33349]))) (.node 37834 (.node 35621 (.leaf [33494,33569,33686,34175,34519,34700,34835,34871,35009,35135,35174,35204]) (.leaf [35621,35666,35804,36065,36155,36164,36455,36650,36824,37025,37070,37423])) (.node 40610 (.leaf [37834,37949,38008,38209,38279,39319,39425,39461,39910,39958,40025,40240]) (.leaf [40610,40646])))))

set_option maxRecDepth 100000 in
private def t52 : Tree :=
  (.node 24479 (.node 15725 (.leaf [2504,3410,3769,4031,5999,7319,7894,10039,11084,11530,12019,12164]) (.leaf [15725,16309,16949,19250,22061,22331,22423,23294,23501,23831,23905,24329])) (.node 33560 (.leaf [24479,24800,24898,26135,26383,27535,27694,28445,30245,30380,31654,32120]) (.leaf [33560,33776,33899,38465,38516,39050,39506,40370])))

set_option maxRecDepth 100000 in
private def t53 : Tree :=
  (.node 22241 (.leaf [3560,6764,7136,7145,8270,8861,9206,13364,13859,15344,15674,19139]) (.node 39890 (.leaf [22241,23900,26234,27059,28874,29864,31490,32834,33494,35804,38279,39041]) (.leaf [39890,39971,40355])))

set_option maxRecDepth 100000 in
private def t54 : Tree :=
  (.leaf [8240,16496,22109,22430,30359,34805])

set_option maxRecDepth 100000 in
private def t55 : Tree :=
  (.node 23144 (.node 12869 (.leaf [2669,4289,4934,4949,6424,6434,6958,8413,8579,11411,12014,12040]) (.leaf [12869,13094,14069,14309,15014,17159,17840,18389,18476,19304,21689,21779])) (.node 30029 (.leaf [23144,23329,23594,25150,25739,26339,27449,27545,27884,28499,28535,29855]) (.node 36703 (.leaf [30029,31705,31949,32174,32474,33650,34019,34115,34319,35279,35669,36464]) (.leaf [36703,36944,38609]))))

set_option maxRecDepth 100000 in
private def t56 : Tree :=
  (.node 17159 (.leaf [2441,2659,4289,4619,7330,8579,9401,9973,11384,15014,15830,16205]) (.node 28214 (.leaf [17159,17819,17849,19300,19304,22795,22924,23429,24914,25070,25934,27884]) (.leaf [28214,28241,30029,31019,33821,34319,34814,34850,36464,37784,38509,38609])))

set_option maxRecDepth 100000 in
private def t57 : Tree :=
  (.leaf [17045,30419,34016,35504,38831])

set_option maxRecDepth 100000 in
private def t58 : Tree :=
  (.leaf [3980,16694,33554,39320])

set_option maxRecDepth 100000 in
private def t59 : Tree :=
  (.node 16903 (.node 9070 (.leaf [2429,2519,2534,3104,3463,3575,4610,7004,7235,7379,7985,8354]) (.leaf [9070,11248,11360,12859,13424,13640,13850,15950,16319,16385,16631,16709])) (.node 32639 (.leaf [16903,16904,17564,23923,23953,25934,27130,27245,29159,30830,31423,31964]) (.leaf [32639,32951,33974,35204,35951,36160,36269,36824,37190,37439,38921,40490])))

set_option maxRecDepth 100000 in
private def t60 : Tree :=
  (.node 22394 (.node 10091 (.node 6659 (.leaf [2594,2669,3329,3824,4079,4169,4244,4829,5060,5645,5999,6079]) (.leaf [6659,6740,6824,7334,7814,8473,8489,8525,8794,8935,9236,9464])) (.node 14894 (.leaf [10091,10160,10534,10594,11165,11945,12164,12281,12320,13751,14261,14810]) (.node 16979 (.leaf [14894,15296,15629,15641,15730,15860,15950,15959,15995,16361,16600,16714]) (.leaf [16979,17015,17066,17144,17345,17489,17861,19159,21686,21719,21919,22369])))) (.node 33440 (.node 27500 (.leaf [22394,23294,23864,23915,23920,23954,24275,26005,26090,26141,27185,27430]) (.node 30419 (.leaf [27500,27824,28235,28406,28768,29158,29300,29320,29473,29668,29743,30395]) (.leaf [30419,30581,30596,30829,32366,32800,32809,32884,32885,33109,33133,33154]))) (.node 34970 (.leaf [33440,33589,33784,33859,34046,34061,34211,34289,34505,34595,34640,34955]) (.node 36769 (.leaf [34970,35216,35495,35504,35530,35614,35639,35689,35690,35930,36029,36065]) (.leaf [36769,36905,37016,37124,37265,37774,37813,38309,39125,40069])))))

set_option maxRecDepth 100000 in
private def t61 : Tree :=
  (.node 37070 (.leaf [3854,6224,7874,12449,15749,16474,22334,28363,30389,33145,34559,35546]) (.leaf [37070,40700]))

set_option maxRecDepth 100000 in
private def t62 : Tree :=
  (.leaf [2426,28106,31256,32411,34925,36041,38390,39574])

set_option maxRecDepth 100000 in
private def t63 : Tree :=
  (.node 16460 (.leaf [4589,5594,7235,8945,9170,9875,9941,10010,10355,10439,10625,11189]) (.leaf [16460,16631,22019,24524,25340,30314]))

set_option maxRecDepth 100000 in
private def t64 : Tree :=
  (.node 22925 (.node 11504 (.node 4280 (.leaf [2339,2504,2750,2878,3326,3494,3619,3626,3649,3761,3824,4244]) (.node 7319 (.leaf [4280,4288,4649,4940,4946,5111,5134,5165,5669,5990,6013,6989]) (.leaf [7319,7745,7784,7993,8489,8576,8969,9101,9230,9925,10226,10259]))) (.node 15734 (.node 14069 (.leaf [11504,11569,11609,12656,13064,13154,13229,13235,13259,13360,13424,13529]) (.leaf [14069,14810,14885,14894,15010,15320,15335,15374,15415,15506,15529,15704])) (.node 17645 (.leaf [15734,16289,16495,16564,16610,16775,16949,17024,17059,17144,17480,17564]) (.leaf [17645,17654,18434,18464,18476,18509,19049,19094,19265,21770,21899,22805])))) (.node 31244 (.node 27253 (.node 24779 (.leaf [22925,22934,22979,23129,23219,23294,23591,23885,24200,24284,24290,24410]) (.leaf [24779,25108,25109,25264,25405,25529,25934,26069,26261,26339,26561,26924])) (.node 28864 (.leaf [27253,27350,27824,28079,28160,28288,28439,28454,28535,28769,28783,28829]) (.leaf [28864,29159,29204,29231,29860,30268,30386,30566,30641,30725,30763,30794]))) (.node 35924 (.node 33650 (.leaf [31244,31541,31588,31844,31889,31904,31979,32165,32474,32801,32830,32831]) (.leaf [33650,33779,34115,34289,34535,34580,34685,34844,35174,35249,35294,35774])) (.node 37309 (.leaf [35924,36170,36269,36299,36410,36649,36665,36824,36869,36929,36950,37184]) (.leaf [37309,37439,37451,37454,38264,38309,38464,39134,40460])))))

set_option maxRecDepth 100000 in
private def t65 : Tree :=
  (.leaf [22438])

set_option maxRecDepth 100000 in
private def t66 : Tree :=
  (.node 17485 (.node 8579 (.leaf [2339,2459,2804,3485,3649,4289,6269,6764,6890,6989,7064,7754]) (.leaf [8579,9224,9851,9884,11009,12035,12539,14639,14819,14848,15674,16289])) (.node 25079 (.leaf [17485,17489,17644,17969,19130,22439,23834,24086,24140,24155,24164,24860]) (.node 34934 (.leaf [25079,26279,26714,27614,28520,29279,30524,30584,32444,32579,33029,34514]) (.leaf [34934,35639,35965,36199,36689,36776,37124,38495,39035,39476,39505,40325]))))

set_option maxRecDepth 100000 in
private def t67 : Tree :=
  (.node 26135 (.node 16694 (.leaf [4475,4814,5519,8279,8893,11276,11939,12193,12520,14261,14429,15493]) (.leaf [16694,16724,18344,18949,19004,21754,22064,23174,24229,24400,25063,25439])) (.node 35264 (.leaf [26135,26474,26519,27500,28124,30254,30340,30664,31964,33554,33614,35204]) (.leaf [35264,35870,36824,36854,37429,38419,38593,40243,40619,40649,40709])))

set_option maxRecDepth 100000 in
private def t68 : Tree :=
  (.node 11434 (.leaf [2690,2804,3814,4184,4724,4889,5501,8444,8534,11014,11249,11254]) (.node 30674 (.leaf [11434,11924,12154,12799,17054,17069,21749,21965,22739,23129,27854,30566]) (.leaf [30674,33049,34304,34559,34580])))

set_option maxRecDepth 100000 in
private def t69 : Tree :=
  (.leaf [19250,38516,38923])

set_option maxRecDepth 100000 in
private def t70 : Tree :=
  (.leaf [5930,27050,30689,31841,32000,34649,36290,40085])

set_option maxRecDepth 100000 in
private def t71 : Tree :=
  (.leaf [13196])

set_option maxRecDepth 100000 in
private def t72 : Tree :=
  (.node 28685 (.leaf [4289,6794,10624,12604,14900,15343,16691,17795,18776,23471,27551,27718]) (.node 39425 (.leaf [28685,29981,30896,32105,33686,34145,34745,37030,37645,37751,37945,39260]) (.leaf [39425,39926,40445])))

set_option maxRecDepth 100000 in
private def t73 : Tree :=
  (.leaf [23480,39464,40484])

set_option maxRecDepth 100000 in
private def t74 : Tree :=
  (.node 33479 (.leaf [4925,5249,6719,10960,12644,15584,19271,21929,25289,26560,30005,31259]) (.leaf [33479,34934,36689]))

set_option maxRecDepth 100000 in
private def t75 : Tree :=
  (.leaf [4904,21674])

set_option maxRecDepth 100000 in
private def t76 : Tree :=
  (.node 18835 (.node 8369 (.node 5570 (.node 3670 (.leaf [2330,2339,2384,2531,2740,2860,3029,3089,3349,3460,3514,3589]) (.leaf [3670,3943,3944,4030,4289,4721,4768,4850,4970,5144,5240,5495])) (.node 6986 (.leaf [5570,5630,5759,5765,5999,6079,6101,6200,6329,6409,6410,6716]) (.leaf [6986,6989,7145,7294,7745,7820,7889,7903,7970,8270,8324,8344]))) (.node 13394 (.node 11546 (.leaf [8369,8510,8579,9208,9523,9538,9835,9955,10250,10360,10555,11156]) (.leaf [11546,12026,12164,12184,12200,12266,12590,12599,12824,12836,13064,13229])) (.node 16739 (.leaf [13394,13685,14186,14429,14494,14503,15014,15779,15979,16289,16691,16694]) (.leaf [16739,17159,17384,17600,17609,17651,17681,18014,18434,18539,18574,18664])))) (.node 31511 (.node 24329 (.node 22405 (.leaf [18835,19033,19094,19160,19243,19256,21643,21686,21880,22000,22084,22349]) (.leaf [22405,22730,22810,23050,23174,23294,23374,23390,23420,23459,23923,24079])) (.node 29099 (.leaf [24329,24403,25364,25649,26276,26390,26519,26713,27884,28198,28439,28769]) (.leaf [29099,29195,29405,29420,29531,29564,29915,30029,30334,30479,31241,31333]))) (.node 36989 (.node 35534 (.leaf [31511,31834,31964,32399,32435,32579,33554,33704,34319,34835,35000,35204]) (.leaf [35534,35549,35789,35879,36101,36125,36439,36448,36461,36775,36791,36824])) (.node 38260 (.leaf [36989,37079,37105,37244,37270,37429,37435,37765,37930,38095,38144,38189]) (.node 40544 (.leaf [38260,38420,38501,38590,38600,38831,38969,39493,39494,39838,40165,40286]) (.leaf [40544]))))))

set_option maxRecDepth 100000 in
private def t77 : Tree :=
  (.leaf [17519,18056,19085,22175,28325,29674,30425,36254,37349,38186])

set_option maxRecDepth 100000 in
private def t78 : Tree :=
  (.node 26090 (.node 8069 (.leaf [2624,2744,2879,3065,3089,3830,3890,4094,4184,7394,7634,7796]) (.leaf [8069,8189,8324,8534,12200,13259,13751,16985,17975,18470,23255,24410])) (.node 38939 (.leaf [26090,26531,26924,27515,29525,30311,33635,34280,34640,35585,36950,38111]) (.leaf [38939,39104,39269,39599,39929,40094,40424,40589])))

set_option maxRecDepth 100000 in
private def t79 : Tree :=
  (.node 21641 (.node 11936 (.node 7814 (.node 4234 (.leaf [2464,2915,2990,3026,3086,3334,3455,3524,3824,3928,4019,4124]) (.leaf [4234,4805,4825,4904,5465,5650,5969,5999,7120,7214,7243,7408])) (.node 9296 (.leaf [7814,7865,7991,8110,8114,8194,8204,8224,8249,8554,8893,9178]) (.leaf [9296,9829,10534,10679,10714,11000,11029,11170,11215,11249,11488,11570]))) (.node 16309 (.node 13475 (.leaf [11936,11954,12071,12104,12164,12404,12734,12800,13055,13154,13180,13394]) (.leaf [13475,13550,13565,13795,13834,14261,14290,14659,14759,15746,15794,16199])) (.node 17675 (.leaf [16309,16394,16409,16444,16850,16900,16940,17120,17456,17470,17549,17600]) (.leaf [17675,17780,18095,18424,18464,18614,18635,18715,18770,18784,18793,18880])))) (.node 31009 (.node 26548 (.node 24245 (.leaf [21641,21674,21754,22003,22766,22826,22909,23294,23794,23923,24074,24161]) (.leaf [24245,24329,24809,24935,25033,25063,25393,25466,25616,25634,26099,26344])) (.node 29069 (.leaf [26548,26684,27299,27500,27580,27710,27776,27875,28265,28436,28454,28738]) (.leaf [29069,29111,29203,29426,29608,29684,30649,30664,30680,30829,30835,30910]))) (.node 35795 (.node 33724 (.leaf [31009,31700,31916,32035,32065,32158,32504,32555,32564,32854,32954,32984]) (.leaf [33724,33881,33896,34144,34175,34256,34514,34925,34954,34963,35255,35284])) (.node 39095 (.leaf [35795,36295,36929,37229,37361,37676,38270,38306,38846,38914,38939,38975]) (.node 39913 (.leaf [39095,39104,39125,39131,39154,39230,39269,39386,39415,39434,39599,39866]) (.leaf [39913,39925,39929,39980,40094,40255,40424,40564,40589]))))))

set_option maxRecDepth 100000 in
private def t80 : Tree :=
  (.node 23099 (.leaf [4079,4123,4279,13364,15344,16240,17810,17960,18470,18635,18806,19139]) (.node 36956 (.leaf [23099,27059,27250,28700,28874,29645,30716,30854,31706,32834,34975,35804]) (.leaf [36956,37781,38081,38279])))

set_option maxRecDepth 100000 in
private def t81 : Tree :=
  (.node 25571 (.node 13319 (.leaf [3110,3341,3791,4946,6299,6761,7385,8381,8960,9095,11705,12764]) (.leaf [13319,13529,13814,13856,15005,15335,16820,16931,18959,19124,21770,22076])) (.node 31559 (.leaf [25571,26069,26129,26225,26231,26954,28784,29774,30026,30311,30335,31346]) (.node 36170 (.leaf [31559,31574,31841,32699,32831,33359,33485,33656,34970,35009,35084,35141]) (.leaf [36170,36290,36794,37919,37940,38249]))))

set_option maxRecDepth 100000 in
private def t82 : Tree :=
  (.leaf [4649,11609])

set_option maxRecDepth 100000 in
private def t83 : Tree :=
  (.node 28409 (.node 15914 (.node 8225 (.leaf [2870,3089,3359,4025,4925,5249,5756,6095,6200,6884,7325,8066]) (.leaf [8225,8231,8324,9898,11579,12206,12416,12644,14263,14399,14759,15373])) (.node 21929 (.leaf [15914,16199,16814,16850,17024,17789,17804,18344,18374,18614,19115,19271]) (.leaf [21929,22765,23165,23249,23576,25289,25469,26504,26684,27524,28124,28199]))) (.node 38894 (.node 34934 (.leaf [28409,29684,30005,31259,31919,32075,32564,33629,33881,34063,34139,34694]) (.leaf [34934,35219,35264,35864,36689,36854,36914,37154,37724,37754,38225,38246])) (.node 40484 (.leaf [38894,39074,39179,39410,39419,39464,39914,40004,40226,40229,40379,40421]) (.leaf [40484,40580]))))

set_option maxRecDepth 100000 in
private def t84 : Tree :=
  (.node 25978 (.node 8549 (.leaf [2429,2473,3104,3440,4274,4769,5104,5585,6266,6290,7004,7655]) (.node 15500 (.leaf [8549,10274,10361,11186,11684,13751,13805,13826,14729,14990,15373,15491]) (.leaf [15500,15575,16319,17099,17540,21920,22430,22679,24560,25153,25514,25550]))) (.node 32639 (.leaf [25978,26090,26210,26375,26669,26696,29996,30005,30350,30485,30644,30896]) (.node 36935 (.leaf [32639,32645,33161,33800,33935,34199,34544,34685,34745,34946,36761,36770]) (.leaf [36935,36950,39059,39134,39314,39509,39824,40034,40394,40565,40574]))))

set_option maxRecDepth 100000 in
private def t85 : Tree :=
  (.node 26066 (.node 16724 (.leaf [2426,3374,5144,5255,5810,6914,8279,8405,9239,12671,15974,16280]) (.leaf [16724,16826,17953,18044,18530,18664,18686,18853,19078,19258,21994,23924])) (.node 38399 (.leaf [26066,26996,27434,28079,28244,28640,30799,30881,32795,34094,36160,37241]) (.leaf [38399])))

set_option maxRecDepth 100000 in
private def t86 : Tree :=
  (.leaf [5561,11695,12853,21995,26465])

set_option maxRecDepth 100000 in
private def t87 : Tree :=
  (.node 16774 (.node 11404 (.leaf [2474,2789,2804,5729,6625,6794,7094,7724,7754,9809,10949,10954]) (.leaf [11404,12199,13090,13109,13220,13484,14099,14849,15449,15509,15899,16334])) (.node 28529 (.leaf [16774,17639,18119,18449,18644,23159,24209,25964,26354,26729,28364,28409]) (.node 36164 (.leaf [28529,29114,29699,29818,30010,31874,32399,32669,33044,33955,35969,36014]) (.leaf [36164,36356,37289,37424,38384,38465,38923,40580]))))

set_option maxRecDepth 100000 in
private def t88 : Tree :=
  (.leaf [7124,14189,18830,26399,32504,38605])

set_option maxRecDepth 100000 in
private def t89 : Tree :=
  (.leaf [3329,6824,6994,15959,18010,18643,27539,34064,40660])

set_option maxRecDepth 100000 in
private def t90 : Tree :=
  (.leaf [13589,27089,27506,29489,34040])

set_option maxRecDepth 100000 in
private def t91 : Tree :=
  (.leaf [4079,8159,9215,14419,16484,31348,38104])

set_option maxRecDepth 100000 in
private def t92 : Tree :=
  (.leaf [10301,25520,28849])

set_option maxRecDepth 100000 in
private def t93 : Tree :=
  (.leaf [35261,36845,39050])

set_option maxRecDepth 100000 in
private def t94 : Tree :=
  (.node 19196 (.node 9470 (.node 5584 (.node 3919 (.leaf [2504,2639,2794,2830,3005,3020,3134,3374,3416,3464,3494,3629]) (.leaf [3919,4190,4264,4289,4739,4775,4814,4835,4949,5105,5180,5279])) (.node 7154 (.leaf [5584,5609,5758,5774,6005,6050,6065,6079,6170,6434,6764,6929]) (.leaf [7154,7259,7319,7424,7729,7820,7990,8366,8414,8465,8579,8810]))) (.node 12815 (.node 11624 (.leaf [9470,9791,9925,10183,10300,10364,10514,10534,10724,11036,11084,11219]) (.leaf [11624,11710,11711,11939,11996,12146,12275,12371,12401,12440,12493,12704])) (.node 15014 (.leaf [12815,12869,13183,13199,13364,13481,13513,13694,14045,14255,14735,14989]) (.node 17159 (.leaf [15014,15344,15674,16004,16385,16619,16664,16694,16829,16948,16994,17020]) (.leaf [17159,17489,17629,17720,17794,18109,18340,18344,18475,18479,18739,18761]))))) (.node 32665 (.node 25739 (.node 23264 (.leaf [19196,19304,21656,21779,21904,21944,21970,22109,22345,22664,23095,23125]) (.leaf [23264,23549,23594,24044,24110,24379,24479,24584,24985,25100,25558,25559])) (.node 28166 (.leaf [25739,25955,26234,26285,26555,27005,27059,27199,27224,27554,27679,27884]) (.node 30359 (.leaf [28166,28375,28544,28595,28820,28874,29390,29534,29885,30025,30029,30221]) (.leaf [30359,30550,30554,30755,31280,31349,31469,31919,31984,32009,32069,32174])))) (.node 36325 (.node 34319 (.leaf [32665,32795,32834,32951,33070,33350,33494,33659,33989,34055,34154,34183]) (.leaf [34319,34639,34955,34979,35264,35309,35639,35665,35750,35944,35999,36029])) (.node 38309 (.leaf [36325,36329,36464,36749,36794,36854,36959,37124,37190,37408,37685,37909]) (.node 39823 (.leaf [38309,38390,38569,38609,38834,38939,39005,39175,39224,39244,39269,39574]) (.leaf [39823,39929,40069,40708]))))))

set_option maxRecDepth 100000 in
private def t95 : Tree :=
  (.node 15499 (.leaf [4199,4784,5105,5801,6146,6401,8135,8564,9770,9941,11714,11905]) (.node 25565 (.leaf [15499,15800,16451,16495,16993,17129,18664,18838,22370,22769,23570,25340]) (.leaf [25565,26305,27619,30689,30965,34649,36824,38471,39838])))

set_option maxRecDepth 100000 in
private def t96 : Tree :=
  (.node 16199 (.leaf [2669,3335,4070,6305,7649,8114,9959,10124,11414,14675,14744,14840]) (.node 30560 (.leaf [16199,18140,18971,24284,25139,25274,26195,26594,27095,29366,29696,29855]) (.leaf [30560,31739,32171,32564,35966,36164,36455,36791,37280,40295])))

set_option maxRecDepth 100000 in
private def t97 : Tree :=
  (.leaf [6164,6320,13751,22304,26090,26921])

set_option maxRecDepth 100000 in
private def t98 : Tree :=
  (.node 24251 (.node 7781 (.leaf [2336,2474,2804,2834,3134,4289,4616,5275,6175,6764,7094,7754]) (.node 14845 (.leaf [7781,8245,8414,8579,8770,9899,11045,11054,11909,12590,13555,13859]) (.leaf [14845,14849,15509,15674,16334,16694,16829,18049,18344,18974,22180,22970]))) (.node 31750 (.leaf [24251,24254,24493,25240,25361,26234,26564,26729,29699,29864,30025,31369]) (.node 39130 (.leaf [31750,32669,32699,33070,33164,33494,33659,35665,36170,37033,37639,37774]) (.leaf [39130]))))

set_option maxRecDepth 100000 in
private def t99 : Tree :=
  (.node 36989 (.leaf [6629,9959,14405,14714,15569,19199,25274,29594,29894,31406,35534,35990]) (.leaf [36989,39455]))

set_option maxRecDepth 100000 in
private def t100 : Tree :=
  (.node 24119 (.node 11384 (.leaf [3089,3584,4574,4619,4784,5834,6179,6674,7169,8324,9794,11294]) (.leaf [11384,12524,13229,14069,14144,15659,16400,16649,19094,22139,22394,22769])) (.node 32981 (.leaf [24119,24899,24914,26294,26339,27584,28769,30419,30689,31334,32369,32474]) (.leaf [32981,33464,34649,34889,35504,35789,36749,38189,38969,39494,40334,40544])))

set_option maxRecDepth 100000 in
private def t101 : Tree :=
  (.node 37340 (.leaf [4685,5180,5186,10301,10625,16895,18949,19120,21890,22295,25520,26675]) (.leaf [37340]))

set_option maxRecDepth 100000 in
private def t102 : Tree :=
  (.node 24395 (.node 13736 (.leaf [2915,4229,6131,7279,7991,8459,8966,10196,10295,10940,11030,13364]) (.leaf [13736,14216,15344,15605,16220,17893,18050,19139,19303,23126,24206,24221])) (.node 35125 (.leaf [24395,24770,26165,27059,27836,28159,28874,30740,32834,33371,34205,34544]) (.leaf [35125,35804,37670,38279,38426,39260,39926])))

set_option maxRecDepth 100000 in
private def t103 : Tree :=
  (.node 24559 (.leaf [4031,4070,4565,7040,8156,11291,13174,14426,15988,16241,22841,23569]) (.node 37099 (.leaf [24559,26510,26921,26966,29105,29350,31241,31790,32780,32974,34721,34835]) (.leaf [37099,37730,39155,39881])))

set_option maxRecDepth 100000 in
private def t104 : Tree :=
  (.leaf [7955,9434,13685,29531,29729])

set_option maxRecDepth 100000 in
private def t105 : Tree :=
  (.leaf [3329,28870,32503,38470])

set_option maxRecDepth 100000 in
private def t106 : Tree :=
  (.leaf [2951,4480,13600,14084,18059,26264,28334,31840,36104,38429,40655,40736])

set_option maxRecDepth 100000 in
private def t107 : Tree :=
  (.leaf [6059,9874,12119,22093,23324,30884])

set_option maxRecDepth 100000 in
private def t108 : Tree :=
  (.leaf [17354,35594,37019])

set_option maxRecDepth 100000 in
private def t109 : Tree :=
  (.leaf [7415])

set_option maxRecDepth 100000 in
private def t110 : Tree :=
  (.node 13475 (.leaf [2369,3419,4099,5254,5936,6710,7699,8059,10039,10916,11668,12560]) (.node 29810 (.leaf [13475,15581,16280,18101,18881,18949,22265,25301,26945,27859,28265,29111]) (.leaf [29810,30334,31421,31894,32576,34789,35876,36080,37235,39244,40661,40700])))

set_option maxRecDepth 100000 in
private def t111 : Tree :=
  (.leaf [12523,24394])

set_option maxRecDepth 100000 in
private def t112 : Tree :=
  (.leaf [22766,30680])

set_option maxRecDepth 100000 in
private def t113 : Tree :=
  (.node 33980 (.node 17450 (.leaf [2801,2960,3319,3979,5765,8081,9148,9566,10468,11953,14510,15364]) (.leaf [17450,17474,18140,19159,24080,25099,25315,27221,30356,30404,30715,32743])) (.node 40136 (.leaf [33980,35494,35579,36755,36979,37094,37858,38441,38939,39269,39365,39929]) (.leaf [40136])))

set_option maxRecDepth 100000 in
private def t114 : Tree :=
  (.leaf [2990,4145,8471,10451,14411,22331,24440,26420,30380,34844,40316,40445])

set_option maxRecDepth 100000 in
private def t115 : Tree :=
  (.leaf [4945,6254,12509,17060,22349,26068,30479,34301,35534,36989,40120])

set_option maxRecDepth 100000 in
private def t116 : Tree :=
  (.leaf [4571,13229,19094,28769])

set_option maxRecDepth 100000 in
private def t117 : Tree :=
  (.node 24209 (.node 14494 (.node 6959 (.node 4034 (.leaf [2330,2360,2369,2429,2861,2953,2999,3029,3464,3509,3958,4010]) (.leaf [4034,4105,4108,4166,4184,5020,5729,5923,6011,6335,6925,6929])) (.node 9094 (.leaf [6959,6986,7004,7049,7250,7784,7946,8201,8225,8309,8369,8534]) (.node 12415 (.leaf [9094,9214,9809,10540,10585,10949,11320,11410,11459,11950,12065,12325]) (.leaf [12415,12725,12853,13085,13093,13135,13319,13364,13640,14230,14354,14414])))) (.node 16661 (.node 15580 (.leaf [14494,14540,14675,14680,14741,14789,14840,15011,15229,15295,15344,15493]) (.leaf [15580,15635,15734,15860,15970,16004,16225,16229,16244,16325,16466,16660])) (.node 18374 (.leaf [16661,16714,16739,16784,16954,17420,17473,17555,17774,17810,18086,18335]) (.node 21919 (.leaf [18374,18506,18620,18785,18809,18835,18860,19124,19130,19139,19279,21854]) (.leaf [21919,22001,22843,22889,22918,23159,23375,23410,23504,23569,23584,24155]))))) (.node 32666 (.node 27115 (.node 25565 (.leaf [24209,24238,24311,24440,24559,24790,24965,25105,25130,25340,25375,25436]) (.leaf [25565,25630,25631,26066,26185,26395,26429,26585,26699,26920,26954,27059])) (.node 28700 (.leaf [27115,27215,27325,27460,27554,27605,27851,27875,28109,28124,28340,28409]) (.node 30253 (.leaf [28700,28709,28784,28874,29090,29261,29366,29398,29441,29579,29683,30215]) (.leaf [30253,30355,30745,30955,31304,31324,31333,31739,31874,32129,32470,32654])))) (.node 38276 (.node 34255 (.leaf [32666,32699,32710,32834,32890,32974,33109,33125,33569,33610,33779,34154]) (.node 36253 (.leaf [34255,34295,34585,34874,34945,35113,35185,35219,35800,35938,36086,36164]) (.leaf [36253,36359,36415,36659,36785,36851,36914,37175,37256,37318,37436,37774]))) (.node 39299 (.leaf [38276,38279,38330,38474,38599,38804,38939,38999,39014,39104,39164,39269]) (.node 40214 (.leaf [39299,39329,39389,39554,39599,39794,39884,39929,39959,39989,40154,40165]) (.leaf [40214,40289,40409,40499]))))))

set_option maxRecDepth 100000 in
private def t118 : Tree :=
  (.leaf [25393,28693,31993])

set_option maxRecDepth 100000 in
private def t119 : Tree :=
  (.leaf [9131,23780,28654])

set_option maxRecDepth 100000 in
private def t120 : Tree :=
  (.node 25064 (.node 9230 (.leaf [3416,4289,4754,5144,5504,5930,6044,6224,7124,8270,8405,8579]) (.node 16721 (.leaf [9230,10985,11174,11654,11975,12089,12449,12599,12740,13259,15785,16559]) (.leaf [16721,17714,18776,19049,21974,22334,22754,22979,23399,23894,24131,24494]))) (.node 31004 (.leaf [25064,25364,25454,26555,26924,28079,28685,28829,29195,30389,30599,30794]) (.node 39956 (.leaf [31004,31229,31505,34604,34724,34919,35300,35774,36764,36950,37739,38264]) (.leaf [39956]))))

set_option maxRecDepth 100000 in
private def t121 : Tree :=
  (.leaf [2965,12485,22955])

set_option maxRecDepth 100000 in
private def t122 : Tree :=
  (.node 23339 (.node 7859 (.leaf [3605,3614,3794,3929,3944,5174,6050,6089,6386,6629,7226,7229]) (.node 15719 (.leaf [7859,7889,8114,9209,11195,12116,12179,12440,13265,13760,13844,15569]) (.leaf [15719,16394,16730,16859,17630,18044,18461,21671,21809,22018,22169,22244]))) (.node 28244 (.leaf [23339,23480,23825,23894,23909,24551,25061,26051,26144,27179,27551,28124]) (.node 33884 (.leaf [28244,28445,28856,29834,29846,30386,30974,31379,31499,32954,33449,33641]) (.leaf [33884,34145,34709,35999,36044,36328,37649,38399,38443]))))

set_option maxRecDepth 100000 in
private def t123 : Tree :=
  (.leaf [10700])

set_option maxRecDepth 100000 in
private def t124 : Tree :=
  (.node 12824 (.node 7363 (.leaf [2336,2665,3040,3790,3890,4019,4894,4949,5726,6329,6394,6823]) (.leaf [7363,7796,8053,8203,8204,9536,10114,10919,11084,12044,12080,12724])) (.node 24089 (.leaf [12824,14411,15230,16409,18476,19076,21779,23045,23150,23420,23459,24065]) (.leaf [24089,24119,24479,26420,28535,28835,30673,32786,35021,36245,36934,37880])))

set_option maxRecDepth 100000 in
private def t125 : Tree :=
  (.node 14173 (.leaf [2594,2804,5105,7145,7754,7775,8563,9553,9560,11075,12500,12688]) (.node 31648 (.leaf [14173,14375,15509,15731,16483,16616,16640,17770,18020,22160,26383,26495]) (.leaf [31648,32983,35105,36118,36943,37190])))

set_option maxRecDepth 100000 in
private def t126 : Tree :=
  (.leaf [11194,23330])

set_option maxRecDepth 100000 in
private def t127 : Tree :=
  (.node 22919 (.leaf [4019,5084,5935,6254,8204,9284,12239,12509,17519,17849,22229,22349]) (.leaf [22919,24490,25019,30479,31409,31754,35534,35999,36254,36989,37349]))

set_option maxRecDepth 100000 in
private def t128 : Tree :=
  (.leaf [15910,27085,36460])

set_option maxRecDepth 100000 in
private def t129 : Tree :=
  (.leaf [2945,8051,25385,38924,38984,39239,39869])

set_option maxRecDepth 100000 in
private def t130 : Tree :=
  (.leaf [5969,12104,24374])

set_option maxRecDepth 100000 in
private def t131 : Tree :=
  (.node 37124 (.leaf [2369,6269,7049,10684,11600,12539,17435,17489,22439,25526,30524,35639]) (.leaf [37124]))

set_option maxRecDepth 100000 in
private def t132 : Tree :=
  (.leaf [34294,36200])

set_option maxRecDepth 100000 in
private def t133 : Tree :=
  (.leaf [7130])

set_option maxRecDepth 100000 in
private def t134 : Tree :=
  (.leaf [9395])

set_option maxRecDepth 100000 in
private def t135 : Tree :=
  (.node 24296 (.node 11591 (.leaf [2600,2804,3929,4715,4813,5270,5464,6245,7744,7754,8360,8441]) (.leaf [11591,12071,12140,12506,13438,14735,15509,16240,16399,16900,22769,24125])) (.node 31999 (.leaf [24296,25271,26426,26428,26585,27250,27580,28699,29651,29975,30689,31010]) (.leaf [31999,33521,34649,34931,34975,35308,36454,36680,36949])))

set_option maxRecDepth 100000 in
private def t136 : Tree :=
  (.leaf [31874,36794])

set_option maxRecDepth 100000 in
private def t137 : Tree :=
  (.leaf [4649,6299,11609,12425,18005,19001,38336])

set_option maxRecDepth 100000 in
private def t138 : Tree :=
  (.leaf [3044,8399])

set_option maxRecDepth 100000 in
private def t139 : Tree :=
  (.node 24070 (.leaf [2705,3530,4930,6088,7160,7405,10955,10961,11330,12770,14335,17435]) (.leaf [24070,24821,25145,29845,32360,32405,36365]))

set_option maxRecDepth 100000 in
private def t140 : Tree :=
  (.leaf [12019])

set_option maxRecDepth 100000 in
private def t141 : Tree :=
  (.leaf [8279,10390,13219,13394,16724,24163,24950,31511,33614,36125,36659])

set_option maxRecDepth 100000 in
private def t142 : Tree :=
  (.leaf [17540,25399,28370,37406])

set_option maxRecDepth 100000 in
private def t143 : Tree :=
  (.node 26264 (.node 14585 (.leaf [2510,2749,3089,3686,3913,4019,8324,9281,9305,12110,14084,14099]) (.node 18625 (.leaf [14585,16715,16814,17060,17140,17489,17519,17555,17684,17729,18119,18374]) (.leaf [18625,21821,21914,21944,22090,22304,22439,22709,23159,23414,24110,25010]))) (.node 32864 (.node 30659 (.leaf [26264,26354,26720,27040,27341,28169,28334,28364,28409,29419,30386,30524]) (.leaf [30659,30845,30929,30959,31280,31334,31349,31610,31874,31990,32399,32650])) (.node 35639 (.leaf [32864,32885,33611,33620,33629,34634,34769,34784,34889,34979,35125,35219]) (.leaf [35639,36695,36749,36794,36914,37124,37349,37679,37769,40240]))))

set_option maxRecDepth 100000 in
private def t144 : Tree :=
  (.leaf [13064,18434,28439,32983,34624,36869])

set_option maxRecDepth 100000 in
private def t145 : Tree :=
  (.leaf [4730,11621,21760])

set_option maxRecDepth 100000 in
private def t146 : Tree :=
  (.leaf [23915])

set_option maxRecDepth 100000 in
private def t147 : Tree :=
  (.leaf [12200,24416])

set_option maxRecDepth 100000 in
private def t148 : Tree :=
  (.leaf [14215,24904,25735,30925])

set_option maxRecDepth 100000 in
private def t149 : Tree :=
  (.leaf [30809,30965,35699,38144])

set_option maxRecDepth 100000 in
private def t150 : Tree :=
  (.leaf [3914,37075,37165,37750,38005,38215,39590,39980])

set_option maxRecDepth 100000 in
private def t151 : Tree :=
  (.leaf [18793])

set_option maxRecDepth 100000 in
private def t152 : Tree :=
  (.leaf [38849,39044,39254,39479,39899])

set_option maxRecDepth 100000 in
private def t153 : Tree :=
  (.leaf [13094,18389,28499,35279,36944,39086,39830])

set_option maxRecDepth 100000 in
private def t154 : Tree :=
  (.node 23951 (.node 8279 (.leaf [2594,3119,3950,3980,4918,5465,6764,6875,6920,7210,7334,8141]) (.node 15674 (.leaf [8279,8951,9110,9553,10580,11111,11203,12365,13199,14635,14645,15470]) (.leaf [15674,15911,16648,16724,17840,17968,18479,18740,22976,23264,23384,23413]))) (.node 30914 (.leaf [23951,24845,25393,25525,25730,26234,27281,28495,28544,29495,30340,30785]) (.node 35756 (.leaf [30914,31955,32009,32855,33494,33614,33710,33815,34679,34963,35300,35309]) (.leaf [35756,35861,36778,36959,37145,37310,37933,38006,38165,38960,39005,39491]))))

set_option maxRecDepth 100000 in
private def t155 : Tree :=
  (.leaf [3629,6920,7259,14353,14680,15539,29764,38981,39860])

set_option maxRecDepth 100000 in
private def t156 : Tree :=
  (.leaf [4259,8519,12680,17039])

set_option maxRecDepth 100000 in
private def t157 : Tree :=
  (.leaf [36769,37273,38894,39179])

set_option maxRecDepth 100000 in
private def t158 : Tree :=
  (.leaf [38930,39266])

set_option maxRecDepth 100000 in
private def t159 : Tree :=
  (.node 37349 (.leaf [3934,7700,10213,14189,17519,18149,26399,28379,32504,32623,36254,37120]) (.leaf [37349,37690,37975,38444,38891]))

set_option maxRecDepth 100000 in
private def t160 : Tree :=
  (.leaf [21971,27544])

set_option maxRecDepth 100000 in
private def t161 : Tree :=
  (.leaf [3455,6926,25115,38969,39494])

set_option maxRecDepth 100000 in
private def t162 : Tree :=
  (.leaf [5564,11129,22004,24569,30224])

set_option maxRecDepth 100000 in
private def t163 : Tree :=
  (.leaf [2455,22670])

set_option maxRecDepth 100000 in
private def t164 : Tree :=
  (.node 23966 (.leaf [2591,3949,5471,8899,11975,12199,12566,13721,14218,15395,17621,23830]) (.leaf [23966,29180,30551,32165,33116,33154,34676,36821]))

set_option maxRecDepth 100000 in
private def t165 : Tree :=
  (.leaf [11035,16810,18920,26545,33475,35950,37856])

set_option maxRecDepth 100000 in
private def t166 : Tree :=
  (.leaf [4949,12044,21779,24089])

set_option maxRecDepth 100000 in
private def t167 : Tree :=
  (.leaf [5936,16573,22265,27409])

set_option maxRecDepth 100000 in
private def t168 : Tree :=
  (.leaf [5465,11111])

set_option maxRecDepth 100000 in
private def t169 : Tree :=
  (.leaf [2921,5755,8230,8890,13840,18790,22255,32155,38969,39494,39910])

set_option maxRecDepth 100000 in
private def t170 : Tree :=
  (.leaf [7903])

set_option maxRecDepth 100000 in
private def t171 : Tree :=
  (.leaf [6764,13859,15674,18974,26234,29864,33494,35144,37949])

set_option maxRecDepth 100000 in
private def t172 : Tree :=
  (.leaf [3745,22925,27116,33845])

set_option maxRecDepth 100000 in
private def t173 : Tree :=
  (.leaf [10954,26563])

set_option maxRecDepth 100000 in
private def t174 : Tree :=
  (.leaf [21665])

set_option maxRecDepth 100000 in
private def t175 : Tree :=
  (.leaf [23504,32129,36359,38474])

set_option maxRecDepth 100000 in
private def t176 : Tree :=
  (.leaf [13354,17021])

set_option maxRecDepth 100000 in
private def t177 : Tree :=
  (.leaf [38425])

set_option maxRecDepth 100000 in
private def t178 : Tree :=
  (.leaf [40754])

set_option maxRecDepth 100000 in
private def tree (r : ℕ) : Tree :=
  if r < 26705049626201951328154654528699133854710809521 then
    if r < 5461859373498087771053790065009 then
      if r < 65140342084533215001 then
        if r < 366682833579 then
          if r < 3033169 then
            if r < 683 then
              if r < 59 then
                if r = 3 then t0 else .nil
              else
                if r = 59 then t1 else .nil
            else
              if r < 40297 then
                if r = 683 then t2 else .nil
              else
                if r < 120891 then
                  if r = 40297 then t3 else .nil
                else
                  if r = 120891 then t4 else .nil
          else
            if r < 2071654427 then
              if r < 9099507 then
                if r = 3033169 then t5 else .nil
              else
                if r < 178956971 then
                  if r = 9099507 then t6 else .nil
                else
                  if r = 178956971 then t7 else .nil
            else
              if r < 121333341977 then
                if r = 2071654427 then t8 else .nil
              else
                if r < 122227611193 then
                  if r = 121333341977 then t9 else .nil
                else
                  if r = 122227611193 then t10 else .nil
        else
          if r < 4889369681647169 then
            if r < 21476001529929 then
              if r < 7158667176643 then
                if r = 366682833579 then t11 else .nil
              else
                if r = 7158667176643 then t12 else .nil
            else
              if r < 82870672570291 then
                if r = 21476001529929 then t13 else .nil
              else
                if r < 248612017710873 then
                  if r = 82870672570291 then t14 else .nil
                else
                  if r = 248612017710873 then t15 else .nil
          else
            if r < 10001887340066792449 then
              if r < 169523514238420211 then
                if r = 4889369681647169 then t16 else .nil
              else
                if r < 368024531551035113 then
                  if r = 169523514238420211 then t17 else .nil
                else
                  if r = 368024531551035113 then t18 else .nil
            else
              if r < 21713447361511071667 then
                if r = 10001887340066792449 then t19 else .nil
              else
                if r < 30005662020200377347 then
                  if r = 21713447361511071667 then t20 else .nil
                else
                  if r = 30005662020200377347 then t21 else .nil
      else
        if r < 351194138752620763604424097 then
          if r < 6831289053265619242667 then
            if r < 251360755049356982179 then
              if r < 115784560224841004113 then
                if r = 65140342084533215001 then t22 else .nil
              else
                if r = 115784560224841004113 then t23 else .nil
            else
              if r < 347353680674523012339 then
                if r = 251360755049356982179 then t24 else .nil
              else
                if r < 754082265148070946537 then
                  if r = 347353680674523012339 then t25 else .nil
                else
                  if r = 754082265148070946537 then t26 else .nil
          else
            if r < 25925516494438382632167017 then
              if r < 14830284547912061948561 then
                if r = 6831289053265619242667 then t27 else .nil
              else
                if r < 514193468159034792978659 then
                  if r = 14830284547912061948561 then t28 else .nil
                else
                  if r = 514193468159034792978659 then t29 else .nil
            else
              if r < 30337414621383052785740881 then
                if r = 25925516494438382632167017 then t30 else .nil
              else
                if r < 91012243864149158357222643 then
                  if r = 30337414621383052785740881 then t31 else .nil
                else
                  if r = 91012243864149158357222643 then t32 else .nil
        else
          if r < 20568854526233068173491497147 then
            if r < 1529605473171864575297854003 then
              if r < 1053582416257862290813272291 then
                if r = 351194138752620763604424097 then t33 else .nil
              else
                if r = 1053582416257862290813272291 then t34 else .nil
            else
              if r < 4588816419515593725893562009 then
                if r = 1529605473171864575297854003 then t35 else .nil
              else
                if r < 17707127765701415337770072611 then
                  if r = 4588816419515593725893562009 then t36 else .nil
                else
                  if r = 17707127765701415337770072611 then t37 else .nil
          else
            if r < 61706563578699204520474491441 then
              if r < 20720454186404625052661021723 then
                if r = 20568854526233068173491497147 then t38 else .nil
              else
                if r < 53121383297104246013310217833 then
                  if r = 20720454186404625052661021723 then t39 else .nil
                else
                  if r = 53121383297104246013310217833 then t40 else .nil
            else
              if r < 1044720538176383504928434284049 then
                if r = 61706563578699204520474491441 then t41 else .nil
              else
                if r < 1213562417047751022235998331673 then
                  if r = 1044720538176383504928434284049 then t42 else .nil
                else
                  if r = 1213562417047751022235998331673 then t43 else .nil
    else
      if r < 185592143966252743409346386380217383931 then
        if r < 53708711017964796258648713371434259 then
          if r < 966749109109161535476520841506593 then
            if r < 78636472939919174610027398786873 then
              if r < 14048527641417185562494692551401 then
                if r = 5461859373498087771053790065009 then t44 else .nil
              else
                if r = 14048527641417185562494692551401 then t45 else .nil
            else
              if r < 322249703036387178492173613835531 then
                if r = 78636472939919174610027398786873 then t46 else .nil
              else
                if r < 828863130843613948187186860532659 then
                  if r = 322249703036387178492173613835531 then t47 else .nil
                else
                  if r = 828863130843613948187186860532659 then t48 else .nil
          else
            if r < 4639551903455231301991616528425507 then
              if r < 2486589392530841844561560581597977 then
                if r = 966749109109161535476520841506593 then t49 else .nil
              else
                if r < 3730449952099193947629738614401147 then
                  if r = 2486589392530841844561560581597977 then t50 else .nil
                else
                  if r = 3730449952099193947629738614401147 then t51 else .nil
            else
              if r < 11191349856297581842889215843203441 then
                if r = 4639551903455231301991616528425507 then t52 else .nil
              else
                if r < 13918655710365693905974849585276521 then
                  if r = 11191349856297581842889215843203441 then t53 else .nil
                else
                  if r = 13918655710365693905974849585276521 then t54 else .nil
        else
          if r < 3145629558750046498463498074240972609 then
            if r < 161126133053894388775946140114302777 then
              if r < 62388811914479829158721030909868843 then
                if r = 53708711017964796258648713371434259 then t55 else .nil
              else
                if r = 62388811914479829158721030909868843 then t56 else .nil
            else
              if r < 187166435743439487476163092729606529 then
                if r = 161126133053894388775946140114302777 then t57 else .nil
              else
                if r < 220096547173852442910154578249667673 then
                  if r = 187166435743439487476163092729606529 then t58 else .nil
                else
                  if r = 220096547173852442910154578249667673 then t59 else .nil
          else
            if r < 9436888676250139495390494222722917827 then
              if r < 3168813950059922979260274088914621281 then
                if r = 3145629558750046498463498074240972609 then t60 else .nil
              else
                if r < 3680939902954309920364540823682261737 then
                  if r = 3168813950059922979260274088914621281 then t61 else .nil
                else
                  if r = 3680939902954309920364540823682261737 then t62 else .nil
            else
              if r < 16566742534053821386439453357693283521 then
                if r = 9436888676250139495390494222722917827 then t63 else .nil
              else
                if r < 42611558537589723315406464111440419769 then
                  if r = 16566742534053821386439453357693283521 then t64 else .nil
                else
                  if r = 42611558537589723315406464111440419769 then t65 else .nil
      else
        if r < 667590023894766840409350651954966246045737 then
          if r < 7542245861153381026826944147724954299113 then
            if r < 2148464988626281758450569184706584291947 then
              if r < 977437809509175461799927748103903727739 then
                if r = 185592143966252743409346386380217383931 then t66 else .nil
              else
                if r = 977437809509175461799927748103903727739 then t67 else .nil
            else
              if r < 2514081953717793675608981382574984766371 then
                if r = 2148464988626281758450569184706584291947 then t68 else .nil
              else
                if r < 2932313428527526385399783244311711183217 then
                  if r = 2514081953717793675608981382574984766371 then t69 else .nil
                else
                  if r = 2932313428527526385399783244311711183217 then t70 else .nil
          else
            if r < 126759434328950623748583581897688473224873 then
              if r < 11315085150758760006938146643304512644843 then
                if r = 7542245861153381026826944147724954299113 then t71 else .nil
              else
                if r < 33945255452276280020814439929913537934529 then
                  if r = 11315085150758760006938146643304512644843 then t72 else .nil
                else
                  if r = 33945255452276280020814439929913537934529 then t73 else .nil
            else
              if r < 380278302986851871245750745693065419674619 then
                if r = 126759434328950623748583581897688473224873 then t74 else .nil
              else
                if r < 662705651194926454280831191619702058582793 then
                  if r = 380278302986851871245750745693065419674619 then t75 else .nil
                else
                  if r = 662705651194926454280831191619702058582793 then t76 else .nil
        else
          if r < 39099633420500660802569040305562421456384787 then
            if r < 9541226063084319787698029990347416647467921 then
              if r < 1988116953584779362842493574859106175748379 then
                if r = 667590023894766840409350651954966246045737 then t77 else .nil
              else
                if r < 4394984664583323193169501670397733580380587 then
                  if r = 1988116953584779362842493574859106175748379 then t78 else .nil
                else
                  if r = 4394984664583323193169501670397733580380587 then t79 else .nil
            else
              if r < 13184953993749969579508505011193200741141761 then
                if r = 9541226063084319787698029990347416647467921 then t80 else .nil
              else
                if r < 28623678189252959363094089971042249942403763 then
                  if r = 13184953993749969579508505011193200741141761 then t81 else .nil
                else
                  if r = 28623678189252959363094089971042249942403763 then t82 else .nil
          else
            if r < 562932337721974867474183769430497582200607339 then
              if r < 259304095210416068397000598553466281242454633 then
                if r = 39099633420500660802569040305562421456384787 then t83 else .nil
              else
                if r < 452627959766134768273807703876256506012047619 then
                  if r = 259304095210416068397000598553466281242454633 then t84 else .nil
                else
                  if r = 452627959766134768273807703876256506012047619 then t85 else .nil
            else
              if r < 3001774525910409740934769640881652035399940921 then
                if r = 562932337721974867474183769430497582200607339 then t86 else .nil
              else
                if r < 6516657401086590414997754483407285570220590043 then
                  if r = 3001774525910409740934769640881652035399940921 then t87 else .nil
                else
                  if r = 6516657401086590414997754483407285570220590043 then t88 else .nil
  else
    if r < 286290804507235143876913332346546980790636177274183676277585587 then
      if r < 537188476781887944606581083514938217731158200801110291 then
        if r < 54628902121015666555161264289276928035233820317041 then
          if r < 925913595271451975511207869309778441275149496899 then
            if r < 177104697028714174715151408812017470088596514339 then
              if r < 80115148878605853984463963586097401564132428563 then
                if r = 26705049626201951328154654528699133854710809521 then t89 else .nil
              else
                if r = 80115148878605853984463963586097401564132428563 then t90 else .nil
            else
              if r < 384482786664108834484867514521029848643014812537 then
                if r = 177104697028714174715151408812017470088596514339 then t91 else .nil
              else
                if r < 531314091086142524145454226436052410265789543017 then
                  if r = 384482786664108834484867514521029848643014812537 then t92 else .nil
                else
                  if r = 531314091086142524145454226436052410265789543017 then t93 else .nil
          else
            if r < 6030294711987791635213603393961820219988534983051 then
              if r < 2010098237329263878404534464653940073329511661017 then
                if r = 925913595271451975511207869309778441275149496899 then t94 else .nil
              else
                if r < 2777740785814355926533623607929335323825448490697 then
                  if r = 2010098237329263878404534464653940073329511661017 then t95 else .nil
                else
                  if r = 2777740785814355926533623607929335323825448490697 then t96 else .nil
            else
              if r < 13330731240089533826502744212098623166269404690203 then
                if r = 6030294711987791635213603393961820219988534983051 then t97 else .nil
              else
                if r < 39992193720268601479508232636295869498808214070609 then
                  if r = 13330731240089533826502744212098623166269404690203 then t98 else .nil
                else
                  if r = 39992193720268601479508232636295869498808214070609 then t99 else .nil
        else
          if r < 9104889436981151603501374296863359622562003403408649 then
            if r < 632398985570401699274154974738578675390927106382017 then
              if r < 118595796002426568825867533414582464326441188000003 then
                if r = 54628902121015666555161264289276928035233820317041 then t100 else .nil
              else
                if r = 118595796002426568825867533414582464326441188000003 then t101 else .nil
            else
              if r < 786513143165282495763661908513818766809894876721977 then
                if r = 632398985570401699274154974738578675390927106382017 then t102 else .nil
              else
                if r < 1372897096095887228950297039358641070084056464474611 then
                  if r = 786513143165282495763661908513818766809894876721977 then t103 else .nil
                else
                  if r = 1372897096095887228950297039358641070084056464474611 then t104 else .nil
          else
            if r < 111934620445961100771525430528728425544194097829617009 then
              if r < 37311540148653700257175143509576141848064699276539003 then
                if r = 9104889436981151603501374296863359622562003403408649 then t105 else .nil
              else
                if r < 81000928669657346508067525322159823134959331404002049 then
                  if r = 37311540148653700257175143509576141848064699276539003 then t106 else .nil
                else
                  if r = 81000928669657346508067525322159823134959331404002049 then t107 else .nil
            else
              if r < 243002786008972039524202575966479469404877994212006147 then
                if r = 111934620445961100771525430528728425544194097829617009 then t108 else .nil
              else
                if r < 533258177291558993207950776701040946114054380283000499 then
                  if r = 243002786008972039524202575966479469404877994212006147 then t109 else .nil
                else
                  if r = 533258177291558993207950776701040946114054380283000499 then t110 else .nil
      else
        if r < 8354489991397726351201100057135126681372713055359560881027 then
          if r < 94386697380605941797807287476084247462187625310091088323 then
            if r < 2808452413855914717109354861746471364944103924359642931 then
              if r < 1611565430345663833819743250544814653193474602403330873 then
                if r = 537188476781887944606581083514938217731158200801110291 then t111 else .nil
              else
                if r = 1611565430345663833819743250544814653193474602403330873 then t112 else .nil
            else
              if r < 8425357241567744151328064585239414094832311773078928793 then
                if r = 2808452413855914717109354861746471364944103924359642931 then t113 else .nil
              else
                if r < 31462232460201980599269095825361415820729208436697029441 then
                  if r = 8425357241567744151328064585239414094832311773078928793 then t114 else .nil
                else
                  if r = 31462232460201980599269095825361415820729208436697029441 then t115 else .nil
          else
            if r < 364215335090134792361030380486810966195899141733289340817 then
              if r < 141601525277927565274594916222629265785978187378975608153 then
                if r = 94386697380605941797807287476084247462187625310091088323 then t116 else .nil
              else
                if r < 165698692417498968309451936843041810531702131537218932929 then
                  if r = 141601525277927565274594916222629265785978187378975608153 then t117 else .nil
                else
                  if r = 165698692417498968309451936843041810531702131537218932929 then t118 else .nil
            else
              if r < 424804575833782695823784748667887797357934562136926824459 then
                if r = 364215335090134792361030380486810966195899141733289340817 then t119 else .nil
              else
                if r < 1918172998663589751785689370572839942256822980337636121873 then
                  if r = 424804575833782695823784748667887797357934562136926824459 then t120 else .nil
                else
                  if r = 1918172998663589751785689370572839942256822980337636121873 then t121 else .nil
        else
          if r < 5706116664124647097870351339023291523377563016810580081741441 then
            if r < 112344190896224652690033613803296870565339725859045868029323 then
              if r < 21488704770317952749300792448721847005558049362264071108203 then
                if r = 8354489991397726351201100057135126681372713055359560881027 then t122 else .nil
              else
                if r < 96713841764824527082548327780055788531823101979840340368499 then
                  if r = 21488704770317952749300792448721847005558049362264071108203 then t123 else .nil
                else
                  if r = 96713841764824527082548327780055788531823101979840340368499 then t124 else .nil
            else
              if r < 113172206921151795355355672863797556593152555839920531190507 then
                if r = 112344190896224652690033613803296870565339725859045868029323 then t125 else .nil
              else
                if r < 1617462172357260699869566849415519665483820210588608340551331 then
                  if r = 113172206921151795355355672863797556593152555839920531190507 then t126 else .nil
                else
                  if r = 1617462172357260699869566849415519665483820210588608340551331 then t127 else .nil
          else
            if r < 76731082382121437787292958227651762596127032761728327864027609 then
              if r < 6628307262877254508711983214394515363355043825683706213730057 then
                if r = 5706116664124647097870351339023291523377563016810580081741441 then t128 else .nil
              else
                if r < 17118349992373941293611054017069874570132689050431740245224323 then
                  if r = 6628307262877254508711983214394515363355043825683706213730057 then t129 else .nil
                else
                  if r = 17118349992373941293611054017069874570132689050431740245224323 then t130 else .nil
            else
              if r < 95430268169078381292304444115515660263545392424727892092528529 then
                if r = 76731082382121437787292958227651762596127032761728327864027609 then t131 else .nil
              else
                if r < 230193247146364313361878874682955287788381098285184983592082827 then
                  if r = 95430268169078381292304444115515660263545392424727892092528529 then t132 else .nil
                else
                  if r = 230193247146364313361878874682955287788381098285184983592082827 then t133 else .nil
    else
      if r < 1416282503011451609212442703924773826915729619742841310349914154999803236697 then
        if r < 20104776112234139180935417414421797770152254925705221492593383260633 then
          if r < 25340580052717850238946289459200495061012590685411903917943784563 then
            if r < 1104726663720009058010914158150799931525449203832019496596559073 then
              if r < 429501356825726275236377787444076187474789672634100066405826857 then
                if r = 286290804507235143876913332346546980790636177274183676277585587 then t134 else .nil
              else
                if r = 429501356825726275236377787444076187474789672634100066405826857 then t135 else .nil
            else
              if r < 1288504070477178825709133362332228562424369017902300199217480571 then
                if r = 1104726663720009058010914158150799931525449203832019496596559073 then t136 else .nil
              else
                if r < 4527133860545164829450284535431453993171494932941971343977628931 then
                  if r = 1288504070477178825709133362332228562424369017902300199217480571 then t137 else .nil
                else
                  if r = 4527133860545164829450284535431453993171494932941971343977628931 then t138 else .nil
          else
            if r < 340758917156510833575176566346132165595800930944156296484633614587 then
              if r < 65178873159480534422643935330897195960001503026089150299196985307 then
                if r = 25340580052717850238946289459200495061012590685411903917943784563 then t139 else .nil
              else
                if r < 293349426711971045986446028824304036045281346409090345355179743331 then
                  if r = 65178873159480534422643935330897195960001503026089150299196985307 then t140 else .nil
                else
                  if r = 293349426711971045986446028824304036045281346409090345355179743331 then t141 else .nil
            else
              if r < 17180986291011595247297414880185941771698517100715832763969498338481 then
                if r = 340758917156510833575176566346132165595800930944156296484633614587 then t142 else .nil
              else
                if r < 17307616176006291713200315700633938126671599438136330375955604856529 then
                  if r = 17180986291011595247297414880185941771698517100715832763969498338481 then t143 else .nil
                else
                  if r = 17307616176006291713200315700633938126671599438136330375955604856529 then t144 else .nil
        else
          if r < 11734613636760919553904134363166998230070087179788913777791167365182523 then
            if r < 232738340417896899331845594814408269101932035834858750499004758762921 then
              if r < 51922848528018875139600947101901814380014798314408991127866814569587 then
                if r = 20104776112234139180935417414421797770152254925705221492593383260633 then t145 else .nil
              else
                if r = 51922848528018875139600947101901814380014798314408991127866814569587 then t146 else .nil
            else
              if r < 1013678191169684119590547477930970564530212508942234133074200401970379 then
                if r = 232738340417896899331845594814408269101932035834858750499004758762921 then t147 else .nil
              else
                if r < 3041034573509052358771642433792911693590637526826702399222601205911137 then
                  if r = 1013678191169684119590547477930970564530212508942234133074200401970379 then t148 else .nil
                else
                  if r = 3041034573509052358771642433792911693590637526826702399222601205911137 then t149 else .nil
          else
            if r < 692342204568894253680343927426852895574135143607545912889678874545768857 then
              if r < 13731562084655917060578890094050087877013990114256666279441280767012339 then
                if r = 11734613636760919553904134363166998230070087179788913777791167365182523 then t150 else .nil
              else
                if r < 35203840910282758661712403089500994690210261539366741333373502095547569 then
                  if r = 13731562084655917060578890094050087877013990114256666279441280767012339 then t151 else .nil
                else
                  if r = 35203840910282758661712403089500994690210261539366741333373502095547569 then t152 else .nil
            else
              if r < 24004788186634773037499028880080912320605586775302395090676511101691580283 then
                if r = 692342204568894253680343927426852895574135143607545912889678874545768857 then t153 else .nil
              else
                if r < 52112835007321349344649852594718712817721019415861141748856599305832076289 then
                  if r = 24004788186634773037499028880080912320605586775302395090676511101691580283 then t154 else .nil
                else
                  if r = 52112835007321349344649852594718712817721019415861141748856599305832076289 then t155 else .nil
      else
        if r < 49729625716039229795275100187620474127181407163987861053303060648734009481902862841 then
          if r < 49185810994414649953835510175285789344920847302594607540796171247366047999867 then
            if r < 9223971796295878834003023909265212168736620436607422089547618077132277503153 then
              if r < 3074657265431959611334341303088404056245540145535807363182539359044092501051 then
                if r = 1416282503011451609212442703924773826915729619742841310349914154999803236697 then t156 else .nil
              else
                if r = 3074657265431959611334341303088404056245540145535807363182539359044092501051 then t157 else .nil
            else
              if r < 16395270331471549984611836725095263114973615767531535846932057082455349333289 then
                if r = 9223971796295878834003023909265212168736620436607422089547618077132277503153 then t158 else .nil
              else
                if r < 35593066310000481602395849322192880854503456261033159814469057325883308105387 then
                  if r = 16395270331471549984611836725095263114973615767531535846932057082455349333289 then t159 else .nil
                else
                  if r = 35593066310000481602395849322192880854503456261033159814469057325883308105387 then t160 else .nil
          else
            if r < 72810579379266807899377891929166140742578927033657190414792182501806748875406827 then
              if r < 967320949556821449092098366780620523783443330284360614968991367864865610664051 then
                if r = 49185810994414649953835510175285789344920847302594607540796171247366047999867 then t161 else .nil
              else
                if r < 2099990912290028414541355110009379970415703919400956429053674382227115178217833 then
                  if r = 967320949556821449092098366780620523783443330284360614968991367864865610664051 then t162 else .nil
                else
                  if r = 2099990912290028414541355110009379970415703919400956429053674382227115178217833 then t163 else .nil
            else
              if r < 4295824183376741666063295623820802303812156694985774234472738767606598183649002793 then
                if r = 72810579379266807899377891929166140742578927033657190414792182501806748875406827 then t164 else .nil
              else
                if r < 12887472550130224998189886871462406911436470084957322703418216302819794550947008379 then
                  if r = 4295824183376741666063295623820802303812156694985774234472738767606598183649002793 then t165 else .nil
                else
                  if r = 12887472550130224998189886871462406911436470084957322703418216302819794550947008379 then t166 else .nil
        else
          if r < 8834350927368083986380382766994863615168641678688458073582986358877913681666296705391476979 then
            if r < 2934047917246314557921230911069607973503703022675283802144880578275306559432268907619 then
              if r < 149188877148117689385825300562861422381544221491963583159909181946202028445708588523 then
                if r = 49729625716039229795275100187620474127181407163987861053303060648734009481902862841 then t167 else .nil
              else
                if r < 2912581174134406617758648715912256658026190323944514161124219045782781533658789439491 then
                  if r = 149188877148117689385825300562861422381544221491963583159909181946202028445708588523 then t168 else .nil
                else
                  if r = 2912581174134406617758648715912256658026190323944514161124219045782781533658789439491 then t169 else .nil
            else
              if r < 8737743522403219853275946147736769974078570971833542483372657137348344600976368318473 then
                if r = 2934047917246314557921230911069607973503703022675283802144880578275306559432268907619 then t170 else .nil
              else
                if r < 1989292941933799719929157072968071297431887991254103172047841608269639787488953187172353 then
                  if r = 8737743522403219853275946147736769974078570971833542483372657137348344600976368318473 then t171 else .nil
                else
                  if r = 1989292941933799719929157072968071297431887991254103172047841608269639787488953187172353 then t172 else .nil
          else
            if r < 6033861683392401362697801429857491849160182266544216864257179683113615044578080649782378776657 then
              if r < 26503052782104251959141148300984590845505925036065374220748959076633741044998890116174430937 then
                if r = 8834350927368083986380382766994863615168641678688458073582986358877913681666296705391476979 then t173 else .nil
              else
                if r < 521226704714716955196442583252696953294949859042619026341396195173796907218311505618097141761 then
                  if r = 26503052782104251959141148300984590845505925036065374220748959076633741044998890116174430937 then t174 else .nil
                else
                  if r = 521226704714716955196442583252696953294949859042619026341396195173796907218311505618097141761 then t175 else .nil
            else
              if r < 355997839320151680399170284361592019100450753726108794991173601303703287630106758337160347822763 then
                if r = 6033861683392401362697801429857491849160182266544216864257179683113615044578080649782378776657 then t176 else .nil
              else
                if r < 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468289 then
                  if r = 355997839320151680399170284361592019100450753726108794991173601303703287630106758337160347822763 then t177 else .nil
                else
                  if r = 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468289 then t178 else .nil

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
private theorem s1 : checkT 59 t1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s2 : checkT 683 t2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s3 : checkT 40297 t3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : checkT 120891 t4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s5 : checkT 3033169 t5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : checkT 9099507 t6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s7 : checkT 178956971 t7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : checkT 2071654427 t8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s9 : checkT 121333341977 t9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : checkT 122227611193 t10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s11 : checkT 366682833579 t11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : checkT 7158667176643 t12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s13 : checkT 21476001529929 t13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : checkT 82870672570291 t14 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s15 : checkT 248612017710873 t15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : checkT 4889369681647169 t16 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s17 : checkT 169523514238420211 t17 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : checkT 368024531551035113 t18 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s19 : checkT 10001887340066792449 t19 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : checkT 21713447361511071667 t20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s21 : checkT 30005662020200377347 t21 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : checkT 65140342084533215001 t22 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s23 : checkT 115784560224841004113 t23 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : checkT 251360755049356982179 t24 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s25 : checkT 347353680674523012339 t25 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : checkT 754082265148070946537 t26 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s27 : checkT 6831289053265619242667 t27 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : checkT 14830284547912061948561 t28 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s29 : checkT 514193468159034792978659 t29 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : checkT 25925516494438382632167017 t30 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s31 : checkT 30337414621383052785740881 t31 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : checkT 91012243864149158357222643 t32 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s33 : checkT 351194138752620763604424097 t33 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s34 : checkT 1053582416257862290813272291 t34 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s35 : checkT 1529605473171864575297854003 t35 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : checkT 4588816419515593725893562009 t36 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s37 : checkT 17707127765701415337770072611 t37 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : checkT 20568854526233068173491497147 t38 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s39 : checkT 20720454186404625052661021723 t39 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : checkT 53121383297104246013310217833 t40 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s41 : checkT 61706563578699204520474491441 t41 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : checkT 1044720538176383504928434284049 t42 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s43 : checkT 1213562417047751022235998331673 t43 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : checkT 5461859373498087771053790065009 t44 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s45 : checkT 14048527641417185562494692551401 t45 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s46 : checkT 78636472939919174610027398786873 t46 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s47 : checkT 322249703036387178492173613835531 t47 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : checkT 828863130843613948187186860532659 t48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s49 : checkT 966749109109161535476520841506593 t49 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : checkT 2486589392530841844561560581597977 t50 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s51 : checkT 3730449952099193947629738614401147 t51 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s52 : checkT 4639551903455231301991616528425507 t52 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s53 : checkT 11191349856297581842889215843203441 t53 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s54 : checkT 13918655710365693905974849585276521 t54 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s55 : checkT 53708711017964796258648713371434259 t55 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : checkT 62388811914479829158721030909868843 t56 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s57 : checkT 161126133053894388775946140114302777 t57 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : checkT 187166435743439487476163092729606529 t58 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s59 : checkT 220096547173852442910154578249667673 t59 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : checkT 3145629558750046498463498074240972609 t60 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s61 : checkT 3168813950059922979260274088914621281 t61 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s62 : checkT 3680939902954309920364540823682261737 t62 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : checkT 9436888676250139495390494222722917827 t63 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s64 : checkT 16566742534053821386439453357693283521 t64 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s65 : checkT 42611558537589723315406464111440419769 t65 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s66 : checkT 185592143966252743409346386380217383931 t66 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s67 : checkT 977437809509175461799927748103903727739 t67 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s68 : checkT 2148464988626281758450569184706584291947 t68 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s69 : checkT 2514081953717793675608981382574984766371 t69 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s70 : checkT 2932313428527526385399783244311711183217 t70 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s71 : checkT 7542245861153381026826944147724954299113 t71 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s72 : checkT 11315085150758760006938146643304512644843 t72 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s73 : checkT 33945255452276280020814439929913537934529 t73 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s74 : checkT 126759434328950623748583581897688473224873 t74 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s75 : checkT 380278302986851871245750745693065419674619 t75 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s76 : checkT 662705651194926454280831191619702058582793 t76 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s77 : checkT 667590023894766840409350651954966246045737 t77 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s78 : checkT 1988116953584779362842493574859106175748379 t78 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s79 : checkT 4394984664583323193169501670397733580380587 t79 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s80 : checkT 9541226063084319787698029990347416647467921 t80 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s81 : checkT 13184953993749969579508505011193200741141761 t81 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s82 : checkT 28623678189252959363094089971042249942403763 t82 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s83 : checkT 39099633420500660802569040305562421456384787 t83 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s84 : checkT 259304095210416068397000598553466281242454633 t84 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s85 : checkT 452627959766134768273807703876256506012047619 t85 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s86 : checkT 562932337721974867474183769430497582200607339 t86 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s87 : checkT 3001774525910409740934769640881652035399940921 t87 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s88 : checkT 6516657401086590414997754483407285570220590043 t88 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s89 : checkT 26705049626201951328154654528699133854710809521 t89 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s90 : checkT 80115148878605853984463963586097401564132428563 t90 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s91 : checkT 177104697028714174715151408812017470088596514339 t91 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s92 : checkT 384482786664108834484867514521029848643014812537 t92 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s93 : checkT 531314091086142524145454226436052410265789543017 t93 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s94 : checkT 925913595271451975511207869309778441275149496899 t94 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s95 : checkT 2010098237329263878404534464653940073329511661017 t95 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s96 : checkT 2777740785814355926533623607929335323825448490697 t96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s97 : checkT 6030294711987791635213603393961820219988534983051 t97 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s98 : checkT 13330731240089533826502744212098623166269404690203 t98 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s99 : checkT 39992193720268601479508232636295869498808214070609 t99 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s100 : checkT 54628902121015666555161264289276928035233820317041 t100 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s101 : checkT 118595796002426568825867533414582464326441188000003 t101 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s102 : checkT 632398985570401699274154974738578675390927106382017 t102 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s103 : checkT 786513143165282495763661908513818766809894876721977 t103 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s104 : checkT 1372897096095887228950297039358641070084056464474611 t104 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s105 : checkT 9104889436981151603501374296863359622562003403408649 t105 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s106 : checkT 37311540148653700257175143509576141848064699276539003 t106 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s107 : checkT 81000928669657346508067525322159823134959331404002049 t107 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s108 : checkT 111934620445961100771525430528728425544194097829617009 t108 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s109 : checkT 243002786008972039524202575966479469404877994212006147 t109 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s110 : checkT 533258177291558993207950776701040946114054380283000499 t110 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s111 : checkT 537188476781887944606581083514938217731158200801110291 t111 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s112 : checkT 1611565430345663833819743250544814653193474602403330873 t112 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s113 : checkT 2808452413855914717109354861746471364944103924359642931 t113 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s114 : checkT 8425357241567744151328064585239414094832311773078928793 t114 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s115 : checkT 31462232460201980599269095825361415820729208436697029441 t115 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s116 : checkT 94386697380605941797807287476084247462187625310091088323 t116 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s117 : checkT 141601525277927565274594916222629265785978187378975608153 t117 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s118 : checkT 165698692417498968309451936843041810531702131537218932929 t118 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s119 : checkT 364215335090134792361030380486810966195899141733289340817 t119 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s120 : checkT 424804575833782695823784748667887797357934562136926824459 t120 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s121 : checkT 1918172998663589751785689370572839942256822980337636121873 t121 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s122 : checkT 8354489991397726351201100057135126681372713055359560881027 t122 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s123 : checkT 21488704770317952749300792448721847005558049362264071108203 t123 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s124 : checkT 96713841764824527082548327780055788531823101979840340368499 t124 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s125 : checkT 112344190896224652690033613803296870565339725859045868029323 t125 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s126 : checkT 113172206921151795355355672863797556593152555839920531190507 t126 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s127 : checkT 1617462172357260699869566849415519665483820210588608340551331 t127 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s128 : checkT 5706116664124647097870351339023291523377563016810580081741441 t128 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s129 : checkT 6628307262877254508711983214394515363355043825683706213730057 t129 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s130 : checkT 17118349992373941293611054017069874570132689050431740245224323 t130 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s131 : checkT 76731082382121437787292958227651762596127032761728327864027609 t131 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s132 : checkT 95430268169078381292304444115515660263545392424727892092528529 t132 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s133 : checkT 230193247146364313361878874682955287788381098285184983592082827 t133 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s134 : checkT 286290804507235143876913332346546980790636177274183676277585587 t134 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s135 : checkT 429501356825726275236377787444076187474789672634100066405826857 t135 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s136 : checkT 1104726663720009058010914158150799931525449203832019496596559073 t136 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s137 : checkT 1288504070477178825709133362332228562424369017902300199217480571 t137 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s138 : checkT 4527133860545164829450284535431453993171494932941971343977628931 t138 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s139 : checkT 25340580052717850238946289459200495061012590685411903917943784563 t139 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s140 : checkT 65178873159480534422643935330897195960001503026089150299196985307 t140 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s141 : checkT 293349426711971045986446028824304036045281346409090345355179743331 t141 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s142 : checkT 340758917156510833575176566346132165595800930944156296484633614587 t142 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s143 : checkT 17180986291011595247297414880185941771698517100715832763969498338481 t143 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s144 : checkT 17307616176006291713200315700633938126671599438136330375955604856529 t144 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s145 : checkT 20104776112234139180935417414421797770152254925705221492593383260633 t145 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s146 : checkT 51922848528018875139600947101901814380014798314408991127866814569587 t146 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s147 : checkT 232738340417896899331845594814408269101932035834858750499004758762921 t147 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s148 : checkT 1013678191169684119590547477930970564530212508942234133074200401970379 t148 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s149 : checkT 3041034573509052358771642433792911693590637526826702399222601205911137 t149 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s150 : checkT 11734613636760919553904134363166998230070087179788913777791167365182523 t150 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s151 : checkT 13731562084655917060578890094050087877013990114256666279441280767012339 t151 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s152 : checkT 35203840910282758661712403089500994690210261539366741333373502095547569 t152 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s153 : checkT 692342204568894253680343927426852895574135143607545912889678874545768857 t153 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s154 : checkT 24004788186634773037499028880080912320605586775302395090676511101691580283 t154 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s155 : checkT 52112835007321349344649852594718712817721019415861141748856599305832076289 t155 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s156 : checkT 1416282503011451609212442703924773826915729619742841310349914154999803236697 t156 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s157 : checkT 3074657265431959611334341303088404056245540145535807363182539359044092501051 t157 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s158 : checkT 9223971796295878834003023909265212168736620436607422089547618077132277503153 t158 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s159 : checkT 16395270331471549984611836725095263114973615767531535846932057082455349333289 t159 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s160 : checkT 35593066310000481602395849322192880854503456261033159814469057325883308105387 t160 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s161 : checkT 49185810994414649953835510175285789344920847302594607540796171247366047999867 t161 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s162 : checkT 967320949556821449092098366780620523783443330284360614968991367864865610664051 t162 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s163 : checkT 2099990912290028414541355110009379970415703919400956429053674382227115178217833 t163 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s164 : checkT 72810579379266807899377891929166140742578927033657190414792182501806748875406827 t164 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s165 : checkT 4295824183376741666063295623820802303812156694985774234472738767606598183649002793 t165 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s166 : checkT 12887472550130224998189886871462406911436470084957322703418216302819794550947008379 t166 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s167 : checkT 49729625716039229795275100187620474127181407163987861053303060648734009481902862841 t167 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s168 : checkT 149188877148117689385825300562861422381544221491963583159909181946202028445708588523 t168 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s169 : checkT 2912581174134406617758648715912256658026190323944514161124219045782781533658789439491 t169 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s170 : checkT 2934047917246314557921230911069607973503703022675283802144880578275306559432268907619 t170 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s171 : checkT 8737743522403219853275946147736769974078570971833542483372657137348344600976368318473 t171 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s172 : checkT 1989292941933799719929157072968071297431887991254103172047841608269639787488953187172353 t172 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s173 : checkT 8834350927368083986380382766994863615168641678688458073582986358877913681666296705391476979 t173 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s174 : checkT 26503052782104251959141148300984590845505925036065374220748959076633741044998890116174430937 t174 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s175 : checkT 521226704714716955196442583252696953294949859042619026341396195173796907218311505618097141761 t175 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s176 : checkT 6033861683392401362697801429857491849160182266544216864257179683113615044578080649782378776657 t176 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s177 : checkT 355997839320151680399170284361592019100450753726108794991173601303703287630106758337160347822763 t177 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s178 : checkT 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468289 t178 = true := by decide +kernel

private theorem closed (r : ℕ) : checkT r (tree r) = true := by
  rw [tree]
  by_cases h2 : r < 26705049626201951328154654528699133854710809521
  · rw [if_pos h2]
    by_cases h4 : r < 5461859373498087771053790065009
    · rw [if_pos h4]
      by_cases h6 : r < 65140342084533215001
      · rw [if_pos h6]
        by_cases h8 : r < 366682833579
        · rw [if_pos h8]
          by_cases h10 : r < 3033169
          · rw [if_pos h10]
            by_cases h12 : r < 683
            · rw [if_pos h12]
              by_cases h14 : r < 59
              · rw [if_pos h14]
                by_cases hD : r = 3
                · rw [if_pos hD]; subst hD; exact s0
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 59
                · rw [if_pos hD]; subst hD; exact s1
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 40297
              · rw [if_pos h14]
                by_cases hD : r = 683
                · rw [if_pos hD]; subst hD; exact s2
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 120891
                · rw [if_pos h16]
                  by_cases hD : r = 40297
                  · rw [if_pos hD]; subst hD; exact s3
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 120891
                  · rw [if_pos hD]; subst hD; exact s4
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 2071654427
            · rw [if_pos h12]
              by_cases h14 : r < 9099507
              · rw [if_pos h14]
                by_cases hD : r = 3033169
                · rw [if_pos hD]; subst hD; exact s5
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 178956971
                · rw [if_pos h16]
                  by_cases hD : r = 9099507
                  · rw [if_pos hD]; subst hD; exact s6
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 178956971
                  · rw [if_pos hD]; subst hD; exact s7
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 121333341977
              · rw [if_pos h14]
                by_cases hD : r = 2071654427
                · rw [if_pos hD]; subst hD; exact s8
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 122227611193
                · rw [if_pos h16]
                  by_cases hD : r = 121333341977
                  · rw [if_pos hD]; subst hD; exact s9
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 122227611193
                  · rw [if_pos hD]; subst hD; exact s10
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 4889369681647169
          · rw [if_pos h10]
            by_cases h12 : r < 21476001529929
            · rw [if_pos h12]
              by_cases h14 : r < 7158667176643
              · rw [if_pos h14]
                by_cases hD : r = 366682833579
                · rw [if_pos hD]; subst hD; exact s11
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 7158667176643
                · rw [if_pos hD]; subst hD; exact s12
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 82870672570291
              · rw [if_pos h14]
                by_cases hD : r = 21476001529929
                · rw [if_pos hD]; subst hD; exact s13
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 248612017710873
                · rw [if_pos h16]
                  by_cases hD : r = 82870672570291
                  · rw [if_pos hD]; subst hD; exact s14
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 248612017710873
                  · rw [if_pos hD]; subst hD; exact s15
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 10001887340066792449
            · rw [if_pos h12]
              by_cases h14 : r < 169523514238420211
              · rw [if_pos h14]
                by_cases hD : r = 4889369681647169
                · rw [if_pos hD]; subst hD; exact s16
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 368024531551035113
                · rw [if_pos h16]
                  by_cases hD : r = 169523514238420211
                  · rw [if_pos hD]; subst hD; exact s17
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 368024531551035113
                  · rw [if_pos hD]; subst hD; exact s18
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 21713447361511071667
              · rw [if_pos h14]
                by_cases hD : r = 10001887340066792449
                · rw [if_pos hD]; subst hD; exact s19
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 30005662020200377347
                · rw [if_pos h16]
                  by_cases hD : r = 21713447361511071667
                  · rw [if_pos hD]; subst hD; exact s20
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 30005662020200377347
                  · rw [if_pos hD]; subst hD; exact s21
                  · rw [if_neg hD]; rfl
      · rw [if_neg h6]
        by_cases h8 : r < 351194138752620763604424097
        · rw [if_pos h8]
          by_cases h10 : r < 6831289053265619242667
          · rw [if_pos h10]
            by_cases h12 : r < 251360755049356982179
            · rw [if_pos h12]
              by_cases h14 : r < 115784560224841004113
              · rw [if_pos h14]
                by_cases hD : r = 65140342084533215001
                · rw [if_pos hD]; subst hD; exact s22
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 115784560224841004113
                · rw [if_pos hD]; subst hD; exact s23
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 347353680674523012339
              · rw [if_pos h14]
                by_cases hD : r = 251360755049356982179
                · rw [if_pos hD]; subst hD; exact s24
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 754082265148070946537
                · rw [if_pos h16]
                  by_cases hD : r = 347353680674523012339
                  · rw [if_pos hD]; subst hD; exact s25
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 754082265148070946537
                  · rw [if_pos hD]; subst hD; exact s26
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 25925516494438382632167017
            · rw [if_pos h12]
              by_cases h14 : r < 14830284547912061948561
              · rw [if_pos h14]
                by_cases hD : r = 6831289053265619242667
                · rw [if_pos hD]; subst hD; exact s27
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 514193468159034792978659
                · rw [if_pos h16]
                  by_cases hD : r = 14830284547912061948561
                  · rw [if_pos hD]; subst hD; exact s28
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 514193468159034792978659
                  · rw [if_pos hD]; subst hD; exact s29
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 30337414621383052785740881
              · rw [if_pos h14]
                by_cases hD : r = 25925516494438382632167017
                · rw [if_pos hD]; subst hD; exact s30
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 91012243864149158357222643
                · rw [if_pos h16]
                  by_cases hD : r = 30337414621383052785740881
                  · rw [if_pos hD]; subst hD; exact s31
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 91012243864149158357222643
                  · rw [if_pos hD]; subst hD; exact s32
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 20568854526233068173491497147
          · rw [if_pos h10]
            by_cases h12 : r < 1529605473171864575297854003
            · rw [if_pos h12]
              by_cases h14 : r < 1053582416257862290813272291
              · rw [if_pos h14]
                by_cases hD : r = 351194138752620763604424097
                · rw [if_pos hD]; subst hD; exact s33
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 1053582416257862290813272291
                · rw [if_pos hD]; subst hD; exact s34
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 4588816419515593725893562009
              · rw [if_pos h14]
                by_cases hD : r = 1529605473171864575297854003
                · rw [if_pos hD]; subst hD; exact s35
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 17707127765701415337770072611
                · rw [if_pos h16]
                  by_cases hD : r = 4588816419515593725893562009
                  · rw [if_pos hD]; subst hD; exact s36
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 17707127765701415337770072611
                  · rw [if_pos hD]; subst hD; exact s37
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 61706563578699204520474491441
            · rw [if_pos h12]
              by_cases h14 : r < 20720454186404625052661021723
              · rw [if_pos h14]
                by_cases hD : r = 20568854526233068173491497147
                · rw [if_pos hD]; subst hD; exact s38
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 53121383297104246013310217833
                · rw [if_pos h16]
                  by_cases hD : r = 20720454186404625052661021723
                  · rw [if_pos hD]; subst hD; exact s39
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 53121383297104246013310217833
                  · rw [if_pos hD]; subst hD; exact s40
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 1044720538176383504928434284049
              · rw [if_pos h14]
                by_cases hD : r = 61706563578699204520474491441
                · rw [if_pos hD]; subst hD; exact s41
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 1213562417047751022235998331673
                · rw [if_pos h16]
                  by_cases hD : r = 1044720538176383504928434284049
                  · rw [if_pos hD]; subst hD; exact s42
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 1213562417047751022235998331673
                  · rw [if_pos hD]; subst hD; exact s43
                  · rw [if_neg hD]; rfl
    · rw [if_neg h4]
      by_cases h6 : r < 185592143966252743409346386380217383931
      · rw [if_pos h6]
        by_cases h8 : r < 53708711017964796258648713371434259
        · rw [if_pos h8]
          by_cases h10 : r < 966749109109161535476520841506593
          · rw [if_pos h10]
            by_cases h12 : r < 78636472939919174610027398786873
            · rw [if_pos h12]
              by_cases h14 : r < 14048527641417185562494692551401
              · rw [if_pos h14]
                by_cases hD : r = 5461859373498087771053790065009
                · rw [if_pos hD]; subst hD; exact s44
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 14048527641417185562494692551401
                · rw [if_pos hD]; subst hD; exact s45
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 322249703036387178492173613835531
              · rw [if_pos h14]
                by_cases hD : r = 78636472939919174610027398786873
                · rw [if_pos hD]; subst hD; exact s46
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 828863130843613948187186860532659
                · rw [if_pos h16]
                  by_cases hD : r = 322249703036387178492173613835531
                  · rw [if_pos hD]; subst hD; exact s47
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 828863130843613948187186860532659
                  · rw [if_pos hD]; subst hD; exact s48
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 4639551903455231301991616528425507
            · rw [if_pos h12]
              by_cases h14 : r < 2486589392530841844561560581597977
              · rw [if_pos h14]
                by_cases hD : r = 966749109109161535476520841506593
                · rw [if_pos hD]; subst hD; exact s49
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 3730449952099193947629738614401147
                · rw [if_pos h16]
                  by_cases hD : r = 2486589392530841844561560581597977
                  · rw [if_pos hD]; subst hD; exact s50
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 3730449952099193947629738614401147
                  · rw [if_pos hD]; subst hD; exact s51
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 11191349856297581842889215843203441
              · rw [if_pos h14]
                by_cases hD : r = 4639551903455231301991616528425507
                · rw [if_pos hD]; subst hD; exact s52
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 13918655710365693905974849585276521
                · rw [if_pos h16]
                  by_cases hD : r = 11191349856297581842889215843203441
                  · rw [if_pos hD]; subst hD; exact s53
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 13918655710365693905974849585276521
                  · rw [if_pos hD]; subst hD; exact s54
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 3145629558750046498463498074240972609
          · rw [if_pos h10]
            by_cases h12 : r < 161126133053894388775946140114302777
            · rw [if_pos h12]
              by_cases h14 : r < 62388811914479829158721030909868843
              · rw [if_pos h14]
                by_cases hD : r = 53708711017964796258648713371434259
                · rw [if_pos hD]; subst hD; exact s55
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 62388811914479829158721030909868843
                · rw [if_pos hD]; subst hD; exact s56
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 187166435743439487476163092729606529
              · rw [if_pos h14]
                by_cases hD : r = 161126133053894388775946140114302777
                · rw [if_pos hD]; subst hD; exact s57
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 220096547173852442910154578249667673
                · rw [if_pos h16]
                  by_cases hD : r = 187166435743439487476163092729606529
                  · rw [if_pos hD]; subst hD; exact s58
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 220096547173852442910154578249667673
                  · rw [if_pos hD]; subst hD; exact s59
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 9436888676250139495390494222722917827
            · rw [if_pos h12]
              by_cases h14 : r < 3168813950059922979260274088914621281
              · rw [if_pos h14]
                by_cases hD : r = 3145629558750046498463498074240972609
                · rw [if_pos hD]; subst hD; exact s60
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 3680939902954309920364540823682261737
                · rw [if_pos h16]
                  by_cases hD : r = 3168813950059922979260274088914621281
                  · rw [if_pos hD]; subst hD; exact s61
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 3680939902954309920364540823682261737
                  · rw [if_pos hD]; subst hD; exact s62
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 16566742534053821386439453357693283521
              · rw [if_pos h14]
                by_cases hD : r = 9436888676250139495390494222722917827
                · rw [if_pos hD]; subst hD; exact s63
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 42611558537589723315406464111440419769
                · rw [if_pos h16]
                  by_cases hD : r = 16566742534053821386439453357693283521
                  · rw [if_pos hD]; subst hD; exact s64
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 42611558537589723315406464111440419769
                  · rw [if_pos hD]; subst hD; exact s65
                  · rw [if_neg hD]; rfl
      · rw [if_neg h6]
        by_cases h8 : r < 667590023894766840409350651954966246045737
        · rw [if_pos h8]
          by_cases h10 : r < 7542245861153381026826944147724954299113
          · rw [if_pos h10]
            by_cases h12 : r < 2148464988626281758450569184706584291947
            · rw [if_pos h12]
              by_cases h14 : r < 977437809509175461799927748103903727739
              · rw [if_pos h14]
                by_cases hD : r = 185592143966252743409346386380217383931
                · rw [if_pos hD]; subst hD; exact s66
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 977437809509175461799927748103903727739
                · rw [if_pos hD]; subst hD; exact s67
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 2514081953717793675608981382574984766371
              · rw [if_pos h14]
                by_cases hD : r = 2148464988626281758450569184706584291947
                · rw [if_pos hD]; subst hD; exact s68
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 2932313428527526385399783244311711183217
                · rw [if_pos h16]
                  by_cases hD : r = 2514081953717793675608981382574984766371
                  · rw [if_pos hD]; subst hD; exact s69
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 2932313428527526385399783244311711183217
                  · rw [if_pos hD]; subst hD; exact s70
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 126759434328950623748583581897688473224873
            · rw [if_pos h12]
              by_cases h14 : r < 11315085150758760006938146643304512644843
              · rw [if_pos h14]
                by_cases hD : r = 7542245861153381026826944147724954299113
                · rw [if_pos hD]; subst hD; exact s71
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 33945255452276280020814439929913537934529
                · rw [if_pos h16]
                  by_cases hD : r = 11315085150758760006938146643304512644843
                  · rw [if_pos hD]; subst hD; exact s72
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 33945255452276280020814439929913537934529
                  · rw [if_pos hD]; subst hD; exact s73
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 380278302986851871245750745693065419674619
              · rw [if_pos h14]
                by_cases hD : r = 126759434328950623748583581897688473224873
                · rw [if_pos hD]; subst hD; exact s74
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 662705651194926454280831191619702058582793
                · rw [if_pos h16]
                  by_cases hD : r = 380278302986851871245750745693065419674619
                  · rw [if_pos hD]; subst hD; exact s75
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 662705651194926454280831191619702058582793
                  · rw [if_pos hD]; subst hD; exact s76
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 39099633420500660802569040305562421456384787
          · rw [if_pos h10]
            by_cases h12 : r < 9541226063084319787698029990347416647467921
            · rw [if_pos h12]
              by_cases h14 : r < 1988116953584779362842493574859106175748379
              · rw [if_pos h14]
                by_cases hD : r = 667590023894766840409350651954966246045737
                · rw [if_pos hD]; subst hD; exact s77
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 4394984664583323193169501670397733580380587
                · rw [if_pos h16]
                  by_cases hD : r = 1988116953584779362842493574859106175748379
                  · rw [if_pos hD]; subst hD; exact s78
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 4394984664583323193169501670397733580380587
                  · rw [if_pos hD]; subst hD; exact s79
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 13184953993749969579508505011193200741141761
              · rw [if_pos h14]
                by_cases hD : r = 9541226063084319787698029990347416647467921
                · rw [if_pos hD]; subst hD; exact s80
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 28623678189252959363094089971042249942403763
                · rw [if_pos h16]
                  by_cases hD : r = 13184953993749969579508505011193200741141761
                  · rw [if_pos hD]; subst hD; exact s81
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 28623678189252959363094089971042249942403763
                  · rw [if_pos hD]; subst hD; exact s82
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 562932337721974867474183769430497582200607339
            · rw [if_pos h12]
              by_cases h14 : r < 259304095210416068397000598553466281242454633
              · rw [if_pos h14]
                by_cases hD : r = 39099633420500660802569040305562421456384787
                · rw [if_pos hD]; subst hD; exact s83
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 452627959766134768273807703876256506012047619
                · rw [if_pos h16]
                  by_cases hD : r = 259304095210416068397000598553466281242454633
                  · rw [if_pos hD]; subst hD; exact s84
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 452627959766134768273807703876256506012047619
                  · rw [if_pos hD]; subst hD; exact s85
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 3001774525910409740934769640881652035399940921
              · rw [if_pos h14]
                by_cases hD : r = 562932337721974867474183769430497582200607339
                · rw [if_pos hD]; subst hD; exact s86
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 6516657401086590414997754483407285570220590043
                · rw [if_pos h16]
                  by_cases hD : r = 3001774525910409740934769640881652035399940921
                  · rw [if_pos hD]; subst hD; exact s87
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 6516657401086590414997754483407285570220590043
                  · rw [if_pos hD]; subst hD; exact s88
                  · rw [if_neg hD]; rfl
  · rw [if_neg h2]
    by_cases h4 : r < 286290804507235143876913332346546980790636177274183676277585587
    · rw [if_pos h4]
      by_cases h6 : r < 537188476781887944606581083514938217731158200801110291
      · rw [if_pos h6]
        by_cases h8 : r < 54628902121015666555161264289276928035233820317041
        · rw [if_pos h8]
          by_cases h10 : r < 925913595271451975511207869309778441275149496899
          · rw [if_pos h10]
            by_cases h12 : r < 177104697028714174715151408812017470088596514339
            · rw [if_pos h12]
              by_cases h14 : r < 80115148878605853984463963586097401564132428563
              · rw [if_pos h14]
                by_cases hD : r = 26705049626201951328154654528699133854710809521
                · rw [if_pos hD]; subst hD; exact s89
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 80115148878605853984463963586097401564132428563
                · rw [if_pos hD]; subst hD; exact s90
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 384482786664108834484867514521029848643014812537
              · rw [if_pos h14]
                by_cases hD : r = 177104697028714174715151408812017470088596514339
                · rw [if_pos hD]; subst hD; exact s91
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 531314091086142524145454226436052410265789543017
                · rw [if_pos h16]
                  by_cases hD : r = 384482786664108834484867514521029848643014812537
                  · rw [if_pos hD]; subst hD; exact s92
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 531314091086142524145454226436052410265789543017
                  · rw [if_pos hD]; subst hD; exact s93
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 6030294711987791635213603393961820219988534983051
            · rw [if_pos h12]
              by_cases h14 : r < 2010098237329263878404534464653940073329511661017
              · rw [if_pos h14]
                by_cases hD : r = 925913595271451975511207869309778441275149496899
                · rw [if_pos hD]; subst hD; exact s94
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 2777740785814355926533623607929335323825448490697
                · rw [if_pos h16]
                  by_cases hD : r = 2010098237329263878404534464653940073329511661017
                  · rw [if_pos hD]; subst hD; exact s95
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 2777740785814355926533623607929335323825448490697
                  · rw [if_pos hD]; subst hD; exact s96
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 13330731240089533826502744212098623166269404690203
              · rw [if_pos h14]
                by_cases hD : r = 6030294711987791635213603393961820219988534983051
                · rw [if_pos hD]; subst hD; exact s97
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 39992193720268601479508232636295869498808214070609
                · rw [if_pos h16]
                  by_cases hD : r = 13330731240089533826502744212098623166269404690203
                  · rw [if_pos hD]; subst hD; exact s98
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 39992193720268601479508232636295869498808214070609
                  · rw [if_pos hD]; subst hD; exact s99
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 9104889436981151603501374296863359622562003403408649
          · rw [if_pos h10]
            by_cases h12 : r < 632398985570401699274154974738578675390927106382017
            · rw [if_pos h12]
              by_cases h14 : r < 118595796002426568825867533414582464326441188000003
              · rw [if_pos h14]
                by_cases hD : r = 54628902121015666555161264289276928035233820317041
                · rw [if_pos hD]; subst hD; exact s100
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 118595796002426568825867533414582464326441188000003
                · rw [if_pos hD]; subst hD; exact s101
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 786513143165282495763661908513818766809894876721977
              · rw [if_pos h14]
                by_cases hD : r = 632398985570401699274154974738578675390927106382017
                · rw [if_pos hD]; subst hD; exact s102
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 1372897096095887228950297039358641070084056464474611
                · rw [if_pos h16]
                  by_cases hD : r = 786513143165282495763661908513818766809894876721977
                  · rw [if_pos hD]; subst hD; exact s103
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 1372897096095887228950297039358641070084056464474611
                  · rw [if_pos hD]; subst hD; exact s104
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 111934620445961100771525430528728425544194097829617009
            · rw [if_pos h12]
              by_cases h14 : r < 37311540148653700257175143509576141848064699276539003
              · rw [if_pos h14]
                by_cases hD : r = 9104889436981151603501374296863359622562003403408649
                · rw [if_pos hD]; subst hD; exact s105
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 81000928669657346508067525322159823134959331404002049
                · rw [if_pos h16]
                  by_cases hD : r = 37311540148653700257175143509576141848064699276539003
                  · rw [if_pos hD]; subst hD; exact s106
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 81000928669657346508067525322159823134959331404002049
                  · rw [if_pos hD]; subst hD; exact s107
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 243002786008972039524202575966479469404877994212006147
              · rw [if_pos h14]
                by_cases hD : r = 111934620445961100771525430528728425544194097829617009
                · rw [if_pos hD]; subst hD; exact s108
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 533258177291558993207950776701040946114054380283000499
                · rw [if_pos h16]
                  by_cases hD : r = 243002786008972039524202575966479469404877994212006147
                  · rw [if_pos hD]; subst hD; exact s109
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 533258177291558993207950776701040946114054380283000499
                  · rw [if_pos hD]; subst hD; exact s110
                  · rw [if_neg hD]; rfl
      · rw [if_neg h6]
        by_cases h8 : r < 8354489991397726351201100057135126681372713055359560881027
        · rw [if_pos h8]
          by_cases h10 : r < 94386697380605941797807287476084247462187625310091088323
          · rw [if_pos h10]
            by_cases h12 : r < 2808452413855914717109354861746471364944103924359642931
            · rw [if_pos h12]
              by_cases h14 : r < 1611565430345663833819743250544814653193474602403330873
              · rw [if_pos h14]
                by_cases hD : r = 537188476781887944606581083514938217731158200801110291
                · rw [if_pos hD]; subst hD; exact s111
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 1611565430345663833819743250544814653193474602403330873
                · rw [if_pos hD]; subst hD; exact s112
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 8425357241567744151328064585239414094832311773078928793
              · rw [if_pos h14]
                by_cases hD : r = 2808452413855914717109354861746471364944103924359642931
                · rw [if_pos hD]; subst hD; exact s113
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 31462232460201980599269095825361415820729208436697029441
                · rw [if_pos h16]
                  by_cases hD : r = 8425357241567744151328064585239414094832311773078928793
                  · rw [if_pos hD]; subst hD; exact s114
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 31462232460201980599269095825361415820729208436697029441
                  · rw [if_pos hD]; subst hD; exact s115
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 364215335090134792361030380486810966195899141733289340817
            · rw [if_pos h12]
              by_cases h14 : r < 141601525277927565274594916222629265785978187378975608153
              · rw [if_pos h14]
                by_cases hD : r = 94386697380605941797807287476084247462187625310091088323
                · rw [if_pos hD]; subst hD; exact s116
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 165698692417498968309451936843041810531702131537218932929
                · rw [if_pos h16]
                  by_cases hD : r = 141601525277927565274594916222629265785978187378975608153
                  · rw [if_pos hD]; subst hD; exact s117
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 165698692417498968309451936843041810531702131537218932929
                  · rw [if_pos hD]; subst hD; exact s118
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 424804575833782695823784748667887797357934562136926824459
              · rw [if_pos h14]
                by_cases hD : r = 364215335090134792361030380486810966195899141733289340817
                · rw [if_pos hD]; subst hD; exact s119
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 1918172998663589751785689370572839942256822980337636121873
                · rw [if_pos h16]
                  by_cases hD : r = 424804575833782695823784748667887797357934562136926824459
                  · rw [if_pos hD]; subst hD; exact s120
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 1918172998663589751785689370572839942256822980337636121873
                  · rw [if_pos hD]; subst hD; exact s121
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 5706116664124647097870351339023291523377563016810580081741441
          · rw [if_pos h10]
            by_cases h12 : r < 112344190896224652690033613803296870565339725859045868029323
            · rw [if_pos h12]
              by_cases h14 : r < 21488704770317952749300792448721847005558049362264071108203
              · rw [if_pos h14]
                by_cases hD : r = 8354489991397726351201100057135126681372713055359560881027
                · rw [if_pos hD]; subst hD; exact s122
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 96713841764824527082548327780055788531823101979840340368499
                · rw [if_pos h16]
                  by_cases hD : r = 21488704770317952749300792448721847005558049362264071108203
                  · rw [if_pos hD]; subst hD; exact s123
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 96713841764824527082548327780055788531823101979840340368499
                  · rw [if_pos hD]; subst hD; exact s124
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 113172206921151795355355672863797556593152555839920531190507
              · rw [if_pos h14]
                by_cases hD : r = 112344190896224652690033613803296870565339725859045868029323
                · rw [if_pos hD]; subst hD; exact s125
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 1617462172357260699869566849415519665483820210588608340551331
                · rw [if_pos h16]
                  by_cases hD : r = 113172206921151795355355672863797556593152555839920531190507
                  · rw [if_pos hD]; subst hD; exact s126
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 1617462172357260699869566849415519665483820210588608340551331
                  · rw [if_pos hD]; subst hD; exact s127
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 76731082382121437787292958227651762596127032761728327864027609
            · rw [if_pos h12]
              by_cases h14 : r < 6628307262877254508711983214394515363355043825683706213730057
              · rw [if_pos h14]
                by_cases hD : r = 5706116664124647097870351339023291523377563016810580081741441
                · rw [if_pos hD]; subst hD; exact s128
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 17118349992373941293611054017069874570132689050431740245224323
                · rw [if_pos h16]
                  by_cases hD : r = 6628307262877254508711983214394515363355043825683706213730057
                  · rw [if_pos hD]; subst hD; exact s129
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 17118349992373941293611054017069874570132689050431740245224323
                  · rw [if_pos hD]; subst hD; exact s130
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 95430268169078381292304444115515660263545392424727892092528529
              · rw [if_pos h14]
                by_cases hD : r = 76731082382121437787292958227651762596127032761728327864027609
                · rw [if_pos hD]; subst hD; exact s131
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 230193247146364313361878874682955287788381098285184983592082827
                · rw [if_pos h16]
                  by_cases hD : r = 95430268169078381292304444115515660263545392424727892092528529
                  · rw [if_pos hD]; subst hD; exact s132
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 230193247146364313361878874682955287788381098285184983592082827
                  · rw [if_pos hD]; subst hD; exact s133
                  · rw [if_neg hD]; rfl
    · rw [if_neg h4]
      by_cases h6 : r < 1416282503011451609212442703924773826915729619742841310349914154999803236697
      · rw [if_pos h6]
        by_cases h8 : r < 20104776112234139180935417414421797770152254925705221492593383260633
        · rw [if_pos h8]
          by_cases h10 : r < 25340580052717850238946289459200495061012590685411903917943784563
          · rw [if_pos h10]
            by_cases h12 : r < 1104726663720009058010914158150799931525449203832019496596559073
            · rw [if_pos h12]
              by_cases h14 : r < 429501356825726275236377787444076187474789672634100066405826857
              · rw [if_pos h14]
                by_cases hD : r = 286290804507235143876913332346546980790636177274183676277585587
                · rw [if_pos hD]; subst hD; exact s134
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 429501356825726275236377787444076187474789672634100066405826857
                · rw [if_pos hD]; subst hD; exact s135
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 1288504070477178825709133362332228562424369017902300199217480571
              · rw [if_pos h14]
                by_cases hD : r = 1104726663720009058010914158150799931525449203832019496596559073
                · rw [if_pos hD]; subst hD; exact s136
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 4527133860545164829450284535431453993171494932941971343977628931
                · rw [if_pos h16]
                  by_cases hD : r = 1288504070477178825709133362332228562424369017902300199217480571
                  · rw [if_pos hD]; subst hD; exact s137
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 4527133860545164829450284535431453993171494932941971343977628931
                  · rw [if_pos hD]; subst hD; exact s138
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 340758917156510833575176566346132165595800930944156296484633614587
            · rw [if_pos h12]
              by_cases h14 : r < 65178873159480534422643935330897195960001503026089150299196985307
              · rw [if_pos h14]
                by_cases hD : r = 25340580052717850238946289459200495061012590685411903917943784563
                · rw [if_pos hD]; subst hD; exact s139
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 293349426711971045986446028824304036045281346409090345355179743331
                · rw [if_pos h16]
                  by_cases hD : r = 65178873159480534422643935330897195960001503026089150299196985307
                  · rw [if_pos hD]; subst hD; exact s140
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 293349426711971045986446028824304036045281346409090345355179743331
                  · rw [if_pos hD]; subst hD; exact s141
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 17180986291011595247297414880185941771698517100715832763969498338481
              · rw [if_pos h14]
                by_cases hD : r = 340758917156510833575176566346132165595800930944156296484633614587
                · rw [if_pos hD]; subst hD; exact s142
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 17307616176006291713200315700633938126671599438136330375955604856529
                · rw [if_pos h16]
                  by_cases hD : r = 17180986291011595247297414880185941771698517100715832763969498338481
                  · rw [if_pos hD]; subst hD; exact s143
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 17307616176006291713200315700633938126671599438136330375955604856529
                  · rw [if_pos hD]; subst hD; exact s144
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 11734613636760919553904134363166998230070087179788913777791167365182523
          · rw [if_pos h10]
            by_cases h12 : r < 232738340417896899331845594814408269101932035834858750499004758762921
            · rw [if_pos h12]
              by_cases h14 : r < 51922848528018875139600947101901814380014798314408991127866814569587
              · rw [if_pos h14]
                by_cases hD : r = 20104776112234139180935417414421797770152254925705221492593383260633
                · rw [if_pos hD]; subst hD; exact s145
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 51922848528018875139600947101901814380014798314408991127866814569587
                · rw [if_pos hD]; subst hD; exact s146
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 1013678191169684119590547477930970564530212508942234133074200401970379
              · rw [if_pos h14]
                by_cases hD : r = 232738340417896899331845594814408269101932035834858750499004758762921
                · rw [if_pos hD]; subst hD; exact s147
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 3041034573509052358771642433792911693590637526826702399222601205911137
                · rw [if_pos h16]
                  by_cases hD : r = 1013678191169684119590547477930970564530212508942234133074200401970379
                  · rw [if_pos hD]; subst hD; exact s148
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 3041034573509052358771642433792911693590637526826702399222601205911137
                  · rw [if_pos hD]; subst hD; exact s149
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 692342204568894253680343927426852895574135143607545912889678874545768857
            · rw [if_pos h12]
              by_cases h14 : r < 13731562084655917060578890094050087877013990114256666279441280767012339
              · rw [if_pos h14]
                by_cases hD : r = 11734613636760919553904134363166998230070087179788913777791167365182523
                · rw [if_pos hD]; subst hD; exact s150
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 35203840910282758661712403089500994690210261539366741333373502095547569
                · rw [if_pos h16]
                  by_cases hD : r = 13731562084655917060578890094050087877013990114256666279441280767012339
                  · rw [if_pos hD]; subst hD; exact s151
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 35203840910282758661712403089500994690210261539366741333373502095547569
                  · rw [if_pos hD]; subst hD; exact s152
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 24004788186634773037499028880080912320605586775302395090676511101691580283
              · rw [if_pos h14]
                by_cases hD : r = 692342204568894253680343927426852895574135143607545912889678874545768857
                · rw [if_pos hD]; subst hD; exact s153
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 52112835007321349344649852594718712817721019415861141748856599305832076289
                · rw [if_pos h16]
                  by_cases hD : r = 24004788186634773037499028880080912320605586775302395090676511101691580283
                  · rw [if_pos hD]; subst hD; exact s154
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 52112835007321349344649852594718712817721019415861141748856599305832076289
                  · rw [if_pos hD]; subst hD; exact s155
                  · rw [if_neg hD]; rfl
      · rw [if_neg h6]
        by_cases h8 : r < 49729625716039229795275100187620474127181407163987861053303060648734009481902862841
        · rw [if_pos h8]
          by_cases h10 : r < 49185810994414649953835510175285789344920847302594607540796171247366047999867
          · rw [if_pos h10]
            by_cases h12 : r < 9223971796295878834003023909265212168736620436607422089547618077132277503153
            · rw [if_pos h12]
              by_cases h14 : r < 3074657265431959611334341303088404056245540145535807363182539359044092501051
              · rw [if_pos h14]
                by_cases hD : r = 1416282503011451609212442703924773826915729619742841310349914154999803236697
                · rw [if_pos hD]; subst hD; exact s156
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 3074657265431959611334341303088404056245540145535807363182539359044092501051
                · rw [if_pos hD]; subst hD; exact s157
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 16395270331471549984611836725095263114973615767531535846932057082455349333289
              · rw [if_pos h14]
                by_cases hD : r = 9223971796295878834003023909265212168736620436607422089547618077132277503153
                · rw [if_pos hD]; subst hD; exact s158
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 35593066310000481602395849322192880854503456261033159814469057325883308105387
                · rw [if_pos h16]
                  by_cases hD : r = 16395270331471549984611836725095263114973615767531535846932057082455349333289
                  · rw [if_pos hD]; subst hD; exact s159
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 35593066310000481602395849322192880854503456261033159814469057325883308105387
                  · rw [if_pos hD]; subst hD; exact s160
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 72810579379266807899377891929166140742578927033657190414792182501806748875406827
            · rw [if_pos h12]
              by_cases h14 : r < 967320949556821449092098366780620523783443330284360614968991367864865610664051
              · rw [if_pos h14]
                by_cases hD : r = 49185810994414649953835510175285789344920847302594607540796171247366047999867
                · rw [if_pos hD]; subst hD; exact s161
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 2099990912290028414541355110009379970415703919400956429053674382227115178217833
                · rw [if_pos h16]
                  by_cases hD : r = 967320949556821449092098366780620523783443330284360614968991367864865610664051
                  · rw [if_pos hD]; subst hD; exact s162
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 2099990912290028414541355110009379970415703919400956429053674382227115178217833
                  · rw [if_pos hD]; subst hD; exact s163
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 4295824183376741666063295623820802303812156694985774234472738767606598183649002793
              · rw [if_pos h14]
                by_cases hD : r = 72810579379266807899377891929166140742578927033657190414792182501806748875406827
                · rw [if_pos hD]; subst hD; exact s164
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 12887472550130224998189886871462406911436470084957322703418216302819794550947008379
                · rw [if_pos h16]
                  by_cases hD : r = 4295824183376741666063295623820802303812156694985774234472738767606598183649002793
                  · rw [if_pos hD]; subst hD; exact s165
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 12887472550130224998189886871462406911436470084957322703418216302819794550947008379
                  · rw [if_pos hD]; subst hD; exact s166
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 8834350927368083986380382766994863615168641678688458073582986358877913681666296705391476979
          · rw [if_pos h10]
            by_cases h12 : r < 2934047917246314557921230911069607973503703022675283802144880578275306559432268907619
            · rw [if_pos h12]
              by_cases h14 : r < 149188877148117689385825300562861422381544221491963583159909181946202028445708588523
              · rw [if_pos h14]
                by_cases hD : r = 49729625716039229795275100187620474127181407163987861053303060648734009481902862841
                · rw [if_pos hD]; subst hD; exact s167
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 2912581174134406617758648715912256658026190323944514161124219045782781533658789439491
                · rw [if_pos h16]
                  by_cases hD : r = 149188877148117689385825300562861422381544221491963583159909181946202028445708588523
                  · rw [if_pos hD]; subst hD; exact s168
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 2912581174134406617758648715912256658026190323944514161124219045782781533658789439491
                  · rw [if_pos hD]; subst hD; exact s169
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 8737743522403219853275946147736769974078570971833542483372657137348344600976368318473
              · rw [if_pos h14]
                by_cases hD : r = 2934047917246314557921230911069607973503703022675283802144880578275306559432268907619
                · rw [if_pos hD]; subst hD; exact s170
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 1989292941933799719929157072968071297431887991254103172047841608269639787488953187172353
                · rw [if_pos h16]
                  by_cases hD : r = 8737743522403219853275946147736769974078570971833542483372657137348344600976368318473
                  · rw [if_pos hD]; subst hD; exact s171
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 1989292941933799719929157072968071297431887991254103172047841608269639787488953187172353
                  · rw [if_pos hD]; subst hD; exact s172
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 6033861683392401362697801429857491849160182266544216864257179683113615044578080649782378776657
            · rw [if_pos h12]
              by_cases h14 : r < 26503052782104251959141148300984590845505925036065374220748959076633741044998890116174430937
              · rw [if_pos h14]
                by_cases hD : r = 8834350927368083986380382766994863615168641678688458073582986358877913681666296705391476979
                · rw [if_pos hD]; subst hD; exact s173
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 521226704714716955196442583252696953294949859042619026341396195173796907218311505618097141761
                · rw [if_pos h16]
                  by_cases hD : r = 26503052782104251959141148300984590845505925036065374220748959076633741044998890116174430937
                  · rw [if_pos hD]; subst hD; exact s174
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 521226704714716955196442583252696953294949859042619026341396195173796907218311505618097141761
                  · rw [if_pos hD]; subst hD; exact s175
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 355997839320151680399170284361592019100450753726108794991173601303703287630106758337160347822763
              · rw [if_pos h14]
                by_cases hD : r = 6033861683392401362697801429857491849160182266544216864257179683113615044578080649782378776657
                · rw [if_pos hD]; subst hD; exact s176
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468289
                · rw [if_pos h16]
                  by_cases hD : r = 355997839320151680399170284361592019100450753726108794991173601303703287630106758337160347822763
                  · rw [if_pos hD]; subst hD; exact s177
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468289
                  · rw [if_pos hD]; subst hD; exact s178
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

private theorem quietBlock (pos : Fin primes.length → Fin 319) :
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

theorem obstruction (primes_prime : ∀ p ∈ primes, Nat.Prime p) (d : Fin 319 → ℕ) (hprod : (∏ i, d i) = total)
    (xs : ∀ q ∈ ({3,5,11,13,19} : Finset ℕ), ∃ x : Fin 319 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i+1) + 1 = (d i : ZMod q) * x i)) : False := by
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes primes_prime d (hprod.trans (by decide +kernel))
  obtain ⟨t, ht, hquiet⟩ := quietBlock pos
  let s : Fin 319 := ⟨17*t, by omega⟩
  let idx (j : ℕ) : Fin 319 := ⟨(17*t+j)%319, Nat.mod_lt _ (by decide)⟩
  have quiet (j : ℕ) (hj : j < 17) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 17*t+j := by
        change ((17*t+j)%319) = _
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
      change (17*t+(i+1))%319 = ((17*t+i)%319+1)%319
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
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k 319, d (idx j)
  have rzero : rem 0 = total := by
    change (∏ j ∈ Finset.Ico 0 319, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin 319, d (s+j) := by rfl
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  have trace (k : ℕ) (hk : k ≤ 319) : allowed (rem k) (X k) := by
    induction k with
    | zero => simpa [rzero,seed] using initial
    | succ k ih =>
      have hk' : k < 319 := by omega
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
  have last := trace 319 (by omega)
  have endx : X 319 = X 0 := by simp [X,idx]
  have endr : rem 319 = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact final_bad last

end Case319

end CountsH1


theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 :=
  CountsH1.join (CountsH1.Case207.obstruction (CountsH1.certified (by decide))) (CountsH1.Case319.obstruction (CountsH1.certified (by decide)))
