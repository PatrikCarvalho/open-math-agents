import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Squarefree fixed points with 253 prime factors

For these counts `2^r + 1` has the following prime factors, counted with
multiplicity:

* 253: 3, 683, 4049, 85009, 2796203, 31797547, 81776791273, 2822551529460330847604262086149015242689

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

namespace CountsH2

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

theorem join (h253 : MultiplierTest 253) :
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro n hs hcard
  rcases hcard with hcard
  · exact fixed_point_impossible (by decide) h253 hs hcard

end CountsH2
namespace CountsH2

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
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨4049, 3, [2, 2, 2, 2, 11, 23]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨85009, 13, [2, 2, 2, 2, 3, 7, 11, 23]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨2796203, 5, [2, 23, 89, 683]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨349, 2, [2, 2, 3, 29]⟩,
  ⟨3491, 2, [2, 5, 349]⟩,
  ⟨20947, 3, [2, 3, 3491]⟩,
  ⟨31797547, 3, [2, 3, 11, 23, 20947]⟩,
  ⟨1151, 17, [2, 5, 5, 23]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨11701, 6, [2, 2, 3, 3, 5, 5, 13]⟩,
  ⟨81776791273, 5, [2, 2, 2, 3, 11, 23, 1151, 11701]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨773, 2, [2, 2, 193]⟩,
  ⟨4268507, 2, [2, 11, 251, 773]⟩,
  ⟨271, 6, [2, 3, 3, 3, 5]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨2662501, 2, [2, 2, 3, 5, 5, 5, 5, 5, 71]⟩,
  ⟨15975007, 3, [2, 3, 2662501]⟩,
  ⟨17316907589, 2, [2, 2, 271, 15975007]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨11411, 7, [2, 5, 7, 163]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨3769, 7, [2, 2, 2, 3, 157]⟩,
  ⟨4481, 3, [2, 2, 2, 2, 2, 2, 2, 5, 7]⟩,
  ⟨53773, 2, [2, 2, 3, 4481]⟩,
  ⟨2026704371, 2, [2, 5, 3769, 53773]⟩,
  ⟨1202589626029013, 2, [2, 2, 13, 11411, 2026704371]⟩,
  ⟨2822551529460330847604262086149015242689, 3, [2, 2, 2, 2, 2, 2, 11, 23, 37, 53, 4268507, 17316907589, 1202589626029013]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem certificates_valid : checkAll certificates [] = true := by decide +kernel
theorem certified {factors : List ℕ}
    (h : factors.all (fun p => (certificates.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound certificates [] (by simp) certificates_valid
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)


end CountsH2

namespace CountsH2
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

namespace Case253

private abbrev primes : List ℕ := [3, 683, 4049, 85009, 2796203, 31797547, 81776791273, 2822551529460330847604262086149015242689]
private abbrev total : ℕ := 2^253+1

private def divisors : List ℕ := [1, 3, 683, 2049, 4049, 12147, 85009, 255027, 2765467, 2796203, 8296401, 8388609, 31797547, 58061147, 95392641, 174183441, 344201441, 1032604323, 1909806649, 5729419947, 11321825947, 21717724601, 33965477841, 65153173803, 81776791273, 128748267803, 235089584203, 237702420827, 245330373819, 386244803409, 705268752609, 713107262481, 2703077672923, 7732807121801, 8109233018769, 23198421365403, 55853548439459, 87935066909449, 88912396314041, 162350753424841, 167560645318377, 263805200728347, 266737188942123, 331114227864377, 487052260274523, 962457101928523, 993342683593131, 1846202050606409, 2887371305785569, 5538606151819227, 6951763249326457, 10944761497665227, 20855289747979371, 32834284492995681, 60727166682490003, 182181500047470009, 226151017631369491, 228664509087936419, 360006292675552009, 657358200617181209, 678453052894108473, 685993527263809257, 1080018878026656027, 1972074601851543627, 2600301364012407331, 4748054299289970131, 7475272102905350041, 7558353898260311369, 7800904092037221993, 14244162897869910393, 22425816308716050123, 22675061694780934107, 28147689396522824393, 84443068189568473179, 156177859707060574177, 245884297897402022147, 468533579121181722531, 737652893692206066441, 925862597297054560531, 1776005831620474207073, 2777587791891163681593, 5162355712511792665027, 5328017494861422621219, 10528620222886237283219, 15487067137535377995081, 19224871857825089060419, 19438541253056387042771, 30603774934056000733081, 31585860668658711849657, 57674615573475267181257, 58315623759169161128313, 91811324802168002199243, 221049018653330734800979, 632364153953888264842673, 663147055959992204402937, 1897092461861664794528019, 7191047612231300064438577, 7270970474955585416164193, 13276523675837512350212593, 20902378279960248500694323, 21573142836693900193315731, 21812911424866756248492579, 39829571027512537050637779, 62707134839880745502082969, 78706653533625311136179779, 150976479740224891869068657, 236119960600875933408539337, 452929439220674675607205971, 895027476527336145209163971, 2685082429582008435627491913, 4966072834394664839240143819, 14898218503183994517720431457, 29440159453095165350048817457, 53756644363466087506010789057, 88320478359285496050146452371, 161269933090398262518032367171, 611303766468170587177858992193, 618097929105499360642701882737, 1833911299404511761533576976579, 1854293787316498081928105648211, 20107628906463997934083342323131, 60322886719391993802250026969393, 422160885579056063318965385909371, 1266482656737168189956896157728113, 2502678514948166911242299923202113, 7508035544844500733726899769606339, 1709329425709598000378490847547043179, 5127988277128794001135472542641129537, 2822551529460330847604262086149015242689, 8467654588380992542812786258447045728067, 1927802694621405968913711004839777410756587, 5783408083864217906741133014519332232269761, 11428511142784879601949657186817362717647761, 34285533428354638805848971560452088152943283, 239942282967893265023990715681441636765749201, 719826848903679795071972147044324910297247603, 7805673110522072768131615858596258736153420763, 7892427054331565497063580458076134868652709867, 23417019331566218304394847575788776208460262289, 23677281162994696491190741374228404605958129601, 89750214917936754762246361084641361183119883883, 163880579267071100011385658810424637911006704283, 269250644753810264286739083253924083549359651649, 491641737801213300034156976431273913733020112849, 971526303736999830082138407794157187264518514849, 2914578911210999490246415223382471561793555544547, 5390527678108459234494425452866000115289800839161, 16171583034325377703483276358598000345869402517483, 31956437142988508697610437274750270083174822251483, 61299396788950803502614264620810049688070880692089, 95869311428965526092831311824250810249524466754449, 183898190366852410507842793862430149064212642076267, 230819207281964386058056912724195563875873792253097, 363398620202725920032335516031712871430452409842267, 663552465452370883946100532523409358901666145641867, 670927331461672051339877911160594149049298213083803, 692457621845893158174170738172586691627621376759291, 1090195860608177760097006548095138614291357229526801, 1990657396357112651838301597570228076704998436925601, 2012781994385016154019633733481782447147894639251409, 7629576019958885585583800909444277472815838209009947, 21826246568661151440467928658654434466808403597762889, 22888728059876656756751402728332832418447514627029841, 65478739705983454321403785975963303400425210793288667, 157649518573581675677652871390625570127221800108865251, 248201257598461803382085157449659891186998995922268361, 250959820204179507476457561603957428064323368673296249, 458243367388322011065136613322685803800670679536237449, 472948555720745027032958614171876710381665400326595753, 744603772795385410146255472348979673560996987766805083, 752879460612538522429372684811872284192970106019888747, 934586970284673799149072439620267838133412984832789753, 1374730102164966033195409839968057411402012038608712347, 2716584765088310135875165662289245709500608464776318347, 2803760910854021397447217318860803514400238954498369259, 5211000421631918854953736021150441513933217496753793801, 8149754295264930407625496986867737128501825394328955041, 15633001264895756564861208063451324541799652490261381403, 19621709991832510494409360093771140689524155205643522873, 30892153304813527736028809882339879487431328908281275403, 58865129975497531483228080281313422068572465616930568619, 92676459914440583208086429647019638462293986724843826209, 171405557199454603606420514575502923367932860803861338067, 514216671598363810819261543726508770103798582411584014201, 638322900704432204818816476260642933445121068640795401299, 645417359859450662188696913530133808296409925519486590691, 1016136312006722825772176666934423626232445319758176512201, 1855427394555315822802738147343554819588915581442225431001, 1914968702113296614456449428781928800335363205922386203897, 1936252079578351986566090740590401424889229776558459772073, 3048408936020168477316530000803270878697335959274529536603, 5566282183665947468408214442030664458766746744326676293003, 7339484592051004818007209411022506479534599075236087753059, 13401627924421604667681592944045689090944998005454526122259, 21099340707187639443707677149638137689915597644356111100249, 21333843355737095751066180854390817002320065247548240831241, 22018453776153014454021628233067519438603797225708263259177, 40204883773264814003044778832137067272834994016363578366777, 63298022121562918331123031448914413069746792933068333300747, 64001530067211287253198542563172451006960195742644722493723, 79448303756929834991863499019679348651883304427650624112777, 238344911270789504975590497059038045955649913282951872338331, 440820056784004802274879991941081391066447979129809341441953, 694021101100591690002396663516211336716760153394834557833283, 1322460170352014406824639975823244173199343937389428024325859, 2082063303301775070007189990548634010150280460184503673499849, 2613294890070915731202033802883511789792163788428401205707859, 5012867976370836290698924027728371925522131168386247935339297, 7839884670212747193606101408650535369376491365285203617123577, 14571015011968436397978201523548928012584604564075448487737603, 15038603929112508872096772083185115776566393505158743806017891, 29717573113214518508111190905230128735635591655630919312135891, 43713045035905309193934604570646784037753813692226345463212809, 54263191465983077299442769830440995129236296924085376269026691, 54866284344292041341998935922283144909469511358486035588051219, 86380731747379500696066966279428418042393944187322827125694809, 89152719339643555524333572715690386206906774966892757936407673, 162789574397949231898328309491322985387708890772256128807080073, 164598853032876124025996807766849434728408534075458106764153657, 259142195242138502088200898838285254127181832561968481377084427, 623922245685663868573974864821612253318756732786744583799792531, 1784880409918435444410989087369438552428047867496598023498467697, 1871766737056991605721924594464836759956270198360233751399377593, 5354641229755306333232967262108315657284143602489794070495403091, 20297102436325516141039943388272177926439109100795917890188813553, 20522688834746795825126212976729365685594084537972374283366834977, 37473672207151464236585273234919387973167676257845962306638982577, 58998039783460198975413737968849609522955063879941490926849554547, 60891307308976548423119830164816533779317327302387753670566440659, 61568066504240387475378638930188097056782253613917122850100504931, 112421016621454392709755819704758163919503028773537886919916947731, 176994119350380596926241213906548828568865191639824472780548663641, 222153585310038475393753691549324453738442051490509958096019385731, 426138893803308422236024832673161169016710848493346550735258298673, 666460755930115426181261074647973361215326154471529874288058157193, 1278416681409925266708074498019483507050132545480039652205774896019, 2526261172781253003856024227662708013687646011053528819805359958019, 7578783518343759011568072682988124041062938033160586459416079874057, 14016996474132061548561203463106156763260759739435131635539548289291, 42050989422396184645683610389318470289782279218305394906618644867873, 83096367091889776295936036342777201660970448294250143473352314821873, 151730898766756278693933771328188601903355921168018301379581240454273, 249289101275669328887808109028331604982911344882750430420056944465619, 455192696300268836081801313984565805710067763504054904138743721362819, 1725436381009595801633664547493629573348662225549560183927060851326977, 1744613255152990366298154238938786647566667532488493565454731274559793, 5176309143028787404900993642480888720045986676648680551781182553980931, 5233839765458971098894462716816359942700002597465480696364193823679379, 56754818723760717210124312822116828734442816184972847992299631023339259, 170264456171282151630372938466350486203328448554918543976898893070017777, 1191570853269492420181639345195191280288033924689641105205581460524338619, 3574712559808477260544918035585573840864101774068923315616744381573015857, 7063939070114457993141226513463147135997436839045910446526206930692601857, 21191817210343373979423679540389441407992310517137731339578620792077805571, 4824670384888174809315457708695329493886249361068356834977399333663047068331, 14474011154664524427946373126085988481658748083205070504932198000989141204993]

set_option maxRecDepth 100000 in
private def t0 : Tree :=
  (.node 23051 (.node 11939 (.node 6380 (.node 4175 (.node 3365 (.node 2789 (.node 2534 (.leaf [2330,2336,2339,2360,2369,2375,2420,2429,2450,2504,2525,2531]) (.leaf [2534,2540,2549,2594,2615,2690,2699,2750,2756,2759,2780,2786])) (.node 2990 (.leaf [2789,2834,2855,2861,2870,2879,2915,2921,2924,2945,2951,2954]) (.leaf [2990,2999,3020,3029,3080,3089,3110,3116,3119,3320,3329,3359]))) (.node 3776 (.node 3581 (.leaf [3365,3374,3410,3416,3419,3440,3485,3491,3494,3524,3530,3575]) (.leaf [3581,3584,3605,3611,3650,3680,3686,3689,3695,3740,3749,3770])) (.node 4016 (.leaf [3776,3779,3824,3851,3854,3860,3911,3935,3944,3980,3989,4010]) (.leaf [4016,4019,4025,4070,4076,4079,4100,4106,4109,4145,4151,4154])))) (.node 5144 (.node 4685 (.node 4514 (.leaf [4175,4184,4196,4235,4241,4244,4265,4274,4475,4484,4505,4511]) (.leaf [4514,4520,4526,4529,4565,4571,4595,4601,4640,4646,4649,4670])) (.node 4904 (.leaf [4685,4691,4739,4760,4766,4769,4814,4844,4850,4856,4895,4901]) (.leaf [4904,4934,4970,4979,5000,5015,5024,5060,5066,5090,5099,5135]))) (.node 5729 (.node 5504 (.leaf [5144,5165,5174,5180,5225,5231,5255,5261,5465,5471,5474,5495]) (.leaf [5504,5510,5519,5564,5585,5639,5660,5666,5669,5675,5681,5726])) (.node 5990 (.leaf [5729,5750,5756,5759,5846,5885,5891,5894,5915,5921,5924,5969]) (.node 6164 (.leaf [5990,5999,6014,6050,6059,6080,6086,6089,6131,6134,6155,6161]) (.leaf [6164,6170,6179,6215,6221,6224,6245,6251,6254,6299,6335,6341])))))) (.node 8984 (.node 7319 (.node 6950 (.node 6716 (.leaf [6380,6389,6410,6416,6419,6620,6629,6659,6665,6671,6674,6710]) (.leaf [6716,6719,6740,6785,6794,6815,6824,6839,6875,6884,6905,6911])) (.node 7124 (.leaf [6950,6956,6959,6980,6986,6989,7004,7040,7049,7076,7115,7121]) (.leaf [7124,7145,7154,7160,7166,7169,7205,7214,7235,7241,7280,7289]))) (.node 7901 (.node 7700 (.leaf [7319,7325,7334,7370,7376,7379,7406,7409,7619,7640,7661,7664]) (.leaf [7700,7706,7709,7730,7775,7781,7784,7805,7814,7820,7874,7895])) (.node 8225 (.leaf [7901,7979,7985,8030,8036,8060,8066,8105,8114,8144,8159,8204]) (.node 8471 (.leaf [8225,8231,8270,8276,8279,8300,8306,8309,8324,8369,8390,8444]) (.leaf [8471,8474,8480,8489,8525,8534,8774,8795,8855,8885,8966,8981]))))) (.node 10415 (.node 9875 (.node 9380 (.leaf [8984,9050,9101,9104,9146,9185,9221,9224,9299,9305,9314,9356]) (.leaf [9380,9386,9425,9476,9515,9524,9545,9551,9761,9785,9851,9854])) (.node 10139 (.leaf [9875,9881,9884,9926,9956,10016,10019,10040,10049,10085,10091,10094]) (.leaf [10139,10175,10211,10214,10259,10280,10289,10304,10340,10346,10370,10376]))) (.node 11111 (.node 10919 (.leaf [10415,10445,10454,10460,10469,10511,10535,10541,10544,10670,10676,10700]) (.leaf [10919,10940,10949,10955,10964,11000,11006,11009,11030,11036,11039,11105])) (.node 11285 (.leaf [11111,11114,11120,11129,11165,11171,11174,11201,11204,11249,11270,11279]) (.node 11525 (.leaf [11285,11330,11339,11360,11366,11369,11414,11444,11450,11459,11495,11504]) (.leaf [11525,11531,11570,11576,11606,11609,11615,11624,11666,11690,11696,11909]))))))) (.node 16400 (.node 14075 (.node 13055 (.node 12440 (.node 12185 (.leaf [11939,11954,11999,12020,12026,12065,12071,12074,12095,12104,12119,12164]) (.leaf [12185,12194,12260,12266,12281,12320,12326,12350,12359,12401,12425,12434])) (.node 12611 (.leaf [12440,12446,12449,12491,12494,12515,12521,12524,12569,12590,12596,12605]) (.leaf [12611,12650,12659,12680,12686,12725,12731,12755,12770,12776,12779,12845]))) (.node 13475 (.node 13265 (.leaf [13055,13064,13085,13091,13094,13100,13109,13154,13175,13184,13229,13259]) (.leaf [13265,13274,13319,13340,13346,13391,13394,13415,13421,13424,13430,13439])) (.node 13679 (.leaf [13475,13505,13511,13514,13580,13589,13595,13604,13646,13649,13670,13676]) (.leaf [13679,13715,13724,13745,13754,13760,13769,13811,13835,13844,14051,14054])))) (.node 15209 (.node 14585 (.node 14405 (.leaf [14075,14084,14135,14141,14144,14165,14210,14249,14300,14309,14336,14339]) (.leaf [14405,14411,14420,14429,14471,14474,14495,14501,14504,14540,14576,14579])) (.node 14804 (.leaf [14585,14594,14660,14669,14705,14714,14735,14741,14744,14750,14759,14795]) (.leaf [14804,14825,14831,14870,14879,14900,14909,14921,14924,14969,14990,14999]))) (.node 15629 (.node 15404 (.leaf [15209,15230,15236,15239,15245,15251,15254,15290,15296,15299,15326,15374]) (.leaf [15404,15410,15419,15461,15485,15494,15530,15539,15569,15581,15584,15620])) (.node 15815 (.leaf [15629,15650,15656,15659,15695,15701,15704,15725,15734,15740,15749,15785]) (.node 16199 (.leaf [15815,15821,15860,15866,15890,15896,15899,15914,15956,15959,15980,16190]) (.leaf [16199,16220,16229,16235,16244,16280,16289,16310,16364,16385,16391,16394])))))) (.node 18554 (.node 17399 (.node 16889 (.node 16715 (.leaf [16400,16454,16484,16559,16571,16619,16640,16646,16649,16685,16691,16694]) (.leaf [16715,16724,16730,16739,16775,16781,16784,16805,16814,16850,16859,16880])) (.node 17060 (.leaf [16889,16895,16901,16904,16940,16949,16970,16976,16979,17024,17045,17054]) (.leaf [17060,17066,17069,17114,17141,17345,17354,17375,17381,17384,17390,17396]))) (.node 17801 (.node 17606 (.leaf [17399,17435,17444,17465,17516,17519,17540,17546,17549,17555,17564,17600]) (.leaf [17606,17609,17630,17636,17684,17711,17720,17726,17765,17771,17774,17795])) (.node 18035 (.leaf [17801,17804,17840,17849,17870,17885,17891,17894,17930,17960,17966,18005]) (.node 18386 (.leaf [18035,18044,18050,18056,18059,18104,18125,18134,18344,18365,18374,18380]) (.leaf [18386,18389,18425,18431,18434,18455,18461,18464,18506,18509,18539,18551]))))) (.node 21800 (.node 19040 (.node 18869 (.leaf [18554,18596,18599,18620,18695,18704,18719,18785,18791,18839,18860,18866]) (.leaf [18869,18875,18884,18920,18929,18950,18956,18995,19001,19004,19031,19034])) (.node 19211 (.leaf [19040,19049,19091,19094,19115,19121,19160,19166,19169,19190,19199,19205]) (.leaf [19211,19214,19259,21644,21665,21674,21680,21689,21725,21734,21755,21764]))) (.node 22295 (.node 22064 (.leaf [21800,21809,21830,21839,21845,21896,21920,21929,21965,21974,22004,22055]) (.leaf [22064,22091,22094,22139,22160,22169,22175,22181,22184,22220,22250,22256])) (.node 22631 (.leaf [22295,22304,22325,22331,22334,22340,22349,22394,22415,22421,22424,22625]) (.node 22829 (.leaf [22631,22664,22670,22679,22715,22721,22724,22745,22751,22754,22799,22820]) (.leaf [22829,22835,22844,22886,22889,22910,22919,22961,22964,22985,22991,23000])))))))) (.node 32156 (.node 27500 (.node 25139 (.node 24065 (.node 23384 (.node 23216 (.leaf [23051,23054,23075,23084,23120,23129,23150,23159,23165,23171,23174,23210]) (.leaf [23216,23240,23246,23249,23285,23294,23315,23321,23324,23330,23339,23375])) (.node 23810 (.leaf [23384,23405,23411,23414,23456,23480,23489,23495,23504,23540,23576,23780]) (.leaf [23810,23819,23825,23834,23870,23900,23909,23945,23951,23984,23990,24035]))) (.node 24536 (.node 24320 (.leaf [24065,24074,24140,24149,24155,24164,24206,24236,24239,24275,24305,24311]) (.leaf [24320,24329,24371,24374,24395,24404,24440,24449,24470,24485,24491,24494])) (.node 24935 (.leaf [24536,24539,24566,24569,24770,24776,24809,24824,24860,24869,24890,24896]) (.leaf [24935,24941,24944,24965,24980,25031,25034,25055,25064,25100,25109,25130])))) (.node 26309 (.node 25631 (.node 25385 (.leaf [25139,25154,25199,25226,25229,25265,25274,25295,25304,25316,25319,25361]) (.leaf [25385,25391,25439,25460,25466,25475,25520,25529,25550,25556,25559,25625])) (.node 26051 (.leaf [25631,25640,25721,25724,25925,25931,25934,25955,25970,25979,26024,26045]) (.leaf [26051,26099,26120,26144,26189,26210,26216,26261,26264,26285,26294,26306]))) (.node 26924 (.node 26540 (.leaf [26309,26351,26354,26381,26384,26420,26450,26456,26459,26465,26474,26519]) (.leaf [26540,26546,26585,26594,26615,26624,26630,26675,26681,26684,26705,26711])) (.node 27110 (.leaf [26924,26954,26960,26969,27011,27014,27035,27041,27044,27080,27086,27089]) (.node 27296 (.leaf [27110,27119,27125,27134,27170,27176,27179,27200,27209,27251,27275,27284]) (.leaf [27296,27341,27365,27371,27374,27416,27419,27440,27446,27449,27455,27464])))))) (.node 29840 (.node 28490 (.node 28070 (.node 27695 (.leaf [27500,27530,27575,27581,27584,27611,27620,27626,27629,27665,27671,27674]) (.leaf [27695,27740,27746,27749,27776,27779,27785,27794,27830,27839,27860,27869])) (.node 28286 (.leaf [28070,28076,28100,28109,28115,28124,28160,28190,28196,28199,28244,28274]) (.leaf [28286,28289,28325,28331,28334,28355,28400,28409,28430,28439,28445,28454]))) (.node 29105 (.node 28739 (.leaf [28490,28496,28499,28520,28526,28529,28574,28610,28655,28664,28685,28730]) (.leaf [28739,28760,28769,28775,28829,28850,28856,28859,29060,29069,29090,29099])) (.node 29345 (.leaf [29105,29150,29156,29159,29180,29186,29189,29255,29261,29270,29315,29324]) (.node 29609 (.leaf [29345,29354,29390,29399,29420,29444,29486,29510,29519,29564,29585,29594]) (.leaf [29609,29645,29654,29675,29684,29720,29729,29756,29759,29765,29810,29819]))))) (.node 30830 (.node 30425 (.node 30224 (.leaf [29840,29846,29849,29894,29915,29924,29930,29975,29981,29984,30014,30215]) (.leaf [30224,30245,30254,30260,30269,30305,30314,30335,30341,30380,30389,30419])) (.node 30644 (.leaf [30425,30434,30476,30479,30500,30509,30554,30575,30584,30590,30599,30635]) (.leaf [30644,30665,30671,30674,30710,30740,30746,30749,30755,30761,30764,30806]))) (.node 31460 (.node 31001 (.leaf [30830,30836,30839,30875,30884,30905,30914,30920,30929,30971,30974,30995]) (.leaf [31001,31205,31214,31235,31259,31295,31304,31325,31334,31379,31415,31421])) (.node 31700 (.leaf [31460,31469,31496,31499,31541,31565,31571,31574,31586,31625,31631,31655]) (.node 31910 (.leaf [31700,31709,31730,31739,31754,31790,31799,31820,31826,31874,31895,31904]) (.leaf [31910,31916,31919,31955,31961,31964,31985,31991,32039,32075,32081,32129]))))))) (.node 36374 (.node 34274 (.node 33386 (.node 32735 (.node 32555 (.leaf [32156,32159,32369,32390,32399,32405,32414,32450,32456,32459,32486,32534]) (.leaf [32555,32561,32564,32570,32624,32645,32651,32654,32696,32699,32720,32729])) (.node 32909 (.leaf [32735,32741,32744,32786,32789,32810,32816,32855,32864,32885,32894,32900]) (.leaf [32909,32945,32981,33020,33050,33059,33065,33110,33119,33146,33149,33380]))) (.node 33809 (.node 33560 (.leaf [33386,33389,33395,33401,33404,33440,33449,33470,33515,33524,33551,33554]) (.leaf [33560,33569,33611,33614,33635,33641,33644,33680,33710,33731,33770,33776])) (.node 34040 (.leaf [33809,33854,33875,33881,33884,33890,33896,33899,33935,33944,34010,34019]) (.leaf [34040,34046,34100,34106,34109,34139,34175,34184,34205,34214,34229,34271])))) (.node 35264 (.node 34865 (.node 34631 (.leaf [34274,34295,34301,34304,34514,34541,34544,34550,34559,34601,34604,34625]) (.leaf [34631,34679,34700,34709,34715,34769,34790,34796,34799,34835,34841,34844])) (.node 35090 (.leaf [34865,34874,34889,34931,34934,34955,34961,34964,35000,35009,35030,35054]) (.leaf [35090,35096,35120,35126,35129,35171,35174,35195,35204,35210,35219,35255]))) (.node 35750 (.node 35591 (.leaf [35264,35285,35291,35294,35495,35501,35504,35525,35531,35534,35540,35549]) (.leaf [35591,35594,35615,35621,35624,35660,35666,35669,35690,35699,35705,35714])) (.node 35945 (.leaf [35750,35756,35759,35780,35786,35789,35855,35861,35864,35876,35915,35921]) (.node 36155 (.leaf [35945,35951,35999,36020,36029,36035,36044,36080,36086,36110,36116,36119]) (.leaf [36155,36164,36185,36194,36200,36206,36254,36275,36281,36284,36359,36365])))))) (.node 38825 (.node 37355 (.node 36980 (.node 36749 (.leaf [36374,36410,36440,36446,36449,36659,36680,36689,36695,36701,36704,36740]) (.leaf [36749,36770,36776,36815,36824,36854,36860,36869,36914,36935,36941,36944])) (.node 37109 (.leaf [36980,36986,36989,37010,37016,37019,37025,37034,37070,37076,37079,37106]) (.leaf [37109,37145,37154,37175,37184,37190,37199,37235,37265,37274,37319,37349]))) (.node 38006 (.node 37694 (.leaf [37355,37361,37364,37400,37406,37409,37430,37436,37649,37670,37679,37685]) (.leaf [37694,37766,37835,37850,37859,37895,37901,37904,37925,37931,37934,37970])) (.node 38234 (.leaf [38006,38015,38066,38090,38096,38099,38135,38144,38165,38174,38180,38189]) (.node 38426 (.leaf [38234,38255,38261,38264,38309,38330,38345,38354,38390,38396,38399,38420]) (.leaf [38426,38429,38474,38510,38519,38561,38564,38585,38591,38594,38795,38804]))))) (.node 39824 (.node 39215 (.node 39014 (.leaf [38825,38834,38840,38849,38894,38915,38924,38969,38990,38996,38999,39005]) (.leaf [39014,39059,39080,39086,39089,39125,39131,39134,39161,39164,39170,39179])) (.node 39485 (.leaf [39215,39221,39224,39245,39251,39254,39335,39344,39410,39416,39419,39464]) (.leaf [39485,39494,39500,39509,39545,39554,39575,39581,39584,39785,39794,39821]))) (.node 40325 (.node 40046 (.leaf [39824,39830,39836,39839,39875,39884,39905,39914,39956,39986,39995,40004]) (.leaf [40046,40049,40070,40076,40079,40115,40160,40241,40244,40280,40310,40319])) (.node 40499 (.leaf [40325,40334,40370,40376,40379,40400,40406,40409,40454,40475,40484,40490]) (.node 40700 (.leaf [40499,40541,40544,40565,40571,40574,40610,40619,40646,40649,40655,40664]) (.leaf [40700,40709,40730,40736,40739])))))))))

set_option maxRecDepth 100000 in
private def t1 : Tree :=
  (.node 22679 (.node 11485 (.node 6401 (.node 4160 (.node 3089 (.node 2711 (.node 2504 (.node 2413 (.leaf [2336,2339,2345,2351,2360,2366,2369,2375,2380,2384,2405,2411]) (.leaf [2413,2414,2429,2441,2444,2450,2456,2459,2465,2471,2474,2495])) (.node 2606 (.leaf [2504,2510,2516,2519,2525,2531,2534,2546,2549,2569,2585,2600]) (.leaf [2606,2609,2615,2624,2630,2636,2639,2660,2669,2681,2684,2699]))) (.node 2908 (.node 2789 (.leaf [2711,2714,2735,2740,2743,2744,2750,2759,2765,2771,2774,2780]) (.leaf [2789,2795,2800,2801,2804,2825,2846,2864,2870,2876,2899,2900])) (.node 3014 (.leaf [2908,2909,2924,2930,2939,2945,2959,2969,2990,2996,2999,3004]) (.leaf [3014,3020,3026,3029,3035,3041,3064,3070,3073,3074,3080,3086])))) (.node 3629 (.node 3449 (.node 3350 (.leaf [3089,3095,3104,3116,3119,3125,3131,3134,3320,3329,3341,3344]) (.leaf [3350,3359,3365,3374,3394,3403,3404,3419,3425,3434,3440,3446])) (.node 3539 (.leaf [3449,3464,3485,3491,3494,3500,3506,3509,3515,3521,3524,3536]) (.leaf [3539,3560,3565,3566,3568,3575,3584,3590,3599,3605,3620,3626]))) (.node 3866 (.node 3746 (.leaf [3629,3650,3659,3665,3671,3686,3701,3704,3725,3731,3733,3734]) (.leaf [3746,3749,3764,3770,3791,3815,3824,3830,3836,3839,3845,3854])) (.node 3989 (.leaf [3866,3869,3895,3896,3899,3905,3911,3920,3929,3944,3950,3980]) (.node 4076 (.leaf [3989,3994,3995,4001,4010,4019,4024,4034,4055,4063,4064,4070]) (.leaf [4076,4085,4091,4094,4100,4106,4109,4115,4121,4124,4154,4159])))))) (.node 5261 (.node 4720 (.node 4514 (.node 4259 (.leaf [4160,4166,4169,4175,4181,4184,4196,4199,4226,4228,4229,4244]) (.leaf [4259,4265,4274,4280,4289,4480,4481,4484,4489,4490,4496,4505])) (.node 4601 (.leaf [4514,4520,4526,4529,4558,4559,4565,4571,4574,4580,4586,4589]) (.leaf [4601,4604,4616,4655,4661,4664,4670,4676,4679,4685,4694,4715]))) (.node 4925 (.node 4783 (.leaf [4720,4723,4724,4730,4736,4739,4745,4751,4754,4760,4766,4775]) (.leaf [4783,4784,4805,4814,4820,4825,4826,4850,4856,4901,4904,4919])) (.node 5045 (.leaf [4925,4931,4934,4940,4949,4975,4976,4984,4994,5006,5009,5015]) (.node 5156 (.leaf [5045,5051,5054,5060,5066,5084,5090,5099,5111,5135,5141,5144]) (.leaf [5156,5174,5180,5185,5186,5209,5216,5218,5219,5234,5240,5255]))))) (.node 5810 (.node 5636 (.node 5519 (.leaf [5261,5264,5270,5279,5465,5471,5474,5480,5489,5495,5504,5516]) (.leaf [5519,5545,5546,5549,5555,5564,5576,5579,5585,5591,5594,5609])) (.node 5720 (.leaf [5636,5639,5645,5651,5666,5669,5675,5681,5705,5710,5713,5714]) (.leaf [5720,5726,5729,5735,5741,5756,5759,5765,5771,5774,5795,5801]))) (.node 6065 (.node 5975 (.leaf [5810,5816,5825,5840,5846,5878,5891,5915,5921,5930,5939,5960]) (.leaf [5975,5996,6011,6014,6034,6035,6040,6041,6044,6050,6056,6059])) (.node 6164 (.leaf [6065,6074,6080,6086,6095,6100,6104,6125,6140,6146,6155,6161]) (.node 6254 (.leaf [6164,6170,6176,6179,6206,6208,6209,6221,6224,6239,6245,6251]) (.leaf [6254,6260,6269,6296,6311,6314,6335,6344,6374,6380,6389,6395]))))))) (.node 8801 (.node 7691 (.node 7004 (.node 6761 (.node 6674 (.leaf [6401,6404,6410,6419,6619,6620,6629,6634,6650,6656,6659,6671]) (.leaf [6674,6695,6703,6704,6710,6716,6719,6731,6734,6740,6749,6755])) (.node 6896 (.leaf [6761,6764,6794,6809,6821,6824,6829,6830,6839,6881,6884,6890]) (.leaf [6896,6899,6911,6914,6920,6929,6959,6971,6974,6980,6989,6995]))) (.node 7211 (.node 7079 (.leaf [7004,7025,7030,7033,7034,7040,7046,7049,7055,7061,7064,7076]) (.leaf [7079,7091,7094,7115,7130,7136,7145,7154,7159,7160,7196,7199])) (.node 7324 (.leaf [7211,7214,7220,7235,7244,7250,7256,7259,7289,7295,7316,7319]) (.node 7424 (.leaf [7324,7331,7355,7361,7363,7364,7376,7379,7391,7394,7409,7415]) (.leaf [7424,7619,7624,7634,7640,7646,7649,7654,7661,7664,7684,7685]))))) (.node 8114 (.node 7874 (.node 7799 (.leaf [7691,7693,7694,7709,7715,7724,7730,7739,7751,7754,7775,7789]) (.leaf [7799,7805,7811,7814,7819,7820,7826,7850,7856,7858,7859,7871])) (.node 7976 (.leaf [7874,7880,7889,7904,7916,7940,7945,7954,7955,7961,7964,7970]) (.leaf [7976,7985,8021,8023,8024,8039,8051,8066,8075,8084,8105,8111]))) (.node 8300 (.node 8195 (.leaf [8114,8120,8126,8129,8135,8144,8156,8179,8185,8186,8188,8189]) (.leaf [8195,8201,8204,8210,8225,8234,8240,8246,8249,8270,8279,8285])) (.node 8384 (.leaf [8300,8306,8309,8315,8321,8324,8351,8353,8354,8360,8366,8375]) (.node 8519 (.leaf [8384,8396,8405,8411,8414,8441,8444,8459,8474,8480,8489,8510]) (.leaf [8519,8525,8531,8534,8546,8549,8555,8564,8570,8579,8771,8795])))))) (.node 10229 (.node 9371 (.node 9056 (.node 8900 (.leaf [8801,8810,8815,8845,8846,8848,8849,8861,8870,8876,8885,8891]) (.leaf [8900,8905,8906,8930,8935,8945,8954,8981,9026,9041,9044,9050])) (.node 9185 (.leaf [9056,9059,9104,9110,9116,9119,9140,9146,9149,9170,9175,9178]) (.leaf [9185,9206,9215,9239,9260,9266,9275,9290,9340,9343,9356,9365]))) (.node 9770 (.node 9479 (.leaf [9371,9374,9380,9389,9425,9430,9440,9449,9455,9464,9470,9476]) (.leaf [9479,9499,9508,9521,9524,9536,9551,9560,9566,9755,9761,9764])) (.node 9935 (.leaf [9770,9776,9806,9838,9851,9854,9866,9875,9881,9899,9920,9926]) (.node 10049 (.leaf [9935,9944,9950,9959,9965,9971,9995,10000,10025,10031,10034,10046]) (.leaf [10049,10099,10100,10121,10124,10129,10136,10166,10168,10190,10196,10205]))))) (.node 10916 (.node 10445 (.node 10355 (.leaf [10229,10256,10259,10265,10271,10280,10295,10301,10330,10333,10340,10346]) (.leaf [10355,10361,10364,10370,10376,10385,10391,10394,10421,10424,10430,10439])) (.node 10550 (.leaf [10445,10460,10466,10469,10489,10495,10496,10498,10511,10529,10541,10544]) (.leaf [10550,10556,10586,10589,10601,10604,10616,10661,10664,10706,10714,10715]))) (.node 11150 (.node 11021 (.leaf [10916,10919,10940,10949,10955,10961,10963,10964,10991,10993,11006,11015]) (.leaf [11021,11024,11030,11051,11054,11075,11099,11105,11111,11114,11126,11129])) (.node 11279 (.leaf [11150,11159,11174,11180,11186,11189,11204,11209,11219,11246,11255,11264]) (.node 11369 (.leaf [11279,11285,11291,11294,11315,11321,11324,11336,11339,11354,11360,11366]) (.leaf [11369,11375,11405,11414,11420,11426,11429,11444,11450,11456,11459,11480])))))))) (.node 16229 (.node 13859 (.node 12704 (.node 12149 (.node 11906 (.node 11621 (.leaf [11485,11486,11495,11510,11519,11525,11540,11570,11585,11591,11594,11600]) (.leaf [11621,11624,11651,11653,11666,11681,11690,11696,11699,11711,11714,11900])) (.node 12041 (.leaf [11906,11909,11915,11930,11936,11939,11945,11975,11990,12011,12014,12026]) (.leaf [12041,12071,12073,12086,12095,12101,12110,12116,12119,12139,12140,12146]))) (.node 12410 (.node 12281 (.leaf [12149,12155,12170,12176,12194,12206,12209,12230,12239,12245,12251,12254]) (.leaf [12281,12305,12310,12313,12314,12329,12335,12341,12344,12356,12365,12395])) (.node 12506 (.leaf [12410,12419,12425,12431,12440,12449,12470,12475,12478,12485,12491,12494]) (.node 12599 (.leaf [12506,12521,12524,12530,12539,12560,12566,12569,12575,12584,12590,12596]) (.leaf [12599,12604,12605,12614,12641,12643,12659,12665,12671,12674,12686,12701]))))) (.node 13295 (.node 13106 (.node 12836 (.leaf [12704,12740,12749,12755,12770,12776,12799,12800,12805,12806,12808,12815]) (.leaf [12836,12839,12845,12854,12860,13055,13061,13064,13079,13091,13094,13100])) (.node 13184 (.leaf [13106,13109,13130,13138,13139,13145,13151,13154,13160,13169,13175,13181]) (.leaf [13184,13190,13196,13199,13229,13241,13244,13250,13259,13265,13271,13274]))) (.node 13484 (.node 13394 (.leaf [13295,13303,13304,13319,13325,13331,13334,13340,13349,13363,13364,13385]) (.leaf [13394,13415,13424,13430,13435,13439,13460,13465,13466,13469,13475,13481])) (.node 13631 (.leaf [13484,13496,13505,13514,13519,13520,13529,13570,13580,13595,13625,13630]) (.node 13766 (.leaf [13631,13633,13640,13661,13664,13685,13715,13721,13730,13739,13751,13754]) (.leaf [13766,13769,13789,13790,13798,13814,13820,13829,13835,13844,13856,13858])))))) (.node 14950 (.node 14456 (.node 14219 (.node 14135 (.leaf [13859,14045,14054,14065,14066,14075,14084,14096,14099,14119,14125,14129]) (.leaf [14135,14141,14144,14150,14159,14165,14171,14174,14180,14189,14210,14216])) (.node 14300 (.leaf [14219,14225,14231,14234,14246,14254,14255,14261,14264,14285,14293,14294]) (.leaf [14300,14309,14321,14324,14330,14336,14345,14375,14405,14411,14414,14450]))) (.node 14651 (.node 14564 (.leaf [14456,14458,14489,14504,14510,14519,14545,14546,14548,14549,14555,14561]) (.leaf [14564,14570,14576,14579,14585,14591,14615,14620,14621,14623,14630,14639])) (.node 14756 (.leaf [14651,14654,14666,14669,14675,14681,14684,14711,14714,14720,14741,14750]) (.node 14831 (.leaf [14756,14759,14780,14786,14788,14789,14795,14801,14804,14816,14819,14825]) (.leaf [14831,14834,14846,14849,14876,14879,14885,14891,14909,14915,14921,14924]))))) (.node 15554 (.node 15329 (.node 15239 (.leaf [14950,14951,14953,14954,14960,14966,14984,14996,14999,15014,15200,15209]) (.leaf [15239,15245,15251,15254,15275,15283,15284,15296,15299,15311,15314,15326])) (.node 15461 (.leaf [15329,15335,15344,15380,15386,15389,15395,15404,15410,15419,15446,15455]) (.leaf [15461,15464,15470,15476,15479,15485,15494,15500,15509,15536,15539,15551]))) (.node 15725 (.node 15635 (.leaf [15554,15560,15566,15569,15575,15581,15584,15610,15613,15614,15620,15629]) (.leaf [15635,15641,15644,15650,15659,15665,15671,15674,15700,15704,15709,15710])) (.node 15860 (.leaf [15725,15740,15776,15778,15779,15785,15794,15800,15809,15815,15830,15859]) (.node 15974 (.leaf [15860,15869,15875,15899,15905,15914,15935,15940,15943,15944,15950,15959]) (.leaf [15974,15989,15994,16003,16004,16189,16190,16199,16205,16211,16214,16220]))))))) (.node 18386 (.node 17351 (.node 16700 (.node 16438 (.node 16310 (.leaf [16229,16244,16264,16265,16271,16273,16274,16280,16286,16289,16295,16304]) (.leaf [16310,16319,16325,16334,16355,16364,16370,16379,16394,16400,16409,16436])) (.node 16550 (.leaf [16438,16445,16451,16454,16460,16466,16469,16490,16520,16526,16535,16544]) (.leaf [16550,16565,16574,16601,16603,16619,16631,16646,16655,16664,16684,16685]))) (.node 16880 (.node 16784 (.leaf [16700,16705,16709,16724,16729,16730,16736,16759,16760,16768,16769,16775]) (.leaf [16784,16790,16805,16814,16819,16820,16826,16829,16850,16865,16871,16874])) (.node 17024 (.leaf [16880,16889,16895,16904,16930,16934,16940,16949,16955,16964,16991,16994]) (.node 17105 (.leaf [17024,17036,17039,17045,17054,17065,17066,17069,17090,17095,17098,17099]) (.leaf [17105,17114,17120,17126,17129,17135,17141,17144,17156,17159,17344,17345]))))) (.node 17720 (.node 17519 (.node 17444 (.leaf [17351,17354,17369,17381,17384,17390,17395,17396,17399,17420,17426,17429]) (.leaf [17444,17456,17459,17465,17471,17474,17480,17485,17486,17489,17510,17516])) (.node 17636 (.leaf [17519,17525,17540,17549,17555,17561,17564,17594,17600,17609,17615,17624]) (.leaf [17636,17639,17645,17651,17654,17675,17684,17690,17696,17699,17705,17714]))) (.node 17969 (.node 17840 (.leaf [17720,17729,17759,17765,17771,17780,17789,17795,17801,17804,17810,17819]) (.leaf [17840,17864,17879,17884,17894,17915,17921,17924,17930,17939,17945,17960])) (.node 18079 (.leaf [17969,17975,18005,18011,18014,18020,18029,18035,18044,18050,18056,18059]) (.node 18140 (.leaf [18079,18080,18086,18089,18095,18104,18110,18116,18119,18125,18131,18134]) (.leaf [18140,18146,18149,18335,18341,18350,18356,18359,18365,18371,18374,18380])))))) (.node 21635 (.node 18836 (.node 18599 (.node 18476 (.leaf [18386,18389,18410,18415,18419,18431,18434,18440,18449,18455,18464,18470]) (.leaf [18476,18479,18515,18524,18530,18545,18551,18580,18581,18584,18590,18596])) (.node 18701 (.leaf [18599,18611,18620,18626,18635,18641,18644,18664,18665,18670,18671,18680]) (.leaf [18701,18709,18710,18739,18755,18776,18785,18794,18800,18805,18806,18830]))) (.node 19009 (.node 18920 (.leaf [18836,18839,18845,18851,18860,18866,18869,18875,18904,18905,18911,18914]) (.leaf [18920,18926,18941,18944,18950,18959,18964,18965,18974,18995,19001,19004])) (.node 19094 (.leaf [19009,19010,19016,19025,19034,19040,19046,19049,19070,19076,19079,19091]) (.node 19205 (.leaf [19094,19100,19106,19109,19115,19124,19130,19139,19160,19169,19184,19199]) (.leaf [19205,19211,19214,19235,19241,19250,19259,19271,19274,19286,19304,21634]))))) (.node 22048 (.node 21814 (.node 21719 (.leaf [21635,21641,21650,21665,21671,21674,21680,21686,21689,21710,21715,21716]) (.leaf [21719,21725,21731,21746,21755,21761,21764,21770,21776,21779,21806,21809])) (.node 21920 (.leaf [21814,21815,21839,21845,21854,21875,21880,21881,21890,21896,21905,21914]) (.leaf [21920,21941,21944,21971,21974,21980,21989,22004,22010,22019,22045,22046]))) (.node 22265 (.node 22144 (.leaf [22048,22049,22055,22064,22070,22079,22085,22094,22099,22100,22109,22136]) (.leaf [22144,22145,22151,22154,22160,22166,22175,22184,22205,22220,22229,22241])) (.node 22349 (.leaf [22265,22270,22274,22295,22304,22310,22319,22325,22334,22339,22340,22346]) (.node 22430 (.leaf [22349,22369,22370,22376,22378,22385,22391,22394,22400,22406,22409,22424]) (.leaf [22430,22439,22625,22631,22634,22640,22646,22649,22655,22664,22670,22676]))))))))) (.node 31964 (.node 27281 (.node 24965 (.node 23504 (.node 23075 (.node 22871 (.node 22760 (.leaf [22679,22700,22705,22706,22709,22715,22721,22724,22736,22739,22745,22754]) (.leaf [22760,22769,22790,22796,22799,22805,22811,22820,22835,22841,22844,22870])) (.node 22955 (.leaf [22871,22873,22874,22880,22895,22901,22904,22916,22919,22925,22931,22934]) (.leaf [22955,22961,22970,22976,22991,23029,23030,23035,23036,23039,23045,23051]))) (.node 23285 (.node 23171 (.leaf [23075,23081,23095,23120,23126,23129,23141,23144,23150,23156,23159,23165]) (.leaf [23171,23174,23195,23201,23203,23210,23216,23234,23240,23255,23261,23264])) (.node 23390 (.leaf [23285,23300,23306,23309,23315,23324,23330,23336,23366,23368,23375,23384]) (.leaf [23390,23399,23411,23414,23419,23420,23429,23449,23456,23474,23486,23489])))) (.node 24155 (.node 23900 (.node 23584 (.leaf [23504,23524,23525,23531,23534,23546,23549,23555,23561,23564,23570,23579]) (.leaf [23584,23585,23780,23816,23831,23855,23863,23864,23870,23876,23879,23891])) (.node 24020 (.leaf [23900,23906,23921,23924,23951,23954,23966,23975,23981,23984,23990,23996]) (.leaf [24020,24025,24029,24035,24044,24065,24071,24079,24080,24110,24140,24149]))) (.node 24439 (.node 24275 (.leaf [24155,24163,24185,24190,24191,24193,24200,24206,24215,24230,24239,24254]) (.leaf [24275,24281,24284,24299,24305,24358,24365,24371,24380,24389,24395,24419])) (.node 24530 (.leaf [24439,24440,24446,24454,24461,24470,24476,24485,24494,24520,24523,24524]) (.node 24854 (.leaf [24530,24536,24539,24545,24569,24574,24575,24584,24785,24800,24815,24824]) (.leaf [24854,24860,24875,24881,24890,24896,24899,24911,24941,24944,24950,24956])))))) (.node 26195 (.node 25460 (.node 25226 (.node 25076 (.leaf [24965,24971,24980,24989,25015,25018,25031,25055,25061,25064,25069,25070]) (.leaf [25076,25079,25100,25120,25121,25145,25151,25174,25181,25183,25205,25211])) (.node 25349 (.leaf [25226,25229,25241,25271,25274,25301,25310,25319,25339,25345,25346,25348]) (.leaf [25349,25355,25361,25364,25370,25385,25391,25394,25400,25409,25430,25436]))) (.node 25700 (.node 25565 (.leaf [25460,25466,25475,25505,25510,25513,25520,25526,25541,25544,25550,25559]) (.leaf [25565,25574,25594,25595,25601,25610,25616,25640,25645,25646,25670,25679])) (.node 25979 (.leaf [25700,25706,25709,25721,25931,25934,25946,25949,25955,25961,25964,25970]) (.node 26090 (.leaf [25979,26000,26008,26024,26030,26036,26039,26045,26051,26066,26069,26089]) (.leaf [26090,26096,26099,26105,26111,26129,26144,26171,26174,26180,26186,26189]))))) (.node 26615 (.node 26420 (.node 26300 (.leaf [26195,26216,26219,26225,26234,26255,26264,26270,26276,26279,26285,26294]) (.leaf [26300,26309,26330,26339,26345,26351,26354,26366,26369,26384,26390,26399])) (.node 26504 (.leaf [26420,26425,26426,26429,26434,26450,26456,26465,26471,26474,26494,26501]) (.leaf [26504,26510,26525,26549,26555,26560,26564,26585,26591,26594,26600,26609]))) (.node 26960 (.node 26705 (.leaf [26615,26621,26624,26630,26635,26639,26666,26675,26681,26684,26690,26699]) (.leaf [26705,26711,26714,26720,26726,26729,26921,26924,26930,26936,26939,26954])) (.node 27044 (.leaf [26960,26968,26969,26990,26999,27005,27011,27014,27026,27029,27035,27041]) (.node 27176 (.leaf [27044,27050,27056,27059,27080,27089,27110,27116,27131,27134,27155,27170]) (.leaf [27176,27185,27191,27194,27200,27206,27209,27221,27245,27260,27269,27275]))))))) (.node 29351 (.node 28289 (.node 27650 (.node 27494 (.node 27410 (.leaf [27281,27296,27319,27320,27325,27328,27344,27350,27356,27359,27374,27380]) (.leaf [27410,27425,27431,27434,27440,27446,27449,27454,27455,27461,27485,27490])) (.node 27575 (.leaf [27494,27500,27506,27509,27515,27521,27524,27530,27536,27539,27545,27551]) (.leaf [27575,27581,27584,27590,27596,27599,27605,27614,27620,27626,27629,27649]))) (.node 27830 (.node 27745 (.leaf [27650,27655,27659,27665,27680,27686,27695,27701,27704,27710,27719,27740]) (.leaf [27745,27749,27755,27761,27764,27770,27785,27791,27794,27815,27820,27823])) (.node 28085 (.leaf [27830,27839,27845,27851,27854,27860,27866,27869,27874,27884,28076,28079]) (.node 28169 (.leaf [28085,28100,28109,28115,28123,28124,28145,28150,28151,28153,28154,28166]) (.leaf [28169,28175,28181,28184,28199,28214,28244,28250,28259,28274,28280,28286]))))) (.node 28706 (.node 28483 (.node 28379 (.leaf [28289,28310,28316,28319,28325,28331,28334,28340,28349,28355,28364,28370]) (.leaf [28379,28400,28409,28420,28421,28424,28430,28439,28454,28475,28480,28481])) (.node 28574 (.leaf [28483,28484,28490,28499,28511,28514,28526,28529,28535,28544,28564,28565]) (.leaf [28574,28580,28586,28589,28595,28616,28619,28645,28670,28676,28685,28700]))) (.node 29060 (.node 28813 (.leaf [28706,28730,28739,28745,28751,28754,28760,28769,28784,28805,28810,28811]) (.leaf [28813,28814,28820,28826,28829,28835,28841,28844,28850,28856,28859,28874])) (.node 29150 (.leaf [29060,29069,29075,29080,29081,29084,29099,29105,29111,29114,29140,29143]) (.node 29240 (.leaf [29150,29156,29159,29171,29174,29186,29189,29195,29201,29204,29224,29234]) (.leaf [29240,29246,29264,29276,29279,29308,29309,29315,29321,29324,29330,29339])))))) (.node 30659 (.node 29968 (.node 29699 (.node 29585 (.leaf [29351,29369,29390,29396,29399,29404,29465,29474,29486,29531,29555,29576]) (.leaf [29585,29594,29600,29606,29635,29639,29645,29660,29669,29675,29690,29698])) (.node 29825 (.leaf [29699,29720,29729,29741,29750,29756,29765,29774,29794,29795,29801,29804]) (.leaf [29825,29834,29840,29849,29864,29891,29894,29909,29924,29929,29930,29959]))) (.node 30335 (.node 30245 (.leaf [29968,29969,29975,29984,29990,29999,30005,30011,30014,30029,30224,30236]) (.leaf [30245,30254,30269,30289,30290,30296,30298,30299,30314,30320,30326,30329])) (.node 30455 (.leaf [30335,30341,30344,30356,30359,30379,30389,30394,30395,30410,30419,30434]) (.node 30566 (.leaf [30455,30464,30470,30479,30485,30500,30509,30524,30545,30551,30554,30560]) (.leaf [30566,30575,30584,30590,30596,30599,30620,30628,30629,30635,30644,30650]))))) (.node 31304 (.node 30920 (.node 30800 (.leaf [30659,30665,30674,30689,30710,30715,30740,30749,30755,30764,30785,30793]) (.leaf [30800,30815,30824,30836,30845,30851,30875,30884,30890,30911,30914,30919])) (.node 31211 (.leaf [30920,30929,30950,30959,30965,30980,30986,31004,31010,31016,31019,31204]) (.leaf [31211,31214,31220,31235,31241,31256,31259,31280,31286,31288,31289,31301]))) (.node 31610 (.node 31481 (.leaf [31304,31310,31334,31340,31346,31349,31370,31409,31415,31445,31454,31469]) (.leaf [31481,31490,31499,31504,31511,31514,31534,31540,31550,31555,31559,31586])) (.node 31780 (.leaf [31610,31616,31618,31646,31676,31706,31714,31715,31721,31745,31754,31775]) (.node 31871 (.leaf [31780,31783,31790,31799,31805,31811,31814,31820,31829,31835,31844,31865]) (.leaf [31871,31874,31886,31889,31895,31904,31939,31940,31945,31948,31949,31955])))))))) (.node 36416 (.node 34249 (.node 33131 (.node 32564 (.node 32384 (.node 32084 (.leaf [31964,31970,31991,31994,31999,32000,32009,32030,32039,32051,32060,32069]) (.leaf [32084,32104,32105,32114,32129,32135,32144,32150,32159,32366,32369,32380])) (.node 32474 (.leaf [32384,32390,32396,32399,32414,32434,32435,32441,32443,32444,32456,32459]) (.leaf [32474,32480,32486,32489,32504,32525,32531,32534,32540,32546,32549,32555]))) (.node 32744 (.node 32669 (.leaf [32564,32570,32576,32579,32605,32606,32609,32621,32624,32630,32654,32660]) (.leaf [32669,32690,32696,32699,32705,32711,32714,32720,32726,32729,32735,32743])) (.node 32854 (.leaf [32744,32765,32774,32789,32795,32804,32810,32816,32819,32825,32831,32834]) (.node 33026 (.leaf [32854,32855,32885,32891,32894,32909,32938,32939,32945,32960,32975,32984]) (.leaf [33026,33029,33065,33071,33074,33095,33101,33103,33104,33110,33116,33119]))))) (.node 33694 (.node 33476 (.node 33389 (.leaf [33131,33134,33140,33149,33155,33161,33164,33350,33359,33364,33374,33380]) (.leaf [33389,33395,33401,33404,33424,33425,33431,33440,33446,33449,33455,33464])) (.node 33596 (.leaf [33476,33491,33494,33515,33521,33530,33536,33539,33545,33551,33566,33569]) (.leaf [33596,33598,33605,33614,33620,33629,33641,33650,33656,33659,33686,33689]))) (.node 33941 (.node 33851 (.leaf [33694,33695,33704,33710,33763,33770,33776,33791,33806,33815,33821,33845]) (.leaf [33851,33860,33875,33881,33889,33890,33896,33899,33925,33926,33928,33935])) (.node 34040 (.leaf [33941,33944,33965,33971,33974,33979,33980,34010,34019,34025,34031,34034]) (.node 34124 (.leaf [34040,34046,34049,34055,34061,34064,34085,34090,34093,34094,34100,34109]) (.leaf [34124,34130,34136,34139,34145,34190,34196,34199,34214,34220,34226,34229])))))) (.node 35309 (.node 34760 (.node 34585 (.node 34310 (.leaf [34249,34250,34256,34259,34265,34271,34274,34286,34289,34295,34304,34309]) (.leaf [34310,34319,34505,34514,34528,34535,34544,34549,34556,34559,34579,34580])) (.node 34670 (.leaf [34585,34588,34595,34604,34610,34616,34619,34625,34631,34634,34640,34649]) (.leaf [34670,34679,34691,34694,34706,34709,34720,34724,34744,34745,34753,34754]))) (.node 34979 (.node 34871 (.leaf [34760,34769,34781,34784,34790,34805,34814,34835,34841,34844,34859,34865]) (.leaf [34871,34874,34880,34886,34889,34925,34931,34934,34940,34949,34955,34970])) (.node 35099 (.leaf [34979,35006,35015,35021,35024,35045,35051,35054,35074,35083,35084,35090]) (.node 35204 (.leaf [35099,35105,35120,35135,35141,35165,35171,35174,35180,35186,35189,35201]) (.leaf [35204,35210,35216,35219,35239,35240,35248,35249,35261,35279,35299,35306]))))) (.node 35936 (.node 35684 (.node 35591 (.leaf [35309,35504,35510,35519,35525,35534,35540,35546,35549,35569,35570,35579]) (.leaf [35591,35594,35600,35609,35615,35630,35636,35639,35660,35669,35680,35681])) (.node 35786 (.leaf [35684,35696,35699,35705,35714,35734,35735,35750,35759,35765,35771,35780]) (.leaf [35786,35789,35795,35804,35834,35840,35855,35899,35905,35906,35908,35930]))) (.node 36110 (.node 36014 (.leaf [35936,35945,35951,35960,35966,35989,35990,35996,35999,36004,36005,36011]) (.leaf [36014,36026,36029,36035,36041,36044,36064,36073,36080,36086,36101,36104])) (.node 36206 (.leaf [36110,36116,36125,36131,36134,36164,36170,36176,36191,36194,36199,36200]) (.node 36296 (.leaf [36206,36209,36229,36230,36236,36238,36245,36251,36254,36260,36275,36284]) (.leaf [36296,36299,36325,36329,36344,36356,36359,36365,36374,36394,36395,36400]))))))) (.node 38504 (.node 37676 (.node 36989 (.node 36791 (.node 36674 (.leaf [36416,36419,36431,36434,36449,36455,36461,36464,36650,36656,36659,36665]) (.leaf [36674,36680,36689,36695,36701,36724,36734,36740,36746,36749,36779,36785])) (.node 36898 (.leaf [36791,36794,36815,36824,36830,36836,36839,36845,36851,36869,36890,36896]) (.leaf [36898,36899,36905,36911,36914,36926,36929,36944,36950,36955,36959,36986]))) (.node 37241 (.node 37109 (.leaf [36989,37001,37004,37010,37019,37024,37060,37063,37064,37070,37079,37094]) (.leaf [37109,37115,37121,37123,37124,37145,37169,37175,37190,37196,37225,37235])) (.node 37325 (.leaf [37241,37250,37256,37265,37271,37280,37286,37289,37310,37316,37319,37324]) (.node 37409 (.leaf [37325,37330,37334,37340,37346,37349,37361,37364,37385,37391,37400,37406]) (.leaf [37409,37415,37424,37436,37445,37450,37451,37454,37640,37649,37655,37664]))))) (.node 38051 (.node 37835 (.node 37751 (.leaf [37676,37679,37685,37691,37714,37715,37720,37721,37724,37730,37736,37739]) (.leaf [37751,37754,37760,37766,37769,37775,37781,37784,37805,37811,37826,37829])) (.node 37916 (.leaf [37835,37841,37844,37849,37856,37880,37885,37888,37889,37895,37904,37910]) (.leaf [37916,37919,37925,37940,37970,37976,37985,37991,37994,38006,38015,38021]))) (.node 38234 (.node 38165 (.leaf [38051,38053,38060,38081,38105,38111,38135,38141,38144,38150,38156,38159]) (.leaf [38165,38171,38174,38180,38189,38210,38215,38216,38218,38219,38225,38231])) (.node 38336 (.leaf [38234,38240,38246,38249,38255,38276,38279,38300,38309,38315,38324,38330]) (.node 38411 (.leaf [38336,38339,38345,38351,38354,38375,38381,38383,38384,38390,38396,38399]) (.leaf [38411,38414,38420,38429,38435,38441,38444,38465,38474,38480,38486,38495])))))) (.node 39785 (.node 39065 (.node 38885 (.node 38609 (.leaf [38504,38510,38516,38519,38539,38549,38564,38585,38591,38594,38599,38600]) (.leaf [38609,38816,38825,38831,38834,38840,38849,38869,38870,38876,38878,38879])) (.node 38984 (.leaf [38885,38891,38894,38906,38909,38915,38924,38930,38939,38966,38969,38981]) (.leaf [38984,38990,38996,38999,39004,39005,39034,39035,39041,39043,39050,39059]))) (.node 39269 (.node 39155 (.leaf [39065,39074,39086,39095,39101,39104,39124,39134,39140,39145,39146,39149]) (.leaf [39155,39176,39179,39200,39208,39215,39221,39224,39230,39236,39239,39254])) (.node 39410 (.leaf [39269,39304,39314,39344,39364,39365,39371,39373,39374,39389,39401,39404]) (.node 39506 (.leaf [39410,39416,39419,39425,39455,39461,39464,39470,39476,39485,39494,39500]) (.leaf [39506,39509,39536,39539,39545,39551,39554,39575,39581,39590,39596,39599]))))) (.node 40310 (.node 40025 (.node 39869 (.leaf [39785,39794,39799,39800,39806,39824,39830,39836,39860,39865,39866,39868]) (.leaf [39869,39881,39890,39899,39914,39920,39929,39965,39986,39989,39995,40004])) (.node 40124 (.leaf [40025,40030,40031,40034,40046,40049,40055,40064,40070,40079,40085,40094]) (.leaf [40124,40130,40139,40145,40199,40220,40229,40250,40280,40289,40295,40301]))) (.node 40496 (.node 40409 (.leaf [40310,40316,40319,40324,40331,40334,40370,40376,40379,40385,40391,40394]) (.leaf [40409,40414,40421,40424,40445,40451,40454,40469,40475,40481,40484,40490])) (.node 40579 (.leaf [40496,40499,40519,40520,40525,40528,40535,40544,40556,40565,40571,40574]) (.node 40694 (.leaf [40579,40580,40585,40586,40589,40615,40619,40625,40634,40649,40655,40664]) (.leaf [40694,40709,40724,40730,40739,40745,40751]))))))))))

set_option maxRecDepth 100000 in
private def t2 : Tree :=
  (.node 22994 (.node 12014 (.node 6734 (.node 4499 (.node 3374 (.node 2711 (.node 2459 (.leaf [2339,2369,2375,2381,2384,2410,2414,2420,2429,2435,2444,2450]) (.node 2594 (.leaf [2459,2465,2471,2474,2504,2519,2525,2534,2546,2578,2579,2585]) (.leaf [2594,2600,2606,2615,2624,2630,2639,2666,2669,2690,2699,2705]))) (.node 2930 (.node 2789 (.leaf [2711,2714,2735,2741,2744,2750,2759,2765,2771,2774,2780,2786]) (.leaf [2789,2801,2804,2825,2840,2849,2864,2876,2879,2906,2921,2924])) (.node 3044 (.leaf [2930,2939,2954,2959,2969,2990,2996,2999,3011,3014,3020,3029]) (.leaf [3044,3065,3074,3089,3110,3125,3134,3320,3329,3344,3356,3359])))) (.node 3866 (.node 3500 (.leaf [3374,3395,3404,3410,3419,3425,3431,3434,3446,3449,3455,3464]) (.node 3686 (.leaf [3500,3508,3509,3530,3569,3584,3590,3614,3620,3626,3629,3650]) (.leaf [3686,3701,3730,3731,3749,3785,3791,3821,3824,3835,3845,3854]))) (.node 4079 (.node 3950 (.leaf [3866,3869,3890,3896,3899,3905,3911,3914,3920,3929,3935,3949]) (.leaf [3950,3956,3959,3989,4001,4010,4019,4025,4034,4063,4064,4070])) (.node 4199 (.leaf [4079,4109,4115,4121,4124,4151,4154,4160,4169,4175,4184,4190]) (.leaf [4199,4219,4229,4244,4250,4259,4265,4274,4286,4289,4481,4484]))))) (.node 5645 (.node 4925 (.node 4616 (.leaf [4499,4514,4520,4550,4556,4559,4565,4571,4574,4589,4595,4604]) (.node 4825 (.leaf [4616,4619,4640,4649,4661,4670,4679,4715,4754,4760,4775,4784]) (.leaf [4825,4826,4829,4835,4844,4855,4859,4889,4901,4910,4916,4919]))) (.node 5189 (.node 5081 (.leaf [4925,4934,4940,4949,4976,4979,4985,5009,5015,5054,5069,5075]) (.leaf [5081,5090,5105,5111,5114,5144,5150,5159,5165,5174,5180,5186])) (.node 5510 (.leaf [5189,5216,5219,5225,5234,5255,5261,5270,5279,5465,5473,5480]) (.leaf [5510,5516,5548,5555,5564,5579,5585,5594,5600,5609,5630,5639])))) (.node 6095 (.node 5869 (.node 5750 (.leaf [5645,5666,5669,5675,5681,5684,5711,5714,5726,5729,5735,5744]) (.leaf [5750,5759,5764,5765,5771,5774,5795,5801,5819,5840,5846,5849])) (.node 5999 (.leaf [5869,5900,5906,5909,5930,5936,5939,5975,5981,5984,5990,5996]) (.leaf [5999,6005,6011,6014,6044,6050,6056,6059,6065,6071,6074,6089]))) (.node 6299 (.node 6206 (.leaf [6095,6101,6104,6134,6149,6155,6164,6170,6176,6178,6179,6200]) (.leaf [6206,6208,6209,6224,6230,6239,6254,6260,6266,6268,6269,6290])) (.node 6419 (.leaf [6299,6310,6314,6329,6335,6370,6374,6386,6389,6395,6404,6410]) (.leaf [6419,6425,6434,6629,6659,6671,6674,6701,6704,6716,6719,6731])))))) (.node 8846 (.node 7724 (.node 7055 (.node 6839 (.leaf [6734,6740,6746,6749,6755,6764,6791,6794,6809,6815,6821,6836]) (.node 6959 (.leaf [6839,6860,6868,6869,6875,6884,6899,6914,6920,6926,6929,6950]) (.leaf [6959,6970,6974,6989,6995,7001,7004,7025,7031,7034,7040,7049]))) (.node 7361 (.node 7198 (.leaf [7055,7064,7070,7079,7085,7091,7094,7145,7160,7169,7189,7190]) (.leaf [7198,7205,7220,7229,7241,7250,7259,7286,7319,7325,7331,7334])) (.node 7630 (.leaf [7361,7370,7376,7379,7385,7391,7394,7400,7415,7421,7424,7619]) (.leaf [7630,7631,7634,7649,7661,7664,7685,7694,7700,7706,7709,7721])))) (.node 8201 (.node 7916 (.node 7814 (.leaf [7724,7730,7736,7739,7745,7754,7775,7781,7784,7790,7796,7799]) (.leaf [7814,7820,7829,7849,7856,7859,7865,7871,7874,7886,7904,7910])) (.node 8113 (.leaf [7916,7919,7949,7954,7963,7970,7985,7994,8021,8030,8045,8075]) (.leaf [8113,8114,8119,8120,8129,8135,8144,8150,8156,8159,8180,8188]))) (.node 8411 (.node 8309 (.leaf [8201,8204,8210,8219,8231,8234,8246,8249,8278,8285,8294,8306]) (.leaf [8309,8324,8345,8350,8353,8360,8366,8369,8375,8390,8399,8405])) (.node 8531 (.leaf [8411,8414,8435,8444,8459,8474,8485,8489,8510,8518,8519,8525]) (.leaf [8531,8534,8540,8549,8564,8570,8579,8771,8774,8780,8785,8810]))))) (.node 10355 (.node 9449 (.node 9070 (.leaf [8846,8849,8861,8885,8894,8900,8929,8951,8954,8984,9010,9020]) (.node 9236 (.leaf [9070,9071,9073,9104,9119,9125,9146,9176,9179,9185,9191,9221]) (.leaf [9236,9239,9259,9280,9284,9305,9344,9350,9356,9386,9395,9431]))) (.node 10034 (.node 9800 (.leaf [9449,9476,9500,9506,9509,9551,9554,9566,9569,9761,9764,9776]) (.leaf [9800,9806,9809,9829,9854,9884,9920,9935,9965,10004,10025,10031])) (.node 10199 (.leaf [10034,10040,10049,10063,10064,10091,10106,10109,10121,10136,10165,10166]) (.leaf [10199,10214,10219,10220,10256,10265,10286,10300,10301,10304,10333,10346])))) (.node 11261 (.node 10955 (.node 10550 (.leaf [10355,10379,10391,10415,10423,10424,10439,10451,10466,10495,10498,10505]) (.leaf [10550,10556,10580,10595,10601,10604,10663,10694,10724,10919,10931,10949])) (.node 11084 (.leaf [10955,10961,10964,10990,10993,11000,11006,11009,11015,11021,11045,11051]) (.leaf [11084,11105,11126,11159,11165,11180,11186,11189,11210,11216,11219,11249]))) (.node 11546 (.node 11410 (.leaf [11261,11264,11279,11285,11291,11293,11320,11339,11351,11354,11360,11384]) (.leaf [11410,11414,11429,11441,11459,11489,11495,11504,11519,11525,11534,11540])) (.node 11690 (.leaf [11546,11549,11570,11591,11600,11606,11609,11654,11660,11666,11669,11675]) (.leaf [11690,11705,11711,11714,11915,11924,11975,11981,11984,11990,11999,12011]))))))) (.node 16535 (.node 14189 (.node 13075 (.node 12425 (.node 12140 (.leaf [12014,12029,12035,12041,12044,12065,12080,12089,12095,12110,12116,12119]) (.node 12254 (.leaf [12140,12155,12161,12164,12170,12179,12185,12200,12206,12209,12230,12250]) (.leaf [12254,12260,12269,12310,12320,12356,12364,12371,12374,12404,12410,12419]))) (.node 12656 (.node 12524 (.leaf [12425,12434,12440,12469,12470,12479,12485,12491,12494,12500,12509,12521]) (.leaf [12524,12530,12535,12536,12569,12575,12590,12599,12611,12614,12634,12643])) (.node 12764 (.leaf [12656,12659,12665,12680,12686,12689,12695,12701,12704,12725,12740,12749]) (.leaf [12764,12779,12799,12800,12806,12809,12824,12836,12839,12845,12866,12869])))) (.node 13564 (.node 13325 (.node 13184 (.leaf [13075,13091,13094,13100,13109,13136,13138,13139,13145,13154,13160,13169]) (.leaf [13184,13196,13199,13220,13229,13241,13256,13259,13271,13274,13295,13319])) (.node 13469 (.leaf [13325,13340,13361,13364,13385,13394,13430,13436,13439,13459,13460,13468]) (.leaf [13469,13475,13481,13484,13499,13505,13514,13520,13529,13550,13556,13559]))) (.node 13799 (.node 13691 (.leaf [13564,13574,13589,13595,13600,13601,13604,13631,13634,13649,13664,13685]) (.leaf [13691,13694,13721,13724,13736,13754,13759,13766,13769,13790,13795,13798])) (.node 14099 (.leaf [13799,13814,13826,13829,13844,13856,13859,14051,14054,14065,14084,14096]) (.leaf [14099,14120,14129,14135,14144,14150,14156,14159,14171,14174,14180,14186]))))) (.node 15284 (.node 14654 (.node 14345 (.leaf [14189,14209,14216,14225,14231,14234,14255,14261,14300,14315,14321,14339]) (.node 14555 (.leaf [14345,14354,14375,14414,14420,14429,14458,14465,14486,14510,14516,14549]) (.leaf [14555,14564,14570,14576,14579,14585,14591,14594,14615,14621,14624,14639]))) (.node 14894 (.node 14756 (.leaf [14654,14660,14669,14684,14705,14714,14726,14728,14729,14735,14744,14750]) (.leaf [14756,14785,14786,14788,14789,14804,14810,14819,14834,14840,14849,14879])) (.node 14999 (.leaf [14894,14900,14906,14909,14924,14954,14960,14969,14975,14981,14984,14996]) (.leaf [14999,15005,15011,15014,15200,15209,15215,15230,15245,15254,15275,15281])))) (.node 15839 (.node 15575 (.node 15445 (.leaf [15284,15314,15329,15344,15365,15374,15379,15386,15389,15395,15404,15419]) (.leaf [15445,15449,15455,15464,15479,15494,15500,15509,15530,15539,15554,15569])) (.node 15725 (.leaf [15575,15584,15604,15605,15614,15629,15641,15644,15650,15659,15671,15674]) (.leaf [15725,15734,15746,15775,15785,15794,15800,15809,15821,15824,15830,15836]))) (.node 16274 (.node 15989 (.leaf [15839,15881,15883,15884,15899,15905,15911,15914,15935,15944,15956,15974]) (.leaf [15989,15995,16001,16004,16214,16220,16229,16235,16240,16241,16244,16265])) (.node 16400 (.leaf [16274,16289,16295,16310,16316,16319,16325,16331,16334,16355,16361,16394]) (.leaf [16400,16409,16430,16436,16445,16451,16454,16460,16469,16484,16490,16499])))))) (.node 18740 (.node 17516 (.node 16880 (.node 16655 (.leaf [16535,16541,16550,16564,16565,16571,16595,16603,16604,16616,16646,16649]) (.node 16768 (.leaf [16655,16661,16664,16685,16691,16694,16700,16730,16736,16739,16760,16765]) (.leaf [16768,16775,16784,16790,16799,16805,16814,16820,16826,16829,16859,16865]))) (.node 17099 (.node 16994 (.leaf [16880,16894,16901,16904,16925,16949,16955,16961,16970,16979,16985,16991]) (.leaf [16994,17015,17024,17030,17035,17039,17045,17054,17060,17069,17095,17096])) (.node 17390 (.leaf [17099,17114,17129,17135,17144,17150,17159,17345,17354,17368,17375,17384]) (.leaf [17390,17399,17420,17426,17429,17441,17444,17450,17459,17474,17489,17510])))) (.node 18035 (.node 17774 (.node 17654 (.leaf [17516,17534,17540,17549,17555,17593,17600,17609,17615,17630,17639,17645]) (.leaf [17654,17675,17684,17690,17698,17699,17714,17729,17750,17756,17759,17765])) (.node 17894 (.leaf [17774,17780,17786,17789,17795,17801,17804,17810,17819,17855,17864,17870]) (.leaf [17894,17924,17936,17951,17954,17960,17975,17981,17984,18004,18014,18029]))) (.node 18449 (.node 18146 (.leaf [18035,18041,18044,18050,18059,18089,18095,18101,18104,18110,18131,18140]) (.leaf [18146,18149,18335,18344,18359,18374,18380,18389,18418,18419,18431,18440])) (.node 18575 (.leaf [18449,18464,18470,18476,18479,18506,18509,18524,18536,18539,18545,18554]) (.leaf [18575,18581,18590,18599,18611,18626,18629,18635,18641,18644,18665,18716]))))) (.node 21823 (.node 19040 (.node 18860 (.leaf [18740,18749,18770,18785,18806,18830,18836,18839,18845,18850,18851,18854]) (.node 18956 (.leaf [18860,18869,18874,18875,18881,18884,18920,18926,18929,18935,18944,18950]) (.leaf [18956,18959,18965,18974,18995,19001,19004,19010,19016,19025,19031,19034]))) (.node 19259 (.node 19169 (.leaf [19040,19045,19049,19085,19091,19094,19109,19115,19124,19130,19136,19139]) (.leaf [19169,19175,19184,19196,19199,19205,19214,19235,19241,19243,19244,19250])) (.node 21710 (.leaf [19259,19265,19274,19280,19289,19304,21644,21656,21659,21665,21674,21689]) (.leaf [21710,21718,21719,21734,21740,21749,21755,21764,21776,21779,21800,21809])))) (.node 22378 (.node 22055 (.node 21926 (.leaf [21823,21836,21839,21845,21851,21854,21875,21884,21890,21899,21905,21914]) (.leaf [21926,21935,21944,21974,21980,21986,21989,22004,22010,22019,22045,22046])) (.node 22244 (.leaf [22055,22094,22100,22106,22109,22130,22151,22166,22175,22214,22220,22229]) (.leaf [22244,22250,22259,22265,22274,22301,22304,22319,22334,22340,22349,22370]))) (.node 22760 (.node 22634 (.leaf [22378,22379,22385,22394,22400,22406,22409,22421,22424,22430,22436,22439]) (.leaf [22634,22649,22655,22670,22676,22699,22700,22708,22721,22739,22751,22754])) (.node 22901 (.leaf [22760,22766,22769,22796,22799,22811,22829,22841,22864,22870,22874,22880]) (.leaf [22901,22904,22910,22916,22925,22931,22934,22955,22964,22970,22985,22991])))))))) (.node 32495 (.node 27719 (.node 25526 (.node 24035 (.node 23369 (.node 23159 (.leaf [22994,23000,23051,23081,23090,23119,23120,23126,23129,23144,23150,23156]) (.node 23285 (.leaf [23159,23171,23174,23200,23210,23219,23225,23231,23234,23249,23255,23264]) (.leaf [23285,23291,23294,23309,23315,23324,23329,23330,23336,23339,23360,23368]))) (.node 23594 (.node 23459 (.leaf [23369,23375,23384,23390,23396,23399,23405,23414,23420,23426,23429,23450]) (.leaf [23459,23471,23474,23480,23489,23504,23534,23561,23564,23579,23585,23591])) (.node 23891 (.leaf [23594,23789,23810,23816,23819,23825,23831,23855,23863,23864,23870,23885]) (.leaf [23891,23894,23900,23906,23915,23921,23924,23969,23990,23996,23999,24029])))) (.node 24869 (.node 24350 (.node 24215 (.leaf [24035,24050,24059,24079,24080,24086,24089,24149,24164,24185,24200,24209]) (.leaf [24215,24236,24239,24245,24251,24275,24280,24281,24284,24290,24311,24329])) (.node 24523 (.leaf [24350,24356,24359,24365,24371,24380,24404,24440,24470,24479,24491,24521]) (.leaf [24523,24524,24530,24574,24575,24581,24776,24815,24824,24845,24850,24854]))) (.node 25211 (.node 25018 (.leaf [24869,24881,24905,24914,24959,24965,24979,24980,24986,24989,25015,25016]) (.leaf [25018,25019,25031,25049,25070,25076,25109,25139,25145,25154,25175,25184])) (.node 25394 (.leaf [25211,25214,25220,25241,25244,25310,25319,25346,25361,25376,25379,25385]) (.leaf [25394,25409,25430,25436,25439,25460,25474,25475,25481,25484,25513,25520]))))) (.node 26600 (.node 26134 (.node 25685 (.leaf [25526,25529,25535,25541,25550,25565,25574,25640,25670,25675,25678,25679]) (.node 26024 (.leaf [25685,25694,25706,25724,25739,25939,25945,25955,25964,25976,25979,26015]) (.leaf [26024,26039,26045,26054,26065,26066,26069,26099,26105,26111,26114,26129]))) (.node 26300 (.node 26219 (.leaf [26134,26141,26144,26164,26165,26171,26174,26180,26186,26189,26204,26210]) (.leaf [26219,26225,26231,26234,26261,26263,26264,26276,26279,26285,26291,26294])) (.node 26420 (.leaf [26300,26309,26335,26345,26354,26369,26375,26381,26384,26390,26396,26399]) (.leaf [26420,26429,26435,26441,26495,26504,26516,26519,26531,26540,26555,26594])))) (.node 27209 (.node 27005 (.node 26696 (.leaf [26600,26624,26636,26639,26659,26660,26665,26666,26669,26675,26681,26690]) (.leaf [26696,26699,26714,26729,26915,26924,26930,26939,26945,26954,26990,26999])) (.node 27101 (.leaf [27005,27014,27020,27029,27041,27050,27059,27080,27086,27089,27095,27100]) (.leaf [27101,27110,27116,27119,27155,27161,27164,27170,27176,27179,27185,27194]))) (.node 27494 (.node 27356 (.leaf [27209,27215,27221,27224,27245,27251,27269,27296,27319,27326,27329,27335]) (.leaf [27356,27359,27365,27380,27389,27416,27419,27425,27446,27449,27464,27485])) (.node 27605 (.leaf [27494,27500,27515,27524,27530,27536,27551,27554,27575,27581,27584,27595]) (.leaf [27605,27614,27629,27658,27659,27665,27674,27680,27689,27701,27704,27710])))))) (.node 29969 (.node 28805 (.node 28214 (.node 27854 (.leaf [27719,27740,27749,27755,27764,27779,27785,27794,27815,27821,27824,27839]) (.node 28124 (.leaf [27854,27860,27866,27869,27875,27881,27884,28076,28079,28109,28115,28121]) (.leaf [28124,28145,28150,28153,28154,28169,28175,28184,28190,28199,28205,28211]))) (.node 28499 (.node 28334 (.leaf [28214,28235,28244,28250,28256,28259,28265,28274,28280,28310,28319,28325]) (.leaf [28334,28349,28370,28379,28409,28420,28424,28430,28451,28454,28481,28484])) (.node 28700 (.leaf [28499,28514,28526,28529,28535,28544,28564,28580,28616,28646,28655,28679]) (.leaf [28700,28706,28709,28730,28736,28739,28745,28751,28760,28766,28769,28784])))) (.node 29533 (.node 29305 (.node 29114 (.leaf [28805,28829,28841,28859,28865,28874,29069,29081,29084,29090,29099,29111]) (.leaf [29114,29135,29140,29144,29171,29180,29204,29231,29246,29255,29279,29300])) (.node 29405 (.leaf [29305,29308,29309,29321,29324,29336,29339,29345,29354,29360,29369,29396]) (.leaf [29405,29410,29414,29435,29444,29464,29473,29480,29495,29510,29516,29531]))) (.node 29759 (.node 29660 (.leaf [29533,29555,29564,29570,29579,29594,29600,29605,29609,29639,29651,29654]) (.leaf [29660,29669,29675,29681,29689,29690,29696,29699,29729,29741,29744,29750])) (.node 29864 (.leaf [29759,29765,29774,29795,29803,29804,29810,29819,29825,29834,29849,29855]) (.leaf [29864,29885,29890,29891,29894,29899,29900,29909,29924,29930,29939,29968]))))) (.node 31295 (.node 30509 (.node 30224 (.leaf [29969,29981,29984,29990,29999,30014,30019,30020,30026,30029,30215,30221]) (.node 30389 (.leaf [30224,30239,30266,30269,30290,30299,30314,30320,30335,30350,30358,30359]) (.leaf [30389,30400,30404,30419,30425,30434,30460,30463,30464,30479,30494,30500]))) (.node 30761 (.node 30635 (.leaf [30509,30515,30524,30569,30575,30581,30590,30596,30599,30620,30628,30629]) (.leaf [30635,30644,30671,30674,30680,30686,30689,30710,30719,30734,30740,30755])) (.node 30995 (.leaf [30761,30764,30830,30884,30899,30905,30914,30929,30959,30965,30974,30989]) (.leaf [30995,31001,31004,31010,31019,31205,31214,31229,31244,31250,31256,31288])))) (.node 31844 (.node 31571 (.node 31454 (.leaf [31295,31304,31319,31331,31334,31349,31370,31391,31409,31421,31424,31445]) (.leaf [31454,31460,31484,31490,31496,31499,31504,31514,31534,31541,31544,31556])) (.node 31751 (.leaf [31571,31574,31615,31625,31634,31649,31655,31670,31679,31709,31715,31745]) (.leaf [31751,31775,31790,31799,31805,31814,31820,31826,31829,31834,31835,31841]))) (.node 32114 (.node 31985 (.leaf [31844,31865,31874,31901,31904,31919,31939,31948,31949,31955,31964,31976]) (.leaf [31985,31991,31994,32006,32009,32029,32030,32039,32066,32081,32084,32105])) (.node 32366 (.leaf [32114,32129,32144,32150,32156,32159,32164,32165,32170,32174,32360,32365]) (.leaf [32366,32369,32390,32399,32405,32414,32435,32444,32459,32471,32480,32489]))))))) (.node 36839 (.node 34679 (.node 33479 (.node 32906 (.node 32621 (.leaf [32495,32501,32504,32531,32534,32540,32549,32555,32579,32600,32606,32615]) (.node 32729 (.leaf [32621,32624,32630,32639,32645,32654,32666,32669,32689,32690,32699,32714]) (.leaf [32729,32735,32774,32786,32804,32816,32819,32825,32834,32870,32876,32885]))) (.node 33116 (.node 33035 (.leaf [32906,32909,32939,32945,32954,32960,32969,32975,32984,32990,32999,33029]) (.leaf [33035,33040,33044,33056,33059,33065,33070,33071,33074,33095,33104,33110])) (.node 33380 (.leaf [33116,33119,33125,33134,33149,33161,33164,33350,33356,33359,33365,33374]) (.leaf [33380,33389,33404,33425,33430,33434,33440,33449,33455,33461,33464,33476])))) (.node 34040 (.node 33764 (.node 33599 (.leaf [33479,33485,33494,33521,33524,33529,33545,33551,33554,33566,33590,33596]) (.leaf [33599,33626,33629,33635,33641,33656,33659,33686,33689,33710,33734,33761])) (.node 33950 (.leaf [33764,33794,33821,33845,33854,33860,33875,33884,33898,33899,33920,33926]) (.leaf [33950,33956,33959,33974,33980,33986,33989,34010,34019,34024,34031,34034]))) (.node 34289 (.node 34154 (.leaf [34040,34055,34084,34093,34100,34109,34124,34130,34136,34139,34145,34150]) (.leaf [34154,34184,34190,34199,34214,34220,34229,34259,34271,34274,34280,34286])) (.node 34585 (.leaf [34289,34304,34309,34310,34315,34316,34319,34505,34541,34544,34550,34559]) (.leaf [34585,34586,34589,34595,34604,34610,34619,34625,34631,34640,34646,34649]))))) (.node 35630 (.node 34979 (.node 34784 (.leaf [34679,34685,34690,34694,34706,34709,34715,34724,34753,34754,34769,34781]) (.node 34880 (.leaf [34784,34796,34799,34805,34814,34841,34844,34850,34856,34859,34865,34874]) (.leaf [34880,34889,34915,34916,34919,34925,34931,34946,34949,34961,34964,34976]))) (.node 35246 (.node 35144 (.leaf [34979,35000,35009,35039,35044,35054,35075,35084,35099,35111,35129,35141]) (.leaf [35144,35164,35165,35174,35179,35180,35189,35204,35210,35216,35219,35239])) (.node 35504 (.leaf [35246,35248,35249,35264,35276,35279,35285,35291,35300,35306,35309,35501]) (.leaf [35504,35519,35525,35531,35534,35546,35549,35578,35579,35594,35609,35624])))) (.node 36194 (.node 35906 (.node 35759 (.leaf [35630,35636,35639,35666,35675,35690,35696,35705,35711,35744,35750,35756]) (.leaf [35759,35771,35780,35789,35795,35801,35804,35831,35834,35855,35876,35879])) (.node 36035 (.leaf [35906,35915,35921,35924,35939,35954,35960,35990,35996,35999,36005,36010]) (.leaf [36035,36044,36065,36070,36080,36089,36101,36104,36116,36119,36134,36191]))) (.node 36419 (.node 36290 (.leaf [36194,36200,36206,36209,36236,36238,36239,36245,36251,36260,36281,36284]) (.leaf [36290,36299,36320,36341,36344,36350,36359,36365,36371,36374,36395,36410])) (.node 36725 (.leaf [36419,36434,36449,36461,36464,36656,36659,36680,36686,36695,36701,36704]) (.leaf [36725,36733,36734,36749,36755,36761,36764,36770,36779,36785,36794,36824])))))) (.node 38960 (.node 37781 (.node 37160 (.node 36956 (.leaf [36839,36854,36860,36896,36899,36905,36914,36920,36929,36935,36944,36950]) (.node 37064 (.leaf [36956,36959,36980,36986,36989,36994,37004,37016,37019,37034,37055,37061]) (.leaf [37064,37070,37076,37079,37085,37094,37106,37109,37115,37120,37124,37151]))) (.node 37409 (.node 37274 (.leaf [37160,37166,37175,37184,37190,37199,37225,37235,37244,37250,37259,37271]) (.leaf [37274,37286,37310,37319,37340,37346,37355,37364,37391,37393,37400,37406])) (.node 37685 (.leaf [37409,37415,37421,37424,37445,37451,37454,37640,37649,37661,37664,37679]) (.leaf [37685,37691,37693,37694,37721,37724,37730,37739,37745,37754,37760,37769])))) (.node 38261 (.node 37994 (.node 37888 (.leaf [37781,37784,37811,37814,37820,37835,37841,37844,37849,37856,37859,37886]) (.leaf [37888,37889,37895,37901,37904,37916,37919,37925,37931,37940,37946,37949])) (.node 38165 (.leaf [37994,38014,38045,38066,38075,38090,38105,38110,38111,38135,38141,38150]) (.leaf [38165,38171,38174,38179,38189,38219,38225,38234,38240,38246,38249,38255]))) (.node 38519 (.node 38381 (.leaf [38261,38270,38276,38279,38300,38320,38330,38339,38345,38351,38354,38375]) (.leaf [38381,38383,38396,38399,38420,38429,38435,38444,38465,38474,38486,38504])) (.node 38834 (.leaf [38519,38540,38545,38549,38555,38564,38594,38600,38609,38801,38804,38825]) (.leaf [38834,38840,38849,38869,38879,38891,38894,38909,38921,38924,38930,38939]))))) (.node 39926 (.node 39340 (.node 39074 (.leaf [38960,38969,38984,38999,39011,39014,39044,39050,39056,39059,39065,39071]) (.node 39221 (.leaf [39074,39089,39095,39101,39104,39134,39140,39149,39164,39170,39179,39209]) (.leaf [39221,39224,39230,39239,39254,39259,39260,39266,39269,39305,39314,39335]))) (.node 39569 (.node 39419 (.leaf [39340,39341,39344,39364,39365,39374,39380,39386,39389,39395,39404,39410]) (.leaf [39419,39434,39461,39464,39479,39491,39494,39506,39509,39539,39554,39560])) (.node 39839 (.leaf [39569,39575,39584,39590,39596,39599,39785,39794,39809,39815,39824,39830]) (.leaf [39839,39865,39866,39869,39875,39884,39899,39905,39911,39914,39920,39925])))) (.node 40409 (.node 40226 (.node 40049 (.leaf [39926,39929,39956,39959,39971,39974,39980,39989,40004,40030,40034,40040]) (.leaf [40049,40064,40076,40079,40094,40136,40139,40160,40166,40169,40196,40199])) (.node 40316 (.leaf [40226,40229,40241,40244,40250,40259,40286,40289,40295,40300,40301,40304]) (.leaf [40316,40319,40325,40334,40355,40364,40376,40379,40391,40394,40400,40406]))) (.node 40619 (.node 40526 (.leaf [40409,40421,40424,40445,40454,40460,40469,40475,40484,40490,40499,40520]) (.leaf [40526,40528,40529,40535,40544,40556,40559,40565,40574,40580,40586,40589])) (.node 40739 (.leaf [40619,40631,40634,40640,40649,40661,40664,40685,40694,40700,40709,40724]) (.leaf [40739])))))))))

set_option maxRecDepth 100000 in
private def t3 : Tree :=
  (.node 22085 (.node 11479 (.node 6659 (.node 4256 (.node 3065 (.node 2549 (.leaf [2329,2335,2336,2344,2381,2384,2471,2474,2495,2525,2534,2548]) (.node 2845 (.leaf [2549,2569,2594,2624,2630,2639,2674,2699,2734,2750,2771,2780]) (.leaf [2845,2849,2864,2870,2899,2909,2945,2959,2999,3005,3010,3040]))) (.node 3731 (.node 3404 (.leaf [3065,3089,3095,3125,3134,3329,3359,3365,3374,3394,3395,3400]) (.leaf [3404,3419,3425,3449,3536,3568,3599,3658,3670,3671,3674,3701])) (.node 4034 (.leaf [3731,3776,3814,3854,3859,3860,3914,3929,3959,3986,3989,4025]) (.leaf [4034,4054,4085,4091,4106,4109,4115,4124,4153,4184,4235,4244])))) (.node 5501 (.node 4880 (.node 4739 (.leaf [4256,4286,4289,4484,4604,4609,4655,4661,4691,4694,4714,4724]) (.leaf [4739,4760,4775,4804,4805,4814,4819,4826,4844,4849,4850,4856])) (.node 5096 (.leaf [4880,4889,4910,4916,4925,4934,4975,4993,5044,5081,5084,5090]) (.leaf [5096,5099,5158,5189,5216,5225,5240,5249,5261,5275,5276,5470]))) (.node 5870 (.node 5653 (.leaf [5501,5504,5510,5519,5539,5549,5576,5585,5606,5609,5636,5638]) (.leaf [5653,5680,5704,5714,5735,5750,5759,5765,5803,5818,5819,5840])) (.node 6176 (.leaf [5870,5960,5990,6005,6011,6040,6059,6071,6101,6131,6161,6170]) (.leaf [6176,6215,6221,6224,6230,6236,6251,6299,6329,6364,6641,6656]))))) (.node 8579 (.node 7663 (.node 6899 (.node 6749 (.leaf [6659,6665,6671,6701,6704,6716,6719,6725,6731,6734,6740,6746]) (.leaf [6749,6794,6800,6805,6806,6815,6824,6830,6839,6866,6875,6884])) (.node 7334 (.leaf [6899,6914,6994,6995,7070,7085,7094,7199,7249,7250,7289,7303]) (.leaf [7334,7379,7394,7400,7409,7415,7424,7616,7619,7624,7655,7661]))) (.node 8150 (.node 7948 (.leaf [7663,7709,7715,7753,7781,7805,7829,7858,7874,7901,7918,7919]) (.leaf [7948,7964,8030,8039,8051,8066,8074,8120,8125,8128,8135,8144])) (.node 8410 (.leaf [8150,8180,8219,8225,8239,8248,8291,8309,8315,8320,8324,8390]) (.leaf [8410,8411,8414,8434,8444,8486,8489,8510,8534,8540,8555,8569])))) (.node 10228 (.node 9791 (.node 9313 (.leaf [8579,8801,8818,8905,8909,8930,9109,9115,9176,9280,9304,9310]) (.leaf [9313,9334,9356,9374,9430,9449,9455,9476,9530,9551,9566,9761])) (.node 9940 (.leaf [9791,9806,9829,9836,9839,9851,9854,9866,9869,9881,9890,9926]) (.leaf [9940,9943,9995,10003,10004,10016,10091,10093,10138,10160,10196,10226]))) (.node 11000 (.node 10511 (.leaf [10228,10265,10273,10301,10324,10330,10334,10384,10420,10423,10430,10436]) (.leaf [10511,10544,10556,10559,10660,10676,10709,10714,10720,10919,10964,10985])) (.node 11219 (.leaf [11000,11006,11021,11024,11039,11044,11090,11155,11165,11174,11186,11204]) (.leaf [11219,11239,11240,11254,11260,11270,11354,11360,11405,11420,11429,11435])))))) (.node 15914 (.node 13624 (.node 12449 (.node 12026 (.node 11915 (.leaf [11479,11486,11519,11585,11594,11624,11675,11681,11699,11705,11711,11905]) (.leaf [11915,11921,11924,11936,11939,11944,11950,11981,11999,12005,12011,12014])) (.node 12245 (.leaf [12026,12065,12071,12073,12095,12101,12119,12139,12148,12155,12161,12230]) (.leaf [12245,12274,12280,12344,12364,12394,12395,12410,12418,12425,12440,12445]))) (.node 13108 (.node 12613 (.leaf [12449,12469,12470,12485,12500,12515,12521,12535,12538,12574,12605,12611]) (.leaf [12613,12644,12650,12665,12689,12740,12745,12770,12815,12824,13091,13094])) (.node 13346 (.leaf [13108,13109,13130,13189,13235,13243,13265,13294,13310,13325,13331,13340]) (.leaf [13346,13349,13355,13390,13394,13424,13430,13435,13439,13459,13529,13574])))) (.node 14894 (.node 14293 (.node 13855 (.leaf [13624,13670,13691,13715,13721,13724,13754,13760,13790,13799,13805,13814]) (.leaf [13855,14054,14069,14135,14144,14180,14186,14218,14234,14263,14285,14291])) (.node 14645 (.leaf [14293,14330,14353,14429,14486,14489,14501,14509,14519,14546,14585,14590]) (.leaf [14645,14669,14714,14750,14756,14759,14801,14810,14816,14839,14849,14890]))) (.node 15470 (.node 15299 (.leaf [14894,14906,14924,14944,14954,14981,14999,15004,15014,15214,15239,15251]) (.leaf [15299,15314,15329,15340,15365,15380,15388,15395,15404,15410,15419,15455])) (.node 15644 (.leaf [15470,15485,15529,15544,15554,15583,15584,15611,15614,15620,15629,15635]) (.leaf [15644,15656,15664,15769,15791,15800,15829,15839,15860,15874,15883,15899]))))) (.node 17924 (.node 16864 (.node 16439 (.node 16316 (.leaf [15914,15935,15943,15959,15974,15989,15994,15995,16199,16204,16213,16264]) (.leaf [16316,16324,16331,16334,16363,16369,16376,16378,16399,16400,16429,16438])) (.node 16684 (.leaf [16439,16454,16466,16475,16481,16489,16495,16544,16594,16640,16654,16661]) (.leaf [16684,16693,16694,16699,16759,16775,16784,16796,16805,16814,16819,16829]))) (.node 17365 (.node 17024 (.leaf [16864,16880,16904,16925,16934,16955,16961,16964,16979,16985,16991,17021]) (.leaf [17024,17054,17068,17069,17089,17120,17126,17135,17144,17159,17353,17354])) (.node 17564 (.leaf [17365,17381,17419,17420,17428,17444,17450,17465,17489,17519,17525,17540]) (.leaf [17564,17609,17654,17674,17689,17699,17719,17759,17771,17789,17795,17885])))) (.node 19069 (.node 18641 (.node 18355 (.leaf [17924,17945,17960,17974,18028,18035,18056,18104,18116,18134,18340,18344]) (.leaf [18355,18374,18386,18389,18449,18476,18523,18530,18599,18611,18614,18620])) (.node 18884 (.leaf [18641,18643,18644,18688,18695,18745,18799,18806,18829,18836,18874,18881]) (.leaf [18884,18905,18920,18935,18950,18959,18964,18965,18995,19001,19025,19040]))) (.node 21710 (.node 19244 (.leaf [19069,19079,19085,19115,19135,19166,19174,19181,19196,19204,19211,19241]) (.leaf [19244,19256,19271,19274,19280,19286,19304,21641,21644,21671,21686,21689])) (.node 21854 (.leaf [21710,21725,21731,21740,21746,21749,21755,21761,21800,21815,21845,21853]) (.leaf [21854,21899,21905,21929,21935,21965,21974,21979,21989,22009,22064,22079]))))))) (.node 31904 (.node 26599 (.node 24200 (.node 22931 (.node 22385 (.leaf [22085,22100,22109,22174,22181,22204,22214,22295,22325,22334,22340,22379]) (.node 22739 (.leaf [22385,22415,22424,22429,22439,22640,22664,22699,22700,22715,22724,22736]) (.leaf [22739,22751,22835,22844,22870,22871,22873,22874,22880,22901,22910,22919]))) (.node 23524 (.node 23324 (.leaf [22931,22954,22955,22999,23000,23174,23200,23225,23234,23260,23263,23290]) (.leaf [23324,23335,23366,23375,23390,23405,23419,23420,23426,23459,23471,23500])) (.node 24044 (.leaf [23524,23531,23546,23561,23786,23864,23885,23906,23990,24025,24029,24035]) (.leaf [24044,24065,24080,24088,24110,24124,24131,24140,24149,24155,24184,24194])))) (.node 25339 (.node 24575 (.node 24395 (.leaf [24200,24215,24224,24230,24239,24245,24253,24280,24311,24319,24325,24349]) (.leaf [24395,24404,24409,24410,24470,24485,24494,24514,24515,24530,24554,24574])) (.node 25018 (.leaf [24575,24580,24584,24866,24881,24941,24956,24965,24971,24986,25009,25016]) (.leaf [25018,25031,25046,25061,25064,25105,25136,25153,25196,25265,25270,25295]))) (.node 26165 (.node 25721 (.leaf [25339,25346,25379,25429,25453,25511,25520,25544,25559,25625,25639,25649]) (.leaf [25721,25729,25934,25999,26024,26036,26065,26069,26099,26105,26114,26129])) (.node 26395 (.leaf [26165,26195,26204,26210,26219,26255,26269,26294,26305,26339,26366,26390]) (.leaf [26395,26398,26420,26443,26465,26501,26519,26540,26549,26564,26584,26591]))))) (.node 29234 (.node 27629 (.node 27125 (.node 26945 (.leaf [26599,26615,26621,26630,26675,26684,26696,26705,26711,26729,26914,26938]) (.leaf [26945,26960,26966,26969,27035,27044,27055,27058,27086,27094,27104,27116])) (.node 27385 (.leaf [27125,27131,27133,27160,27163,27164,27214,27215,27275,27298,27319,27326]) (.leaf [27385,27449,27494,27515,27524,27536,27551,27581,27584,27596,27605,27626]))) (.node 28309 (.node 27839 (.leaf [27629,27656,27658,27686,27689,27695,27701,27740,27761,27776,27794,27824]) (.leaf [27839,27851,27854,27860,27884,28100,28154,28184,28199,28250,28274,28289])) (.node 28700 (.leaf [28309,28310,28325,28355,28409,28490,28499,28529,28535,28571,28639,28676]) (.leaf [28700,28744,28781,28805,28841,28844,28856,29099,29159,29165,29186,29204])))) (.node 30494 (.node 29810 (.node 29533 (.leaf [29234,29255,29270,29299,29306,29308,29339,29345,29351,29390,29398,29501]) (.leaf [29533,29585,29594,29636,29675,29684,29690,29699,29741,29744,29771,29774])) (.node 30014 (.leaf [29810,29819,29846,29885,29915,29930,29959,29960,29975,29990,29999,30005]) (.leaf [30014,30029,30220,30254,30296,30299,30326,30344,30359,30389,30395,30434]))) (.node 31304 (.node 30761 (.leaf [30494,30524,30551,30554,30559,30569,30584,30590,30656,30665,30674,30731]) (.leaf [30761,30844,30884,30980,30995,31010,31220,31228,31244,31249,31259,31295])) (.node 31616 (.leaf [31304,31339,31394,31420,31460,31484,31505,31510,31556,31558,31586,31609]) (.leaf [31616,31619,31675,31699,31723,31754,31799,31805,31814,31820,31835,31841])))))) (.node 36284 (.node 34124 (.node 33101 (.node 32570 (.node 32150 (.leaf [31904,31919,31946,31949,31964,31994,31999,32038,32060,32105,32135,32141]) (.leaf [32150,32369,32383,32441,32474,32480,32501,32503,32525,32540,32555,32564])) (.node 32824 (.leaf [32570,32599,32645,32669,32704,32735,32744,32774,32780,32789,32795,32804]) (.leaf [32824,32879,32900,32909,32929,32960,32981,33026,33056,33065,33071,33095]))) (.node 33626 (.node 33404 (.leaf [33101,33110,33116,33119,33125,33131,33140,33146,33149,33359,33380,33401]) (.leaf [33404,33424,33434,33479,33485,33554,33566,33568,33569,33598,33605,33620])) (.node 33869 (.leaf [33626,33629,33659,33686,33688,33760,33761,33770,33785,33823,33845,33866]) (.leaf [33869,33889,33926,33929,33935,33941,33959,33986,34019,34046,34055,34109])))) (.node 35189 (.node 34639 (.node 34289 (.leaf [34124,34139,34145,34175,34190,34195,34198,34214,34250,34255,34274,34286]) (.leaf [34289,34295,34304,34319,34513,34514,34559,34579,34588,34589,34619,34625])) (.node 34916 (.leaf [34639,34646,34685,34744,34753,34834,34841,34844,34849,34865,34874,34909]) (.leaf [34916,34918,34934,35000,35023,35075,35083,35090,35105,35114,35174,35185]))) (.node 35833 (.node 35594 (.leaf [35189,35201,35204,35219,35248,35264,35270,35279,35285,35300,35308,35569]) (.leaf [35594,35624,35630,35639,35666,35675,35713,35734,35735,35743,35750,35771])) (.node 36086 (.leaf [35833,35876,35878,35899,35908,35915,36010,36011,36034,36041,36064,36074]) (.leaf [36086,36110,36116,36119,36124,36164,36194,36206,36238,36254,36266,36269]))))) (.node 38510 (.node 37664 (.node 37001 (.node 36755 (.leaf [36284,36290,36335,36364,36394,36403,36440,36446,36461,36658,36659,36689]) (.leaf [36755,36761,36815,36824,36854,36889,36898,36899,36914,36944,36979,36994])) (.node 37289 (.leaf [37001,37019,37034,37054,37091,37124,37199,37219,37229,37235,37256,37265]) (.leaf [37289,37316,37318,37319,37333,37349,37364,37400,37406,37430,37439,37454]))) (.node 38159 (.node 37934 (.leaf [37664,37685,37690,37714,37724,37775,37856,37858,37879,37886,37888,37916]) (.leaf [37934,37946,37975,37979,38020,38044,38051,38081,38090,38135,38140,38141])) (.node 38323 (.leaf [38159,38171,38186,38209,38231,38246,38255,38261,38305,38309,38315,38320]) (.leaf [38323,38330,38345,38350,38354,38375,38380,38390,38396,38414,38440,38489])))) (.node 39589 (.node 39133 (.node 38929 (.leaf [38510,38539,38576,38600,38609,38818,38869,38870,38879,38894,38909,38915]) (.leaf [38929,38938,38939,38969,38975,39005,39034,39050,39074,39095,39104,39130])) (.node 39269 (.leaf [39133,39139,39146,39149,39170,39175,39179,39199,39209,39230,39236,39260]) (.leaf [39269,39299,39310,39311,39335,39364,39370,39425,39461,39470,39494,39581]))) (.node 40424 (.node 40046 (.leaf [39589,39596,39599,39809,39866,39911,39914,39919,39929,40003,40025,40033]) (.leaf [40046,40093,40129,40168,40241,40256,40258,40310,40316,40324,40354,40391])) (.node 40709 (.leaf [40424,40445,40465,40544,40550,40565,40589,40619,40649,40655,40664,40684]) (.leaf [40709,40715,40721,40730,40736]))))))))

set_option maxRecDepth 100000 in
private def t4 : Tree :=
  (.node 23006 (.node 12155 (.node 6791 (.node 3746 (.leaf [2330,2339,2384,2501,2705,2750,2789,3044,3320,3350,3524,3614]) (.node 5630 (.leaf [3746,4025,4034,4100,4574,4676,4685,4856,4931,5135,5186,5261]) (.leaf [5630,5840,6005,6050,6080,6164,6170,6221,6224,6245,6671,6719]))) (.node 8390 (.leaf [6791,6821,6881,6980,6989,7079,7205,7214,7700,7736,7784,7940]) (.node 10955 (.leaf [8390,8399,8444,8981,9026,9146,9386,9389,9785,10181,10505,10535]) (.leaf [10955,11030,11294,11330,11660,11690,11696,11900,11906,11990,12020,12116])))) (.node 15365 (.node 12650 (.leaf [12155,12185,12191,12350,12425,12449,12485,12494,12515,12521,12560,12596]) (.node 14075 (.leaf [12650,12680,12845,13109,13145,13151,13181,13271,13316,13340,13595,13805]) (.leaf [14075,14096,14300,14636,14711,14714,14744,14825,14915,14924,14999,15251]))) (.node 18836 (.node 17054 (.leaf [15365,15395,15560,15575,15584,15734,16289,16574,16730,16880,16970,17024]) (.leaf [17054,17105,17435,17516,17561,17684,18014,18056,18554,18599,18626,18710])) (.node 21890 (.leaf [18836,18869,18881,18956,18995,19025,19115,21680,21725,21830,21839,21845]) (.leaf [21890,22184,22259,22304,22325,22334,22625,22664,22676,22721,22724,22751]))))) (.node 31460 (.node 27005 (.node 24800 (.leaf [23006,23285,23405,23414,23486,23570,23870,23951,23981,24236,24305,24326]) (.node 25976 (.leaf [24800,24860,24899,24980,24986,24989,25031,25064,25316,25430,25481,25550]) (.leaf [25976,25979,26054,26141,26216,26345,26450,26594,26636,26915,26945,26966]))) (.node 29105 (.leaf [27005,27206,27536,27575,27605,27695,27794,27839,28115,28325,28529,28685]) (.node 30389 (.leaf [29105,29150,29516,29594,29600,29654,29729,29765,29771,29810,29975,30011]) (.leaf [30389,30416,30554,30575,30584,30590,30635,30740,30800,30929,31214,31424])))) (.node 35495 (.node 32945 (.leaf [31460,31469,31664,31961,31985,32030,32156,32531,32579,32615,32780,32855]) (.node 34214 (.leaf [32945,33056,33116,33395,33440,33476,33479,33641,33779,33890,34040,34055]) (.leaf [34214,34226,34274,34514,34769,34796,34886,34925,35006,35054,35195,35291]))) (.node 38339 (.node 37025 (.leaf [35495,35855,35876,35954,36029,36089,36275,36365,36686,36740,36860,36905]) (.leaf [37025,37031,37199,37235,37274,37679,37685,37904,38141,38171,38231,38309])) (.node 40664 (.leaf [38339,38969,39794,39956,40076,40235,40325,40445,40565,40619,40649,40655]) (.leaf [40664,40709,40736,40739]))))))

set_option maxRecDepth 100000 in
private def t5 : Tree :=
  (.node 22814 (.node 11354 (.node 6145 (.node 4109 (.node 3460 (.leaf [2339,2384,2429,2444,2578,2684,2705,2744,2846,3074,3329,3343]) (.leaf [3460,3494,3529,3605,3776,3835,3836,3854,3869,4030,4076,4091])) (.node 4916 (.leaf [4109,4475,4480,4495,4498,4514,4558,4589,4595,4604,4835,4859]) (.leaf [4916,4975,5099,5189,5210,5234,5275,5564,5594,5651,5680,6074]))) (.node 7865 (.node 6989 (.leaf [6145,6148,6179,6199,6251,6254,6664,6719,6734,6749,6824,6959]) (.leaf [6989,7000,7004,7034,7079,7093,7138,7154,7160,7360,7610,7634])) (.node 8815 (.leaf [7865,7874,7904,7948,8015,8060,8219,8225,8275,8290,8294,8375]) (.node 10256 (.leaf [8815,8951,8954,9116,9280,9305,9350,9568,9754,10034,10165,10219]) (.leaf [10256,10331,10438,10439,10529,10535,10555,11129,11189,11276,11339,11351]))))) (.node 15644 (.node 13409 (.node 12748 (.leaf [11354,11920,11930,11996,12250,12280,12478,12509,12524,12581,12614,12689]) (.leaf [12748,12800,12859,13105,13109,13181,13270,13274,13304,13390,13405,13408])) (.node 14555 (.leaf [13409,13424,13469,13570,13600,13630,13799,13855,14120,14159,14255,14324]) (.node 14945 (.leaf [14555,14590,14594,14645,14651,14720,14735,14744,14759,14804,14819,14834]) (.leaf [14945,14969,15209,15239,15254,15275,15374,15445,15485,15575,15584,15635])))) (.node 17845 (.node 16439 (.leaf [15644,15749,15809,15959,16199,16229,16289,16304,16319,16355,16430,16438]) (.leaf [16439,16445,16466,16570,16619,16646,16766,16805,17030,17456,17564,17684])) (.node 18629 (.leaf [17845,17849,18041,18125,18356,18410,18440,18500,18505,18554,18575,18614]) (.node 21815 (.leaf [18629,18640,18850,19009,19045,19075,19109,19265,19289,21734,21755,21775]) (.leaf [21815,21839,21899,22004,22018,22019,22340,22349,22394,22630,22669,22810])))))) (.node 31799 (.node 26969 (.node 25270 (.node 24284 (.leaf [22814,22844,22864,23195,23366,23414,23471,23501,23855,23900,24041,24125]) (.leaf [24284,24289,24463,24524,24569,24580,24845,24854,24988,25019,25049,25190])) (.node 26051 (.leaf [25270,25379,25394,25505,25535,25616,25669,25934,25976,26009,26015,26039]) (.leaf [26051,26204,26269,26335,26384,26594,26624,26639,26669,26684,26714,26923]))) (.node 29159 (.node 27674 (.leaf [26969,27014,27029,27055,27103,27155,27268,27319,27415,27416,27539,27611]) (.leaf [27674,27695,27779,28121,28213,28235,28243,28475,28649,28754,28859,29084])) (.node 29939 (.leaf [29159,29245,29354,29495,29609,29654,29660,29669,29684,29735,29906,29908]) (.node 30949 (.leaf [29939,30224,30268,30314,30419,30479,30544,30596,30791,30850,30896,30929]) (.leaf [30949,30980,31213,31214,31244,31420,31450,31496,31558,31739,31780,31784]))))) (.node 36269 (.node 33059 (.node 32579 (.leaf [31799,31805,31834,31840,32054,32105,32120,32414,32434,32486,32534,32564]) (.leaf [32579,32599,32609,32624,32639,32689,32729,32789,32819,32879,32906,33020])) (.node 34189 (.leaf [33059,33073,33131,33395,33431,33476,33479,33538,33695,33809,34064,34184]) (.node 35210 (.leaf [34189,34529,34595,34745,34769,34844,34879,34889,34940,34969,35051,35188]) (.leaf [35210,35504,35534,35635,35659,35756,35765,35849,35909,36035,36164,36194])))) (.node 38579 (.node 37325 (.leaf [36269,36404,36673,36749,36764,36836,36989,37055,37181,37229,37259,37319]) (.leaf [37325,37439,37679,37714,37895,38000,38053,38149,38165,38219,38411,38510])) (.node 39500 (.leaf [38579,38795,38834,39089,39130,39161,39169,39200,39224,39259,39365,39410]) (.node 40571 (.leaf [39500,39505,39569,39806,39839,40136,40226,40303,40304,40330,40528,40529]) (.leaf [40571,40585])))))))

set_option maxRecDepth 100000 in
private def t6 : Tree :=
  (.node 22220 (.node 11294 (.node 6656 (.node 4481 (.node 3109 (.node 2614 (.node 2455 (.leaf [2336,2339,2360,2366,2369,2375,2381,2384,2420,2426,2429,2449]) (.leaf [2455,2458,2495,2501,2504,2525,2534,2540,2546,2549,2585,2594])) (.node 2759 (.leaf [2614,2620,2623,2660,2666,2669,2690,2696,2699,2705,2711,2750]) (.node 2944 (.leaf [2759,2779,2825,2831,2834,2855,2861,2864,2876,2879,2915,2924]) (.leaf [2944,2950,2953,2990,2996,2999,3020,3029,3041,3080,3086,3089])))) (.node 3778 (.node 3439 (.leaf [3109,3118,3326,3329,3350,3356,3359,3365,3371,3374,3410,3419]) (.node 3581 (.leaf [3439,3445,3485,3491,3494,3515,3521,3524,3530,3536,3539,3575]) (.leaf [3581,3584,3610,3613,3650,3680,3686,3695,3701,3740,3746,3769]))) (.node 3980 (.leaf [3778,3821,3824,3845,3851,3854,3860,3866,3905,3914,3934,3940]) (.node 4145 (.leaf [3980,3986,3989,4010,4016,4019,4025,4031,4070,4079,4099,4108]) (.leaf [4145,4151,4154,4175,4184,4196,4199,4235,4241,4244,4264,4270]))))) (.node 5471 (.node 4811 (.node 4600 (.leaf [4481,4484,4505,4511,4514,4520,4526,4529,4565,4571,4574,4594]) (.leaf [4600,4640,4646,4649,4670,4676,4685,4691,4694,4730,4765,4805])) (.node 4979 (.leaf [4811,4814,4835,4844,4850,4856,4859,4904,4924,4930,4933,4970]) (.node 5171 (.leaf [4979,5000,5009,5015,5021,5024,5060,5069,5135,5141,5144,5165]) (.leaf [5171,5174,5180,5186,5189,5225,5231,5234,5254,5260,5263,5465])))) (.node 5969 (.node 5639 (.leaf [5471,5474,5495,5501,5504,5510,5516,5519,5555,5561,5564,5590]) (.node 5795 (.leaf [5639,5660,5666,5669,5675,5681,5684,5720,5729,5749,5755,5758]) (.leaf [5795,5801,5825,5831,5840,5846,5849,5885,5894,5914,5920,5960]))) (.node 6155 (.leaf [5969,5990,5996,5999,6011,6014,6050,6056,6059,6088,6125,6131]) (.node 6320 (.leaf [6155,6161,6164,6170,6176,6179,6221,6224,6253,6290,6296,6299]) (.leaf [6320,6326,6329,6341,6344,6380,6389,6409,6620,6626,6629,6650])))))) (.node 8816 (.node 7661 (.node 6989 (.node 6824 (.leaf [6656,6659,6671,6710,6716,6719,6739,6745,6748,6785,6794,6815]) (.leaf [6824,6836,6839,6875,6881,6884,6904,6913,6950,6956,6959,6980])) (.node 7166 (.leaf [6989,6995,7001,7004,7040,7049,7069,7078,7121,7145,7151,7154]) (.node 7334 (.leaf [7166,7169,7205,7214,7234,7243,7286,7289,7316,7319,7325,7331]) (.leaf [7334,7370,7379,7405,7408,7610,7616,7619,7640,7646,7649,7655])))) (.node 8150 (.node 7814 (.leaf [7661,7664,7700,7706,7709,7729,7735,7738,7775,7781,7784,7805]) (.node 7985 (.leaf [7814,7820,7826,7829,7865,7871,7874,7894,7900,7940,7949,7970]) (.leaf [7985,7991,7994,8036,8039,8065,8105,8111,8114,8135,8141,8144]))) (.node 8321 (.leaf [8150,8156,8195,8201,8204,8224,8230,8270,8276,8279,8300,8309]) (.node 8474 (.leaf [8321,8324,8360,8366,8369,8389,8395,8398,8435,8441,8444,8465]) (.leaf [8474,8480,8486,8489,8525,8531,8534,8554,8765,8771,8774,8810]))))) (.node 10039 (.node 9266 (.node 9055 (.leaf [8816,8855,8861,8864,8884,8890,8893,8975,8981,8984,9026,9049]) (.leaf [9055,9095,9101,9104,9146,9149,9185,9191,9194,9214,9220,9223])) (.node 9524 (.leaf [9266,9296,9305,9359,9379,9385,9388,9425,9461,9470,9476,9521]) (.node 9874 (.leaf [9524,9544,9550,9553,9755,9761,9791,9800,9806,9809,9851,9854]) (.leaf [9874,9880,9883,9920,9926,9929,9950,9956,9965,9974,10016,10019])))) (.node 10610 (.node 10204 (.leaf [10039,10045,10048,10091,10115,10121,10124,10130,10136,10139,10181,10184]) (.node 10378 (.leaf [10204,10213,10256,10280,10286,10289,10295,10301,10304,10349,10369,10375]) (.leaf [10378,10421,10424,10451,10454,10460,10466,10469,10511,10534,10540,10586]))) (.node 10961 (.leaf [10610,10619,10631,10634,10676,10699,10705,10708,10910,10919,10940,10949]) (.node 11120 (.leaf [10961,10964,11000,11006,11029,11035,11038,11075,11084,11105,11111,11114]) (.leaf [11120,11126,11129,11165,11171,11174,11200,11240,11270,11279,11285,11291]))))))) (.node 15725 (.node 13550 (.node 12395 (.node 11698 (.node 11501 (.leaf [11294,11330,11336,11339,11365,11405,11414,11435,11444,11456,11459,11495]) (.leaf [11501,11504,11524,11533,11570,11576,11579,11600,11606,11609,11660,11666])) (.node 12025 (.leaf [11698,11900,11909,11930,11936,11939,11945,11954,11990,11996,11999,12019]) (.node 12184 (.leaf [12025,12065,12071,12074,12095,12101,12104,12110,12116,12119,12155,12164]) (.leaf [12184,12193,12236,12260,12266,12275,12284,12326,12329,12349,12355,12358])))) (.node 12844 (.node 12560 (.leaf [12395,12401,12404,12425,12440,12449,12485,12491,12494,12514,12520,12523]) (.node 12679 (.leaf [12560,12566,12569,12590,12596,12599,12605,12611,12614,12650,12656,12659]) (.leaf [12679,12685,12688,12725,12755,12761,12764,12770,12776,12779,12815,12824]))) (.node 13183 (.leaf [12844,13055,13061,13064,13085,13091,13094,13106,13145,13151,13154,13180]) (.node 13345 (.leaf [13183,13220,13226,13229,13256,13259,13265,13271,13274,13310,13319,13339]) (.leaf [13345,13385,13394,13424,13430,13436,13439,13475,13484,13504,13510,13513]))))) (.node 14585 (.node 13843 (.node 13724 (.leaf [13550,13559,13580,13595,13604,13640,13649,13669,13675,13678,13715,13721]) (.leaf [13724,13745,13751,13754,13760,13766,13769,13805,13811,13814,13834,13840])) (.node 14240 (.leaf [13843,14045,14051,14084,14090,14096,14099,14135,14144,14164,14173,14210]) (.node 14420 (.leaf [14240,14246,14255,14264,14300,14306,14309,14329,14335,14338,14381,14411]) (.leaf [14420,14426,14465,14471,14474,14503,14540,14546,14549,14570,14576,14579])))) (.node 15236 (.node 14744 (.leaf [14585,14591,14630,14639,14659,14665,14668,14705,14711,14714,14735,14741]) (.node 14900 (.leaf [14744,14750,14756,14759,14795,14801,14804,14824,14830,14833,14870,14879]) (.leaf [14900,14906,14909,14921,14924,14960,14966,14969,14995,15200,15209,15230]))) (.node 15374 (.leaf [15236,15239,15251,15254,15290,15296,15299,15319,15325,15328,15365,15371]) (.node 15539 (.leaf [15374,15401,15404,15410,15416,15419,15455,15461,15464,15484,15530,15536]) (.leaf [15539,15560,15566,15569,15575,15581,15584,15620,15626,15629,15695,15701])))))) (.node 17849 (.node 16736 (.node 16235 (.node 15899 (.leaf [15725,15731,15749,15785,15791,15794,15814,15820,15860,15869,15890,15896]) (.leaf [15899,15905,15911,15914,15950,15956,15959,15979,16199,16220,16226,16229])) (.node 16409 (.leaf [16235,16241,16244,16280,16286,16289,16309,16315,16361,16385,16394,16406]) (.node 16574 (.leaf [16409,16445,16451,16454,16474,16480,16520,16526,16529,16550,16565,16571]) (.leaf [16574,16610,16616,16639,16645,16648,16685,16691,16694,16721,16724,16730])))) (.node 17384 (.node 16895 (.leaf [16736,16739,16775,16781,16784,16804,16810,16850,16856,16859,16880,16889]) (.node 17069 (.leaf [16895,16901,16904,16940,16949,16969,16975,17021,17024,17054,17060,17066]) (.leaf [17069,17105,17111,17114,17134,17140,17143,17345,17351,17354,17375,17381]))) (.node 17540 (.leaf [17384,17390,17396,17399,17435,17441,17444,17464,17470,17473,17510,17519]) (.node 17705 (.leaf [17540,17549,17555,17561,17564,17600,17609,17629,17638,17675,17681,17684]) (.leaf [17705,17714,17726,17729,17765,17771,17774,17794,17800,17803,17840,17846]))))) (.node 18949 (.node 18386 (.node 18059 (.leaf [17849,17870,17891,17930,17959,17965,17968,18005,18014,18035,18044,18056]) (.leaf [18059,18095,18101,18124,18130,18133,18335,18341,18365,18371,18374,18380])) (.node 18554 (.leaf [18386,18389,18425,18431,18434,18454,18460,18463,18506,18530,18545,18551]) (.node 18761 (.leaf [18554,18590,18599,18619,18625,18628,18665,18695,18701,18710,18716,18755]) (.leaf [18761,18784,18793,18836,18839,18860,18869,18875,18881,18884,18920,18929])))) (.node 21754 (.node 19120 (.leaf [18949,18955,18958,18995,19001,19004,19034,19040,19046,19085,19091,19094]) (.node 19279 (.leaf [19120,19123,19160,19169,19196,19199,19205,19211,19214,19250,19256,19259]) (.leaf [19279,19288,21635,21641,21644,21674,21680,21686,21689,21725,21731,21734]))) (.node 21896 (.leaf [21754,21760,21763,21800,21806,21809,21830,21839,21845,21851,21854,21890]) (.node 22061 (.leaf [21896,21899,21919,21928,21965,21974,21995,22001,22004,22016,22019,22055]) (.leaf [22061,22064,22090,22093,22130,22136,22139,22160,22166,22169,22181,22184])))))))) (.node 31409 (.node 26585 (.node 24374 (.node 23171 (.node 22679 (.node 22346 (.leaf [22220,22226,22229,22249,22255,22295,22301,22304,22325,22331,22334,22340]) (.leaf [22346,22349,22385,22394,22414,22420,22625,22655,22661,22664,22670,22676])) (.node 22835 (.leaf [22679,22715,22721,22724,22744,22750,22790,22796,22799,22820,22826,22829]) (.node 23000 (.leaf [22835,22841,22844,22880,22886,22889,22909,22915,22918,22955,22964,22985]) (.leaf [23000,23006,23009,23051,23080,23083,23120,23126,23129,23156,23159,23165])))) (.node 23831 (.node 23321 (.leaf [23171,23174,23210,23216,23219,23239,23245,23248,23285,23291,23294,23315]) (.node 23459 (.leaf [23321,23324,23330,23336,23339,23375,23384,23404,23410,23413,23450,23456]) (.leaf [23459,23480,23489,23495,23501,23540,23546,23549,23569,23786,23810,23819]))) (.node 23996 (.leaf [23831,23834,23870,23876,23879,23905,23908,23945,23975,23981,23984,23990]) (.node 24209 (.leaf [23996,23999,24035,24044,24064,24073,24110,24140,24149,24161,24200,24206]) (.leaf [24209,24235,24275,24281,24284,24305,24311,24314,24326,24329,24365,24371]))))) (.node 25390 (.node 24860 (.node 24494 (.leaf [24374,24394,24400,24403,24440,24446,24449,24470,24476,24479,24485,24491]) (.leaf [24494,24530,24536,24539,24559,24568,24779,24800,24806,24815,24821,24824])) (.node 24989 (.leaf [24860,24866,24869,24889,24895,24935,24941,24965,24971,24974,24980,24986]) (.node 25271 (.leaf [24989,25031,25054,25063,25100,25130,25136,25139,25151,25199,25228,25265]) (.leaf [25271,25274,25295,25301,25304,25310,25316,25319,25355,25361,25364,25384])))) (.node 26015 (.node 25529 (.leaf [25390,25393,25430,25436,25439,25460,25466,25469,25475,25481,25520,25526]) (.node 25694 (.leaf [25529,25549,25558,25595,25601,25604,25625,25631,25640,25646,25685,25691]) (.leaf [25694,25714,25720,25723,25925,25931,25934,25955,25961,25964,25970,25976]))) (.node 26135 (.leaf [26015,26021,26024,26044,26050,26053,26090,26096,26099,26120,26126,26129]) (.node 26374 (.leaf [26135,26144,26180,26189,26209,26261,26264,26294,26300,26306,26345,26354]) (.leaf [26374,26383,26420,26450,26456,26459,26465,26474,26510,26516,26539,26548])))))) (.node 29066 (.node 27581 (.node 27014 (.node 26710 (.leaf [26585,26591,26594,26615,26621,26624,26630,26636,26675,26681,26684,26704]) (.leaf [26710,26915,26921,26924,26945,26951,26954,26960,26966,26969,27005,27011])) (.node 27179 (.leaf [27014,27034,27040,27043,27080,27086,27089,27116,27119,27125,27170,27176]) (.node 27416 (.leaf [27179,27199,27251,27275,27290,27296,27299,27335,27341,27364,27373,27410]) (.leaf [27416,27440,27446,27449,27455,27461,27464,27509,27529,27535,27538,27575])))) (.node 28325 (.node 27740 (.leaf [27581,27584,27605,27614,27626,27629,27665,27671,27674,27694,27700,27703]) (.node 28106 (.leaf [27740,27749,27770,27776,27779,27791,27830,27839,27859,28076,28079,28100]) (.leaf [28106,28109,28160,28169,28195,28198,28235,28241,28244,28265,28271,28289]))) (.node 28490 (.leaf [28325,28334,28354,28363,28400,28406,28409,28430,28436,28439,28451,28454]) (.node 28684 (.leaf [28490,28499,28525,28528,28565,28571,28595,28601,28610,28616,28619,28655]) (.leaf [28684,28690,28739,28760,28766,28769,28775,28781,28784,28820,28849,28858]))))) (.node 29975 (.node 29441 (.node 29261 (.leaf [29066,29069,29090,29096,29099,29105,29114,29150,29159,29179,29188,29255]) (.leaf [29261,29264,29276,29279,29315,29321,29344,29353,29396,29426,29429,29435])) (.node 29651 (.leaf [29441,29444,29486,29509,29518,29585,29591,29594,29600,29606,29609,29645]) (.node 29810 (.leaf [29651,29654,29674,29680,29683,29720,29726,29729,29756,29759,29765,29771]) (.leaf [29810,29816,29819,29845,29848,29885,29894,29915,29921,29924,29936,29939])))) (.node 30746 (.node 30314 (.leaf [29975,29984,30004,30010,30215,30221,30224,30245,30254,30266,30269,30305]) (.node 30545 (.leaf [30314,30343,30380,30386,30389,30419,30431,30434,30470,30479,30499,30505]) (.leaf [30545,30554,30575,30584,30596,30599,30635,30644,30664,30670,30673,30740]))) (.node 30905 (.leaf [30746,30755,30761,30764,30800,30806,30809,30829,30835,30838,30875,30884]) (.node 31241 (.leaf [30905,30914,30926,30965,30974,30994,31000,31003,31205,31211,31214,31235]) (.leaf [31241,31244,31250,31256,31295,31304,31324,31333,31370,31379,31400,31406]))))))) (.node 36029 (.node 33734 (.node 32534 (.node 31819 (.node 31589 (.leaf [31409,31415,31421,31424,31460,31469,31489,31495,31498,31535,31541,31586]) (.leaf [31589,31634,31654,31663,31700,31709,31730,31736,31739,31751,31790,31799])) (.node 31993 (.leaf [31819,31825,31828,31865,31871,31874,31895,31904,31955,31964,31984,31990]) (.node 32366 (.leaf [31993,32039,32060,32069,32075,32081,32084,32120,32126,32129,32149,32360]) (.leaf [32366,32369,32396,32399,32411,32414,32450,32459,32485,32488,32525,32531])))) (.node 33059 (.node 32699 (.leaf [32534,32555,32564,32570,32576,32579,32615,32621,32644,32650,32690,32696]) (.node 32861 (.leaf [32699,32720,32726,32729,32735,32741,32744,32780,32786,32789,32809,32818]) (.leaf [32861,32885,32900,32906,32909,32945,32954,32974,33026,33029,33050,33056]))) (.node 33389 (.leaf [33059,33065,33071,33074,33110,33119,33139,33148,33350,33356,33359,33386]) (.node 33551 (.leaf [33389,33395,33401,33404,33440,33446,33449,33469,33475,33515,33524,33545]) (.leaf [33551,33566,33569,33605,33614,33634,33640,33680,33710,33716,33725,33731]))))) (.node 34760 (.node 34064 (.node 33896 (.leaf [33734,33770,33799,33805,33808,33845,33851,33854,33875,33881,33884,33890]) (.leaf [33896,33899,33935,33944,33964,34010,34016,34019,34046,34049,34055,34061])) (.node 34220 (.leaf [34064,34100,34106,34109,34129,34135,34138,34175,34181,34184,34205,34214]) (.node 34556 (.leaf [34220,34226,34229,34265,34274,34294,34300,34303,34505,34514,34541,34544]) (.leaf [34556,34559,34595,34604,34630,34676,34679,34706,34709,34715,34721,34724])))) (.node 35495 (.node 34931 (.leaf [34760,34766,34789,34835,34844,34865,34871,34874,34880,34886,34889,34925]) (.node 35165 (.leaf [34931,35006,35009,35030,35036,35039,35045,35054,35090,35099,35119,35125]) (.leaf [35165,35174,35195,35201,35204,35210,35216,35219,35255,35261,35284,35290]))) (.node 35660 (.leaf [35495,35501,35504,35534,35540,35546,35549,35585,35591,35594,35614,35620]) (.node 35834 (.leaf [35660,35666,35690,35699,35705,35711,35714,35750,35759,35779,35785,35831]) (.leaf [35834,35855,35864,35870,35876,35921,35944,35950,35990,35996,35999,36020])))))) (.node 38306 (.node 37019 (.node 36359 (.node 36194 (.leaf [36029,36035,36041,36080,36086,36089,36109,36155,36161,36164,36185,36191]) (.leaf [36194,36200,36206,36209,36245,36274,36280,36320,36326,36329,36350,36356])) (.node 36701 (.leaf [36359,36365,36371,36374,36410,36419,36439,36650,36656,36659,36680,36686]) (.node 36869 (.leaf [36701,36740,36746,36749,36769,36775,36778,36815,36824,36845,36860,36866]) (.leaf [36869,36905,36911,36914,36934,36940,36943,36980,36986,36989,37010,37016])))) (.node 37739 (.node 37241 (.leaf [37019,37031,37034,37070,37079,37108,37154,37175,37190,37196,37199,37235]) (.node 37406 (.leaf [37241,37264,37273,37310,37316,37319,37346,37349,37355,37361,37364,37400]) (.leaf [37406,37409,37429,37438,37640,37646,37649,37670,37685,37691,37694,37730]))) (.node 37924 (.leaf [37739,37759,37805,37811,37814,37835,37844,37850,37856,37859,37901,37904]) (.node 38144 (.leaf [37924,37976,38006,38009,38015,38021,38066,38089,38095,38098,38135,38141]) (.leaf [38144,38165,38174,38180,38186,38189,38225,38234,38254,38260,38263,38300]))))) (.node 39494 (.node 38801 (.node 38471 (.leaf [38306,38309,38330,38336,38339,38345,38351,38390,38399,38419,38428,38465]) (.leaf [38471,38474,38495,38504,38516,38519,38555,38564,38584,38590,38593,38795])) (.node 38999 (.leaf [38801,38804,38825,38840,38885,38891,38894,38920,38923,38960,38969,38996]) (.node 39179 (.leaf [38999,39014,39050,39059,39079,39125,39131,39134,39161,39164,39170,39176]) (.leaf [39179,39244,39335,39341,39344,39380,39389,39409,39415,39464,39485,39491])))) (.node 40319 (.node 39904 (.leaf [39494,39500,39506,39509,39554,39574,39583,39785,39794,39824,39830,39884]) (.node 40160 (.leaf [39904,39910,39959,39980,39986,39989,40001,40004,40040,40049,40069,40121]) (.leaf [40160,40166,40169,40205,40234,40240,40243,40280,40286,40289,40310,40316]))) (.node 40475 (.leaf [40319,40325,40331,40334,40370,40376,40379,40399,40405,40408,40445,40454]) (.node 40640 (.leaf [40475,40484,40490,40499,40535,40541,40544,40570,40573,40610,40616,40619]) (.leaf [40640,40649,40655,40661,40664,40700,40706,40709,40729,40735,40738])))))))))

set_option maxRecDepth 100000 in
private def t7 : Tree :=
  (.node 19286 (.node 12440 (.node 6245 (.leaf [2384,3089,3116,3449,3845,4184,4190,4766,5141,5234,5474,5924]) (.leaf [6245,6875,7280,8324,8534,9380,9956,9965,10376,10469,11114,11450])) (.node 15911 (.leaf [12440,14084,14171,14249,14375,14714,14735,14969,15245,15299,15869,15890]) (.leaf [15911,16814,17069,17354,17399,17471,17474,17684,18050,18059,18674,18869]))) (.node 30434 (.node 26264 (.leaf [19286,21839,22184,22220,22256,22424,22670,23330,24539,25226,25265,25475]) (.leaf [26264,26300,27419,27779,27860,28196,28334,29594,29651,29729,29930,29939])) (.node 34184 (.leaf [30434,30665,31214,31259,31415,31469,31496,31736,32744,32816,34049,34106]) (.node 37109 (.leaf [34184,34304,34934,35054,35171,35585,35594,36029,36035,36155,36689,37019]) (.leaf [37109,37685,37904,38309,38426,38429,39905])))))

set_option maxRecDepth 100000 in
private def t8 : Tree :=
  (.node 22699 (.node 12110 (.node 6314 (.node 4244 (.node 3329 (.node 2699 (.node 2474 (.leaf [2339,2374,2380,2383,2384,2404,2420,2429,2441,2456,2459,2465]) (.leaf [2474,2525,2549,2569,2615,2621,2639,2666,2669,2674,2675,2696])) (.node 2900 (.leaf [2699,2734,2744,2759,2765,2774,2795,2804,2830,2855,2869,2879]) (.leaf [2900,2905,2908,2939,2954,2965,3010,3044,3065,3089,3104,3134]))) (.node 3836 (.node 3569 (.leaf [3329,3359,3370,3404,3419,3425,3434,3440,3449,3490,3535,3568]) (.leaf [3569,3575,3599,3611,3614,3655,3670,3674,3791,3820,3823,3824])) (.node 4025 (.leaf [3836,3854,3859,3896,3898,3899,3920,3926,3941,3949,3950,3958]) (.leaf [4025,4030,4060,4064,4159,4166,4168,4184,4196,4219,4229,4235])))) (.node 5246 (.node 4859 (.node 4691 (.leaf [4244,4271,4274,4289,4484,4514,4589,4610,4619,4640,4646,4685]) (.leaf [4691,4694,4714,4715,4730,4739,4769,4804,4814,4844,4855,4856])) (.node 5054 (.leaf [4859,4880,4904,4925,4940,4945,4946,4949,4990,4991,5020,5053]) (.leaf [5054,5066,5081,5090,5104,5114,5135,5159,5165,5174,5180,5225]))) (.node 5909 (.node 5714 (.leaf [5246,5249,5275,5470,5474,5480,5504,5540,5549,5636,5704,5713]) (.leaf [5714,5726,5735,5764,5770,5773,5794,5800,5819,5879,5891,5906])) (.node 6095 (.leaf [5909,5921,5939,5983,5999,6010,6011,6013,6050,6074,6089,6094]) (.leaf [6095,6125,6134,6179,6209,6230,6236,6239,6254,6310,6311,6313]))))) (.node 8876 (.node 7424 (.node 7003 (.node 6734 (.leaf [6314,6344,6364,6374,6419,6425,6430,6629,6643,6650,6665,6710]) (.leaf [6734,6740,6761,6794,6824,6839,6869,6884,6896,6959,6989,7001])) (.node 7199 (.leaf [7003,7004,7055,7064,7070,7079,7091,7094,7129,7139,7145,7195]) (.leaf [7199,7249,7255,7279,7295,7303,7354,7376,7391,7409,7420,7423]))) (.node 8054 (.node 7751 (.leaf [7424,7615,7619,7633,7634,7649,7664,7685,7694,7709,7730,7750]) (.leaf [7751,7754,7780,7799,7814,7820,7874,7895,7915,7916,7948,7961])) (.node 8399 (.leaf [8054,8069,8105,8128,8135,8231,8278,8279,8290,8291,8324,8345]) (.leaf [8399,8414,8440,8444,8450,8459,8486,8489,8534,8549,8579,8839])))) (.node 10436 (.node 9554 (.node 9284 (.leaf [8876,8909,8945,8966,8984,9094,9100,9103,9176,9200,9221,9281]) (.leaf [9284,9304,9344,9359,9400,9401,9403,9445,9469,9475,9479,9539])) (.node 10135 (.leaf [9554,9565,9760,9799,9805,9835,9964,9971,9994,10049,10105,10109]) (.leaf [10135,10160,10211,10228,10255,10273,10300,10355,10361,10385,10393,10415]))) (.node 11293 (.node 11045 (.leaf [10436,10469,10489,10520,10555,10660,10679,10685,10915,10931,11024,11039]) (.leaf [11045,11096,11114,11149,11158,11174,11210,11249,11255,11270,11279,11290])) (.node 11575 (.leaf [11293,11320,11324,11339,11375,11381,11384,11429,11455,11486,11548,11570]) (.node 11939 (.leaf [11575,11578,11591,11606,11621,11624,11675,11684,11696,11699,11705,11713]) (.leaf [11939,11945,11950,11954,11974,11999,12011,12029,12041,12044,12080,12088]))))))) (.node 15980 (.node 14219 (.node 13154 (.node 12524 (.node 12365 (.leaf [12110,12115,12116,12145,12149,12164,12179,12206,12238,12253,12304,12341]) (.leaf [12365,12370,12374,12404,12415,12419,12434,12439,12445,12479,12500,12509])) (.node 12694 (.leaf [12524,12530,12559,12565,12575,12596,12604,12605,12611,12643,12656,12659]) (.leaf [12694,12734,12745,12830,12839,12845,12854,12866,13055,13061,13094,13109]))) (.node 13694 (.node 13364 (.leaf [13154,13160,13169,13184,13196,13198,13229,13234,13241,13274,13331,13360]) (.leaf [13364,13394,13405,13424,13435,13469,13514,13529,13565,13625,13646,13649])) (.node 14090 (.leaf [13694,13735,13769,13789,13826,13841,13844,13849,14054,14065,14068,14084]) (.leaf [14090,14095,14098,14119,14120,14141,14144,14171,14174,14189,14209,14215])))) (.node 14975 (.node 14654 (.node 14515 (.leaf [14219,14234,14263,14285,14291,14324,14330,14339,14396,14450,14501,14509]) (.leaf [14515,14545,14563,14585,14594,14614,14615,14620,14624,14630,14639,14651])) (.node 14819 (.leaf [14654,14669,14675,14680,14684,14714,14728,14729,14749,14750,14780,14816]) (.leaf [14819,14834,14870,14876,14879,14885,14890,14909,14914,14924,14954,14969]))) (.node 15545 (.node 15386 (.leaf [14975,14999,15011,15014,15209,15223,15254,15283,15340,15344,15374,15380]) (.leaf [15386,15389,15404,15419,15464,15476,15494,15500,15508,15509,15529,15539])) (.node 15794 (.leaf [15545,15550,15569,15581,15614,15626,15641,15664,15700,15709,15739,15749]) (.leaf [15794,15806,15829,15835,15859,15860,15883,15884,15899,15914,15940,15959]))))) (.node 18104 (.node 17024 (.node 16543 (.node 16319 (.leaf [15980,15989,16199,16213,16229,16264,16265,16274,16280,16289,16301,16304]) (.leaf [16319,16325,16334,16355,16364,16378,16391,16430,16451,16460,16475,16534])) (.node 16799 (.leaf [16543,16594,16595,16603,16616,16684,16685,16699,16706,16715,16724,16775]) (.leaf [16799,16825,16829,16873,16880,16895,16925,16964,16985,16990,16994,17014]))) (.node 17621 (.node 17444 (.leaf [17024,17054,17065,17069,17089,17144,17159,17350,17354,17365,17368,17384]) (.leaf [17444,17465,17474,17510,17519,17530,17549,17564,17590,17591,17606,17609])) (.node 17861 (.leaf [17621,17654,17684,17695,17699,17725,17729,17750,17774,17789,17804,17845]) (.leaf [17861,17864,17954,17966,17969,17984,18011,18014,18019,18044,18055,18089])))) (.node 19183 (.node 18670 (.node 18410 (.leaf [18104,18116,18134,18139,18149,18340,18344,18365,18374,18379,18380,18389]) (.leaf [18410,18416,18449,18455,18464,18520,18536,18575,18581,18584,18599,18605])) (.node 18914 (.leaf [18670,18679,18688,18710,18740,18749,18799,18839,18844,18850,18911,18913]) (.leaf [18914,18935,18944,18950,18964,19075,19094,19130,19139,19159,19160,19168]))) (.node 21905 (.node 21674 (.leaf [19183,19199,19213,19214,19259,19274,19289,19295,19304,21634,21644,21655]) (.leaf [21674,21680,21685,21709,21725,21734,21740,21770,21775,21779,21809,21884])) (.node 22160 (.leaf [21905,21920,21929,21974,21986,21989,22015,22039,22079,22105,22144,22153]) (.node 22376 (.leaf [22160,22175,22214,22244,22250,22256,22259,22274,22310,22318,22340,22349]) (.leaf [22376,22394,22406,22409,22415,22424,22438,22624,22646,22664,22676,22679])))))))) (.node 32174 (.node 27385 (.node 25010 (.node 23824 (.node 23099 (.node 22874 (.leaf [22699,22706,22715,22721,22724,22751,22765,22820,22834,22840,22843,22865]) (.leaf [22874,22886,22901,22904,22910,22916,22934,22970,22975,23005,23029,23095])) (.node 23390 (.leaf [23099,23150,23231,23234,23249,23263,23285,23294,23300,23330,23339,23375]) (.leaf [23390,23414,23504,23525,23530,23534,23549,23564,23590,23591,23593,23785]))) (.node 24329 (.node 24115 (.leaf [23824,23825,23831,23885,23894,23920,23999,24025,24044,24059,24071,24074]) (.leaf [24115,24116,24130,24163,24184,24185,24194,24215,24224,24251,24280,24320])) (.node 24824 (.leaf [24329,24349,24359,24401,24494,24515,24539,24581,24769,24770,24775,24790]) (.leaf [24824,24866,24869,24875,24910,24911,24914,24949,24958,24959,24974,24979])))) (.node 26300 (.node 25648 (.node 25339 (.leaf [25010,25016,25019,25034,25049,25070,25076,25100,25105,25175,25315,25319]) (.leaf [25339,25340,25355,25391,25400,25444,25504,25550,25559,25571,25634,25640])) (.node 26135 (.leaf [25648,25669,25706,25735,25934,25946,25955,25975,25979,26039,26069,26110]) (.leaf [26135,26144,26164,26171,26173,26189,26210,26224,26263,26264,26285,26294]))) (.node 26960 (.node 26516 (.leaf [26300,26306,26309,26366,26369,26395,26399,26443,26459,26465,26470,26495]) (.leaf [26516,26540,26590,26639,26669,26690,26705,26714,26729,26930,26938,26945])) (.node 27110 (.leaf [26960,26966,26990,27014,27026,27029,27035,27050,27059,27086,27089,27100]) (.leaf [27110,27119,27161,27176,27191,27220,27224,27284,27290,27325,27344,27350]))))) (.node 29369 (.node 28289 (.node 27716 (.node 27539 (.leaf [27385,27386,27409,27416,27424,27431,27455,27464,27494,27506,27515,27521]) (.leaf [27539,27550,27596,27614,27625,27628,27629,27649,27674,27689,27695,27704])) (.node 27875 (.leaf [27716,27718,27719,27749,27754,27761,27779,27790,27794,27839,27851,27854]) (.leaf [27875,27884,28109,28124,28154,28166,28169,28199,28244,28256,28258,28274]))) (.node 28769 (.node 28474 (.leaf [28289,28310,28334,28340,28349,28355,28361,28379,28409,28415,28430,28454]) (.leaf [28474,28475,28480,28499,28505,28529,28585,28604,28639,28676,28679,28736])) (.node 29165 (.leaf [28769,28783,28859,28874,29069,29075,29084,29090,29099,29105,29140,29159]) (.leaf [29165,29180,29204,29246,29249,29270,29279,29300,29309,29339,29351,29354])))) (.node 30566 (.node 29939 (.node 29690 (.leaf [29369,29411,29434,29464,29470,29534,29555,29576,29578,29594,29660,29669]) (.leaf [29690,29765,29773,29800,29810,29825,29834,29849,29894,29909,29921,29924])) (.node 30355 (.leaf [29939,29984,29999,30014,30020,30029,30215,30290,30299,30311,30326,30344]) (.leaf [30355,30386,30404,30419,30434,30461,30479,30485,30500,30509,30553,30554]))) (.node 31378 (.node 30715 (.leaf [30566,30575,30584,30590,30596,30619,30620,30625,30635,30644,30650,30685]) (.leaf [30715,30755,30854,30874,30899,30925,30929,30974,31204,31259,31319,31325])) (.node 31580 (.leaf [31378,31415,31421,31424,31444,31484,31490,31499,31510,31514,31550,31558]) (.node 31985 (.leaf [31580,31585,31589,31640,31730,31745,31814,31820,31829,31844,31888,31919]) (.leaf [31985,31994,32008,32050,32054,32069,32110,32111,32129,32144,32159,32165]))))))) (.node 36464 (.node 34139 (.node 33161 (.node 32819 (.node 32564 (.leaf [32174,32360,32369,32384,32450,32459,32465,32480,32489,32504,32540,32549]) (.leaf [32564,32576,32579,32624,32639,32645,32669,32698,32713,32729,32780,32810])) (.node 32995 (.leaf [32819,32834,32863,32864,32876,32894,32905,32936,32945,32966,32975,32990]) (.leaf [32995,33029,33059,33064,33074,33094,33095,33119,33134,33140,33149,33155]))) (.node 33854 (.node 33538 (.leaf [33161,33164,33370,33374,33389,33403,33449,33455,33484,33514,33515,33524]) (.leaf [33538,33545,33551,33566,33599,33611,33614,33679,33700,33703,33763,33814])) (.node 34009 (.leaf [33854,33860,33865,33875,33919,33925,33929,33950,33965,33971,33986,33989]) (.leaf [34009,34030,34040,34046,34063,34064,34085,34109,34115,34121,34124,34130])))) (.node 35534 (.node 34769 (.node 34529 (.leaf [34139,34184,34214,34250,34274,34295,34304,34310,34319,34510,34513,34514]) (.leaf [34529,34544,34550,34555,34559,34580,34585,34595,34709,34714,34721,34754])) (.node 35099 (.leaf [34769,34805,34811,34843,34858,34859,34934,34949,34961,34964,34969,35020]) (.leaf [35099,35134,35185,35210,35219,35249,35264,35279,35501,35504,35510,35515]))) (.node 36044 (.node 35713 (.leaf [35534,35549,35578,35579,35594,35600,35606,35621,35629,35681,35683,35696]) (.leaf [35713,35734,35740,35750,35804,35824,35878,35936,35954,36004,36013,36035])) (.node 36284 (.leaf [36044,36073,36080,36089,36119,36133,36134,36154,36200,36209,36254,36269]) (.leaf [36284,36299,36319,36329,36359,36365,36373,36374,36404,36425,36434,36449]))))) (.node 38921 (.node 37694 (.node 37034 (.node 36890 (.leaf [36464,36689,36695,36701,36704,36724,36734,36749,36779,36791,36830,36854]) (.leaf [36890,36911,36914,36929,36941,36944,36958,36989,36994,37003,37019,37025])) (.node 37340 (.leaf [37034,37079,37091,37094,37100,37120,37144,37169,37199,37265,37330,37333]) (.leaf [37340,37346,37349,37364,37409,37439,37444,37454,37649,37661,37679,37690]))) (.node 38279 (.node 37916 (.leaf [37694,37714,37724,37730,37754,37775,37813,37829,37844,37850,37880,37888]) (.leaf [37916,37939,37975,38114,38135,38188,38189,38209,38210,38225,38255,38276])) (.node 38549 (.leaf [38279,38314,38324,38339,38354,38375,38383,38399,38444,38474,38519,38545]) (.leaf [38549,38564,38570,38579,38594,38606,38609,38809,38840,38879,38894,38915])))) (.node 39955 (.node 39251 (.node 39080 (.leaf [38921,38924,38929,38935,38936,38939,38969,38984,38996,39043,39059,39074]) (.leaf [39080,39095,39100,39104,39130,39134,39175,39179,39199,39230,39236,39239])) (.node 39566 (.leaf [39251,39268,39269,39311,39340,39395,39401,39419,39464,39494,39509,39530]) (.leaf [39566,39596,39599,39785,39790,39824,39835,39869,39890,39914,39919,39929]))) (.node 40330 (.node 40055 (.leaf [39955,39956,39964,39965,39971,39994,39995,40004,40024,40025,40030,40034]) (.leaf [40055,40070,40079,40090,40091,40114,40120,40135,40195,40196,40205,40286])) (.node 40484 (.leaf [40330,40334,40354,40355,40379,40385,40394,40414,40415,40424,40444,40460]) (.node 40694 (.leaf [40484,40535,40544,40550,40574,40589,40619,40630,40634,40649,40664,40693]) (.leaf [40694,40709,40724,40739,40744,40750])))))))))

set_option maxRecDepth 100000 in
private def t9 : Tree :=
  (.node 22724 (.node 12191 (.node 6389 (.node 4169 (.node 2846 (.node 2594 (.leaf [2339,2369,2384,2405,2429,2444,2459,2504,2519,2534,2549,2579]) (.leaf [2594,2609,2624,2675,2690,2699,2714,2743,2744,2774,2780,2831])) (.node 3359 (.leaf [2846,2924,2945,2996,2999,3029,3044,3074,3089,3095,3104,3344]) (.node 3890 (.leaf [3359,3371,3434,3449,3569,3626,3680,3791,3815,3839,3854,3859]) (.leaf [3890,3905,3929,3989,4025,4034,4054,4064,4094,4106,4124,4154])))) (.node 4985 (.node 4595 (.leaf [4169,4184,4190,4199,4229,4259,4274,4280,4475,4514,4559,4580]) (.leaf [4595,4604,4616,4679,4754,4829,4850,4859,4889,4904,4919,4934])) (.node 5504 (.leaf [4985,5021,5060,5084,5155,5159,5174,5189,5246,5249,5279,5486]) (.node 6014 (.leaf [5504,5549,5555,5594,5744,5765,5819,5840,5924,5999,6005,6011]) (.leaf [6014,6044,6059,6065,6089,6209,6221,6251,6254,6260,6329,6374]))))) (.node 8459 (.node 7300 (.node 6884 (.leaf [6389,6404,6419,6629,6650,6659,6704,6734,6749,6794,6860,6869]) (.leaf [6884,6899,6959,6989,7004,7034,7049,7064,7079,7085,7135,7250])) (.node 7634 (.leaf [7300,7304,7310,7319,7363,7364,7379,7385,7394,7409,7616,7619]) (.node 8144 (.leaf [7634,7694,7706,7709,7721,7739,7811,7859,7874,8051,8080,8129]) (.leaf [8144,8189,8225,8234,8270,8294,8309,8324,8345,8354,8399,8444])))) (.node 10709 (.node 8954 (.leaf [8459,8474,8480,8518,8519,8525,8534,8549,8564,8576,8771,8785]) (.node 9838 (.leaf [8954,8966,9131,9224,9236,9281,9434,9440,9449,9470,9509,9770]) (.leaf [9838,9884,10016,10085,10165,10169,10205,10361,10379,10511,10604,10685]))) (.node 11339 (.leaf [10709,10985,10994,11009,11030,11099,11120,11126,11165,11264,11276,11321]) (.node 11924 (.leaf [11339,11351,11354,11375,11489,11546,11570,11585,11615,11654,11669,11705]) (.leaf [11924,11980,11983,11984,12005,12014,12026,12029,12065,12089,12119,12179])))))) (.node 16715 (.node 14309 (.node 13229 (.node 12704 (.leaf [12191,12194,12200,12281,12320,12419,12509,12515,12536,12590,12644,12659]) (.leaf [12704,12725,12749,12809,12824,12839,12860,13064,13109,13139,13154,13184])) (.node 13484 (.leaf [13229,13244,13274,13304,13316,13319,13349,13394,13424,13439,13459,13460]) (.node 13829 (.leaf [13484,13499,13514,13559,13589,13604,13646,13676,13715,13724,13754,13814]) (.leaf [13829,13844,13856,14054,14069,14084,14099,14128,14174,14249,14294,14300])))) (.node 15371 (.node 14759 (.leaf [14309,14339,14396,14429,14516,14623,14624,14639,14669,14725,14729,14744]) (.node 14954 (.leaf [14759,14786,14804,14816,14819,14834,14879,14909,14915,14921,14924,14950]) (.leaf [14954,14984,14999,15005,15209,15220,15224,15239,15254,15314,15320,15329]))) (.node 15719 (.leaf [15371,15389,15404,15419,15479,15485,15500,15554,15569,15626,15629,15644]) (.node 16244 (.leaf [15719,15749,15785,15884,15899,15914,15944,15995,16199,16214,16229,16240]) (.leaf [16244,16265,16274,16289,16304,16319,16379,16435,16454,16469,16661,16694]))))) (.node 18419 (.node 17384 (.node 16964 (.leaf [16715,16784,16799,16814,16820,16859,16874,16904,16933,16934,16946,16949]) (.leaf [16964,16970,17024,17039,17054,17069,17090,17099,17114,17120,17129,17369])) (.node 17609 (.leaf [17384,17399,17426,17429,17459,17474,17519,17534,17549,17564,17594,17600]) (.node 17924 (.leaf [17609,17624,17645,17681,17714,17729,17759,17789,17801,17849,17855,17885]) (.leaf [17924,17951,17966,17969,18080,18089,18104,18110,18119,18344,18350,18365])))) (.node 21689 (.node 18761 (.leaf [18419,18434,18449,18524,18584,18605,18614,18620,18629,18641,18674,18749]) (.node 19109 (.leaf [18761,18854,18875,18884,18913,18914,18929,18959,19039,19046,19079,19085]) (.leaf [19109,19124,19136,19169,19184,19199,19214,19240,19259,19274,19295,21674]))) (.node 21929 (.leaf [21689,21719,21734,21749,21764,21776,21809,21821,21824,21884,21899,21920]) (.node 22214 (.leaf [21929,21944,21974,21985,21989,21995,22019,22040,22079,22139,22169,22184]) (.leaf [22214,22295,22319,22325,22340,22349,22370,22375,22391,22409,22436,22634]))))))) (.node 32039 (.node 27089 (.node 25145 (.node 23399 (.node 23129 (.leaf [22724,22754,22760,22874,22880,22919,22954,22994,23029,23060,23081,23120]) (.leaf [23129,23135,23219,23225,23249,23294,23306,23309,23324,23339,23375,23384])) (.node 23921 (.leaf [23399,23459,23474,23489,23504,23533,23534,23564,23579,23780,23834,23915]) (.node 24404 (.leaf [23921,23975,24029,24059,24119,24134,24164,24221,24311,24349,24359,24389]) (.leaf [24404,24470,24566,24770,24824,24854,24890,24911,24941,25010,25019,25055])))) (.node 26219 (.node 25679 (.leaf [25145,25295,25319,25340,25409,25466,25484,25550,25571,25604,25619,25649]) (.leaf [25679,25736,25934,25964,25979,26024,26054,26099,26114,26129,26135,26144])) (.node 26471 (.leaf [26219,26225,26264,26279,26309,26339,26354,26396,26429,26444,26456,26470]) (.node 26690 (.leaf [26471,26495,26501,26519,26549,26555,26594,26609,26624,26639,26669,26684]) (.leaf [26690,26705,26711,26714,26939,26945,26954,26969,26990,26999,27014,27029]))))) (.node 29174 (.node 27794 (.node 27464 (.leaf [27089,27104,27110,27119,27125,27130,27179,27371,27374,27380,27419,27449]) (.leaf [27464,27515,27524,27589,27596,27599,27614,27629,27680,27689,27749,27764])) (.node 28274 (.leaf [27794,27830,27839,27854,27869,28079,28115,28124,28154,28169,28184,28199]) (.node 28754 (.leaf [28274,28349,28364,28424,28439,28490,28514,28529,28595,28616,28664,28679]) (.leaf [28754,28784,28805,28820,28844,28859,28865,29069,29099,29144,29150,29159])))) (.node 30464 (.node 29669 (.leaf [29174,29189,29249,29270,29279,29339,29345,29489,29554,29570,29609,29639]) (.node 29924 (.leaf [29669,29684,29690,29759,29774,29803,29804,29810,29819,29834,29894,29909]) (.leaf [29924,29969,29984,29999,30014,30026,30298,30299,30314,30344,30380,30410]))) (.node 30950 (.leaf [30464,30479,30509,30515,30544,30584,30599,30686,30719,30755,30884,30914]) (.node 31469 (.leaf [30950,30958,30959,30974,31004,31244,31259,31280,31289,31319,31349,31379]) (.leaf [31469,31484,31571,31619,31739,31751,31754,31814,31904,31916,31919,31979])))))) (.node 36434 (.node 33854 (.node 32654 (.node 32494 (.leaf [32039,32084,32114,32129,32144,32159,32369,32399,32444,32459,32465,32474]) (.leaf [32494,32495,32534,32540,32549,32564,32570,32579,32600,32609,32624,32639])) (.node 32939 (.leaf [32654,32699,32729,32735,32774,32789,32801,32804,32819,32861,32900,32909]) (.node 33449 (.leaf [32939,32990,33029,33095,33104,33119,33149,33161,33359,33404,33425,33434]) (.leaf [33449,33515,33524,33554,33569,33599,33605,33620,33629,33656,33731,33755])))) (.node 35114 (.node 34199 (.leaf [33854,33869,33884,33899,33929,33979,34019,34034,34109,34139,34151,34196]) (.node 34709 (.leaf [34199,34214,34229,34259,34274,34304,34514,34588,34589,34604,34640,34679]) (.leaf [34709,34724,34775,34784,34844,34915,34934,34949,34964,34979,35000,35081]))) (.node 35609 (.leaf [35114,35174,35189,35201,35255,35264,35276,35294,35519,35534,35549,35569]) (.node 36179 (.leaf [35609,35636,35684,35744,35801,35849,35945,36014,36029,36119,36161,36164]) (.leaf [36179,36209,36245,36254,36266,36284,36335,36344,36350,36359,36374,36419]))))) (.node 38474 (.node 37169 (.node 36869 (.leaf [36434,36449,36689,36704,36755,36764,36779,36785,36794,36815,36839,36854]) (.leaf [36869,36895,36899,36911,36935,36989,37004,37064,37079,37085,37109,37115])) (.node 37451 (.leaf [37169,37226,37229,37256,37259,37334,37349,37361,37364,37394,37409,37430]) (.node 37976 (.leaf [37451,37649,37664,37739,37769,37805,37825,37829,37888,37910,37919,37934]) (.leaf [37976,37994,38084,38096,38159,38219,38249,38270,38309,38324,38354,38384])))) (.node 39974 (.node 38939 (.leaf [38474,38504,38519,38549,38564,38594,38606,38804,38894,38909,38930,38936]) (.node 39365 (.leaf [38939,39014,39059,39104,39134,39164,39208,39209,39266,39269,39314,39329]) (.leaf [39365,39389,39509,39575,39584,39590,39599,39824,39884,39929,39959,39965]))) (.node 40421 (.leaf [39974,39989,40024,40034,40094,40136,40160,40195,40214,40289,40364,40394]) (.node 40709 (.leaf [40421,40424,40559,40574,40580,40586,40589,40619,40630,40649,40664,40694]) (.leaf [40709,40724,40730,40739,40744]))))))))

set_option maxRecDepth 100000 in
private def t10 : Tree :=
  (.node 23081 (.node 11405 (.node 6980 (.node 4514 (.node 3329 (.leaf [2360,2366,2369,2504,2624,2669,2690,2705,2759,2870,2945,3326]) (.leaf [3329,3350,3374,3416,3614,3749,3776,3824,3854,3866,3869,4184])) (.node 6059 (.leaf [4514,4685,4844,4931,5090,5189,5510,5564,5585,5639,5825,6005]) (.leaf [6059,6089,6131,6170,6224,6326,6329,6335,6341,6665,6824,6881]))) (.node 9140 (.node 7874 (.leaf [6980,7046,7049,7289,7319,7619,7649,7664,7706,7736,7805,7814]) (.leaf [7874,7904,8066,8135,8150,8270,8276,8279,8534,8819,9056,9059])) (.node 10616 (.leaf [9140,9515,9554,9806,9884,10130,10211,10250,10376,10421,10466,10580]) (.leaf [10616,10709,10964,11009,11036,11129,11195,11270,11285,11330,11339,11360])))) (.node 15959 (.node 13724 (.node 12824 (.leaf [11405,11444,11615,11900,11999,12065,12191,12449,12560,12605,12650,12689]) (.leaf [12824,12851,13109,13154,13220,13229,13271,13349,13424,13601,13640,13649])) (.node 14870 (.leaf [13724,13754,13805,14084,14255,14549,14585,14639,14660,14714,14744,14801]) (.leaf [14870,15239,15299,15329,15404,15410,15464,15575,15656,15749,15794,15860]))) (.node 18461 (.node 17555 (.leaf [15959,16451,16481,16715,16721,16724,16730,16889,16949,17069,17510,17519]) (.leaf [17555,17564,17714,17720,17765,17804,17969,18014,18059,18371,18374,18425])) (.node 21845 (.leaf [18461,18554,18599,18704,18884,18926,18929,18995,19094,19205,21644,21680]) (.leaf [21845,21899,21926,22004,22259,22334,22664,22754,22796,22799,23009,23075]))))) (.node 31424 (.node 27005 (.node 24824 (.node 23831 (.leaf [23081,23246,23321,23324,23339,23450,23459,23480,23540,23786,23789,23819]) (.leaf [23831,23945,23981,23999,24164,24200,24239,24311,24320,24485,24530,24815])) (.node 26051 (.leaf [24824,24866,24890,25136,25199,25316,25475,25520,25556,25595,25649,25934]) (.leaf [26051,26099,26180,26216,26264,26420,26474,26546,26594,26615,26966,26969]))) (.node 29270 (.node 28190 (.leaf [27005,27044,27119,27134,27170,27200,27284,27365,27614,27704,28079,28124]) (.leaf [28190,28334,28400,28409,28445,28574,28691,28739,28766,28769,29159,29264])) (.node 30314 (.leaf [29270,29279,29351,29441,29594,29654,29750,29759,29819,29840,30224,30245]) (.leaf [30314,30389,30554,30599,30755,30809,30875,30884,30974,31004,31244,31250])))) (.node 36416 (.node 33734 (.node 32810 (.leaf [31424,31655,31730,31826,31874,31910,31994,32150,32531,32744,32780,32789]) (.leaf [32810,32864,33029,33074,33146,33395,33476,33515,33560,33611,33614,33686])) (.node 35051 (.leaf [33734,33809,33854,33944,34046,34064,34181,34304,34604,34709,34724,34844]) (.leaf [35051,35129,35165,35216,35219,35660,35699,35954,35996,36089,36200,36254]))) (.node 39500 (.node 37859 (.leaf [36416,36905,36914,37199,37346,37349,37436,37439,37649,37685,37739,37766]) (.leaf [37859,37895,37934,38144,38171,38339,38495,38510,38969,39125,39341,39494])) (.node 40565 (.leaf [39500,39821,40001,40040,40079,40145,40205,40286,40325,40334,40370,40544]) (.leaf [40565,40571,40730]))))))

set_option maxRecDepth 100000 in
private def t11 : Tree :=
  (.node 23300 (.node 12170 (.node 6764 (.node 4184 (.node 2959 (.leaf [2339,2345,2360,2369,2405,2474,2501,2504,2540,2801,2804,2840]) (.node 3584 (.leaf [2959,2960,2969,3004,3044,3110,3326,3419,3425,3464,3509,3530]) (.leaf [3584,3620,3656,3815,3836,3890,4055,4070,4100,4115,4154,4169]))) (.node 5174 (.leaf [4184,4199,4229,4244,4259,4274,4289,4619,4676,4679,4880,4985]) (.node 6014 (.leaf [5174,5246,5255,5465,5516,5564,5654,5684,5846,5939,5969,5999]) (.leaf [6014,6148,6164,6176,6269,6299,6314,6374,6419,6650,6674,6740])))) (.node 8534 (.node 7310 (.leaf [6764,6839,6920,6929,6950,6971,6989,7049,7094,7169,7235,7256]) (.node 7858 (.leaf [7310,7319,7406,7610,7619,7625,7633,7655,7690,7715,7730,7805]) (.leaf [7858,7880,7946,8081,8084,8120,8216,8399,8459,8474,8489,8519]))) (.node 9560 (.leaf [8534,8549,8564,8579,8765,8845,8909,9026,9110,9131,9283,9343]) (.node 10910 (.leaf [9560,9755,10106,10139,10226,10273,10361,10379,10460,10529,10535,10604]) (.leaf [10910,11129,11428,11510,11525,11534,11669,11705,11945,11990,12035,12104]))))) (.node 16949 (.node 14705 (.node 13064 (.leaf [12170,12494,12515,12539,12650,12659,12665,12695,12749,12764,12805,12839]) (.node 13796 (.leaf [13064,13154,13199,13265,13295,13319,13394,13496,13505,13664,13724,13769]) (.leaf [13796,13814,13859,14045,14165,14189,14255,14321,14354,14426,14660,14669]))) (.node 15404 (.leaf [14705,14810,14819,14831,14849,14879,14909,14924,14954,14984,15014,15275]) (.node 16001 (.leaf [15404,15446,15476,15539,15560,15626,15659,15674,15725,15740,15940,15989]) (.leaf [16001,16004,16244,16289,16334,16445,16631,16649,16775,16799,16895,16925])))) (.node 19183 (.node 17561 (.leaf [16949,17024,17039,17069,17090,17099,17114,17129,17144,17159,17489,17525]) (.node 18575 (.leaf [17561,17609,17684,17795,17885,18050,18140,18149,18434,18521,18530,18545]) (.leaf [18575,18644,18929,18944,18959,18974,19040,19075,19085,19124,19169,19175]))) (.node 21920 (.leaf [19183,19184,19199,19214,19243,19259,19274,19295,19304,21680,21776,21809]) (.node 22625 (.leaf [21920,21941,22004,22055,22106,22205,22220,22274,22304,22348,22385,22439]) (.leaf [22625,22634,22646,22661,22871,23036,23090,23129,23165,23204,23219,23294])))))) (.node 32144 (.node 27869 (.node 25694 (.node 23780 (.leaf [23300,23384,23405,23414,23426,23474,23504,23533,23534,23564,23579,23594]) (.node 25010 (.leaf [23780,23855,23915,24185,24350,24374,24410,24569,24800,24845,24875,24905]) (.leaf [25010,25046,25079,25211,25214,25316,25319,25436,25484,25550,25571,25679]))) (.node 26531 (.leaf [25694,25730,26045,26129,26189,26195,26234,26261,26270,26399,26510,26525]) (.node 27209 (.leaf [26531,26594,26630,26699,26714,26729,26930,26951,26954,27080,27101,27103]) (.leaf [27209,27281,27410,27490,27530,27554,27629,27658,27749,27764,27839,27854])))) (.node 30014 (.node 29069 (.leaf [27869,27884,28115,28150,28346,28379,28439,28544,28709,28751,28784,28835]) (.node 29645 (.leaf [29069,29090,29099,29135,29143,29150,29171,29195,29240,29339,29564,29630]) (.leaf [29645,29699,29759,29774,29849,29864,29894,29909,29924,29930,29969,29984]))) (.node 30929 (.leaf [30014,30029,30224,30350,30355,30401,30524,30545,30620,30815,30845,30914]) (.node 31615 (.leaf [30929,31010,31250,31331,31340,31346,31460,31505,31511,31514,31559,31610]) (.leaf [31615,31661,31679,31745,31783,31805,31811,31904,31979,32084,32114,32129]))))) (.node 36665 (.node 34304 (.node 33119 (.leaf [32144,32159,32174,32405,32504,32540,32579,32654,32669,32690,32699,32855]) (.node 33806 (.leaf [33119,33155,33359,33380,33389,33446,33464,33470,33494,33521,33635,33776]) (.leaf [33806,33899,33920,34085,34124,34154,34199,34214,34229,34259,34289,34295]))) (.node 35141 (.leaf [34304,34319,34610,34679,34769,34796,34871,34880,34910,34970,35045,35084]) (.node 36134 (.leaf [35141,35144,35165,35174,35195,35294,35570,35585,35639,35969,36035,36125]) (.leaf [36134,36275,36284,36329,36344,36359,36374,36419,36434,36449,36464,36650])))) (.node 38969 (.node 37889 (.leaf [36665,36680,36869,37124,37289,37364,37679,37685,37760,37858,37859,37888]) (.node 38435 (.leaf [37889,37919,37925,37940,37949,37976,38000,38090,38110,38135,38330,38420]) (.leaf [38435,38444,38474,38488,38504,38519,38549,38564,38594,38609,38885,38939]))) (.node 39875 (.leaf [38969,39035,39050,39104,39269,39365,39404,39455,39476,39494,39575,39599]) (.node 40556 (.leaf [39875,39890,39929,39950,39980,40079,40130,40199,40280,40334,40424,40544]) (.leaf [40556,40565,40589,40619,40634,40649,40664,40685,40694,40709,40724,40739])))))))

set_option maxRecDepth 100000 in
private def t12 : Tree :=
  (.node 22160 (.node 11081 (.node 7001 (.node 3989 (.node 2944 (.leaf [2369,2381,2420,2449,2455,2495,2504,2525,2591,2614,2779,2834]) (.leaf [2944,3041,3089,3115,3118,3439,3445,3581,3769,3775,3778,3940])) (.node 4649 (.leaf [3989,4099,4105,4181,4196,4235,4264,4270,4273,4484,4526,4600]) (.node 5920 (.leaf [4649,4691,4814,4930,5060,5095,5135,5564,5584,5593,5758,5891]) (.leaf [5920,6085,6088,6164,6250,6296,6380,6626,6656,6745,6785,6875])))) (.node 8395 (.node 7408 (.leaf [7001,7049,7069,7075,7078,7234,7240,7316,7319,7376,7399,7405]) (.leaf [7408,7738,7903,7979,8059,8065,8068,8144,8230,8233,8276,8324])) (.node 9311 (.leaf [8395,8486,8525,8554,8765,8884,8890,8893,9049,9214,9220,9223]) (.node 10349 (.leaf [9311,9379,9385,9388,9479,9785,9880,10121,10136,10204,10210,10304]) (.leaf [10349,10369,10378,10424,10466,10540,10543,10699,10705,10964,11029,11038]))))) (.node 15695 (.node 12560 (.node 11939 (.leaf [11081,11129,11246,11270,11279,11359,11495,11524,11530,11579,11609,11695]) (.leaf [11939,12019,12028,12184,12190,12230,12281,12349,12355,12401,12494,12514])) (.node 13513 (.leaf [12560,12596,12685,12776,12844,13174,13180,13183,13339,13385,13484,13504]) (.node 14735 (.leaf [13513,13556,14081,14084,14164,14170,14261,14329,14335,14494,14500,14665]) (.leaf [14735,14830,14989,15296,15319,15325,15328,15484,15493,15536,15649,15655])))) (.node 17464 (.node 16639 (.leaf [15695,15814,15820,15860,15896,15911,15979,15988,16244,16318,16454,16483]) (.leaf [16639,16645,16804,16940,16949,16969,16975,17066,17134,17140,17399,17444])) (.node 18460 (.leaf [17464,17470,17473,17638,17771,17794,17879,17965,18056,18101,18386,18454]) (.node 19120 (.leaf [18460,18463,18539,18625,18628,18860,18920,18949,18955,18958,19085,19114]) (.leaf [19120,19279,19285,21760,21763,21836,21919,21925,21995,22004,22084,22090])))))) (.node 31330 (.node 26218 (.node 23831 (.node 22744 (.leaf [22160,22166,22175,22249,22255,22258,22304,22331,22414,22631,22715,22721]) (.leaf [22744,22750,22820,22909,22915,23074,23216,23239,23245,23248,23410,23569])) (.node 24866 (.leaf [23831,23905,23908,24044,24235,24238,24275,24365,24400,24530,24559,24568]) (.node 25529 (.leaf [24866,24889,24941,24989,25025,25060,25109,25151,25219,25301,25390,25469]) (.leaf [25529,25555,25595,25714,25720,25723,25964,26015,26044,26050,26053,26209])))) (.node 28189 (.node 27245 (.leaf [26218,26255,26264,26294,26306,26374,26383,26456,26539,26710,27040,27199]) (.leaf [27245,27364,27373,27500,27535,27538,27626,27700,27836,27859,27865,28100])) (.node 29234 (.leaf [28189,28198,28265,28325,28354,28490,28519,28528,28684,29096,29114,29185]) (.node 30499 (.leaf [29234,29509,29561,29564,29651,29674,29848,30004,30224,30334,30340,30380]) (.leaf [30499,30575,30670,30673,30829,30835,30838,30994,31000,31003,31205,31324]))))) (.node 36280 (.node 33110 (.node 32129 (.leaf [31330,31333,31370,31466,31489,31631,31654,31660,31745,31819,31895,31990]) (.leaf [32129,32149,32369,32396,32411,32450,32644,32809,32818,32861,32864,32909])) (.node 34129 (.leaf [33110,33469,33515,33605,33634,33643,33799,33805,33896,33970,33973,34046]) (.node 35216 (.leaf [34129,34205,34535,34624,34721,34795,34844,34954,35030,35051,35119,35125]) (.leaf [35216,35614,35623,35788,35879,35953,36020,36035,36109,36115,36118,36161])))) (.node 38923 (.node 37264 (.leaf [36280,36283,36359,36371,36448,36775,36778,36905,37034,37099,37105,37244]) (.node 38095 (.leaf [37264,37270,37435,37730,37765,37811,37856,37895,37901,37930,37933,38089]) (.leaf [38095,38186,38254,38260,38263,38419,38428,38474,38555,38584,38590,38920]))) (.node 39580 (.leaf [38923,38960,38990,39088,39341,39389,39409,39415,39418,39491,39551,39574]) (.node 40399 (.leaf [39580,39794,39989,40040,40069,40078,40169,40234,40240,40243,40289,40319]) (.leaf [40399,40405,40454,40570])))))))

set_option maxRecDepth 100000 in
private def t13 : Tree :=
  (.node 19304 (.node 11051 (.node 6095 (.node 4280 (.leaf [2465,2474,2636,2639,2795,2960,2969,3125,3134,3464,3626,3629]) (.leaf [4280,4289,4616,4619,4775,4781,5105,5114,5279,5609,5774,5930])) (.node 8081 (.leaf [6095,6260,6266,6434,6755,6761,6764,6929,7085,7094,7250,7424]) (.leaf [8081,8084,8411,8414,8576,8579,9074,9560,9896,10391,10556,10715]))) (.node 14681 (.node 12860 (.leaf [11051,11054,11210,11375,11384,11540,12035,12200,12206,12374,12536,12695]) (.leaf [12860,12869,13199,13355,13364,13526,13529,14345,14354,14510,14519,14675])) (.node 16820 (.leaf [14681,15014,15341,15344,15500,15665,15674,15995,16004,16325,16334,16661]) (.leaf [16820,16829,16985,17159,17654,17819,18140,18146,18476,18479,18971,19139])))) (.node 30854 (.node 26399 (.node 23594 (.leaf [19304,21776,21944,22100,22109,22265,22430,22436,22760,22934,23090,23264]) (.leaf [23594,24245,24254,24575,24581,24911,24914,25241,25565,25736,26060,26069])) (.node 28214 (.leaf [26399,26555,26564,26726,27050,27059,27380,27551,27554,27710,27884,28211]) (.leaf [28214,28370,28535,28544,28874,29204,29366,29855,30029,30359,30515,30845]))) (.node 35309 (.node 33491 (.leaf [30854,31349,31844,32006,32009,32174,32504,32660,32669,32825,32834,32990]) (.leaf [33491,33659,33815,33986,34145,34151,34154,34319,34649,34979,35300,35306])) (.node 37280 (.leaf [35309,35795,35801,35804,35966,36125,36299,36464,36785,36794,36950,36959]) (.node 39269 (.leaf [37280,37445,37454,37784,38270,38279,38441,38609,38936,38939,39104,39260]) (.leaf [39269,39434,39599,39929,40094,40424,40580,40589,40745]))))))

set_option maxRecDepth 100000 in
private def t14 : Tree :=
  (.node 22084 (.node 11365 (.node 6056 (.node 3029 (.leaf [2330,2426,2455,2458,2504,2711,2750,2759,2779,2915,2944,2950]) (.node 4685 (.leaf [3029,3115,3536,3604,3610,3778,4079,4099,4105,4175,4571,4679]) (.leaf [4685,5060,5095,5254,5260,5593,5684,5729,5749,5755,5894,5920]))) (.node 8398 (.node 7240 (.leaf [6056,6085,6164,6244,6250,6341,6629,6745,6748,6875,6980,7069]) (.leaf [7240,7319,7661,7894,7991,8059,8065,8159,8224,8230,8369,8395])) (.node 10349 (.leaf [8398,8444,8890,9055,9214,9379,9385,9544,9553,10048,10085,10204]) (.leaf [10349,10369,10375,10378,10540,10625,10705,11009,11029,11035,11194,11359])))) (.node 14998 (.node 13504 (.node 12520 (.leaf [11365,11368,11459,11530,11579,11669,11689,11695,12019,12275,12281,12355]) (.leaf [12520,12679,12685,13145,13180,13259,13271,13274,13415,13436,13439,13484])) (.node 14549 (.leaf [13504,13604,13646,13715,13754,13814,13840,14170,14261,14329,14375,14500]) (.leaf [14549,14579,14585,14636,14665,14714,14759,14795,14824,14830,14833,14995]))) (.node 17638 (.node 16286 (.leaf [14998,15209,15569,15649,15655,15658,15814,15820,15823,15911,15985,16199]) (.leaf [16286,16315,16639,16645,16694,16810,16859,16949,16975,17054,17134,17470])) (.node 18599 (.leaf [17638,17729,17794,17849,17891,17939,17959,17965,18133,18460,18463,18509]) (.leaf [18599,18784,18790,18881,18884,18949,18955,19034,19049,19120,21760,21851]))))) (.node 29810 (.node 25964 (.node 23245 (.leaf [22084,22169,22255,22304,22340,22634,22744,22964,23080,23083,23159,23219]) (.node 24400 (.leaf [23245,23315,23336,23404,23410,23540,23578,23819,23905,24070,24164,24229]) (.leaf [24400,24403,24889,24895,25025,25060,25310,25390,25436,25469,25475,25555]))) (.node 27500 (.node 26636 (.leaf [25964,26015,26024,26044,26050,26099,26129,26345,26374,26383,26519,26545]) (.leaf [26636,26684,26704,26924,27005,27014,27034,27040,27110,27179,27205,27370])) (.node 28829 (.leaf [27500,27535,27584,27605,27700,27703,27794,27865,27868,28169,28519,28739]) (.leaf [28829,28855,29114,29264,29315,29353,29390,29585,29594,29606,29756,29774])))) (.node 35546 (.node 32414 (.node 31003 (.leaf [29810,29819,30269,30334,30340,30343,30508,30590,30670,30716,30835,30965]) (.leaf [31003,31250,31295,31379,31660,31874,31904,31990,31993,32081,32149,32366])) (.node 33643 (.leaf [32414,32564,32615,32729,32809,32815,33359,33475,33478,33515,33554,33640]) (.leaf [33643,33770,33884,33899,33973,34274,34630,34633,34954,34960,35119,35174]))) (.node 38885 (.node 36704 (.leaf [35546,35620,35714,35779,35944,35950,36118,36245,36280,36410,36445,36686]) (.leaf [36704,36775,36989,37070,37099,37270,37438,37730,37924,38024,38234,38260])) (.node 39913 (.leaf [38885,38920,39059,39134,39176,39244,39250,39415,39545,39574,39824,39910]) (.leaf [39913,39956,40040,40078,40234,40243,40399,40405,40408,40496,40570,40729]))))))

set_option maxRecDepth 100000 in
private def t15 : Tree :=
  (.node 22406 (.node 11579 (.node 6044 (.node 3599 (.node 2699 (.leaf [2339,2369,2405,2444,2456,2510,2525,2534,2594,2600,2624,2690]) (.node 3095 (.leaf [2699,2705,2714,2774,2849,2924,2969,3029,3044,3071,3073,3089]) (.leaf [3095,3359,3371,3404,3410,3419,3434,3449,3485,3524,3560,3590]))) (.node 4885 (.node 3956 (.leaf [3599,3605,3629,3671,3674,3680,3779,3815,3836,3869,3895,3899]) (.leaf [3956,3989,4004,4034,4124,4154,4220,4286,4559,4739,4844,4880])) (.node 5653 (.leaf [4885,4889,5054,5084,5174,5189,5215,5225,5249,5519,5570,5630]) (.leaf [5653,5654,5704,5735,5804,5876,5878,5900,5924,5975,5999,6043])))) (.node 7361 (.node 6749 (.leaf [6044,6089,6134,6179,6209,6221,6344,6626,6650,6695,6703,6734]) (.node 7034 (.leaf [6749,6764,6784,6809,6838,6839,6869,6884,6899,6905,6971,6989]) (.leaf [7034,7049,7124,7136,7151,7196,7199,7214,7259,7280,7334,7355]))) (.node 9344 (.node 7994 (.leaf [7361,7376,7379,7394,7655,7685,7694,7706,7709,7715,7739,7904]) (.leaf [7994,8084,8144,8180,8234,8249,8369,8399,8804,9119,9260,9299])) (.node 10910 (.leaf [9344,9440,9476,9508,9521,9554,9770,9929,9950,10109,10205,10355]) (.leaf [10910,10919,10934,11000,11006,11030,11150,11156,11204,11255,11264,11380]))))) (.node 16273 (.node 13484 (.node 12611 (.leaf [11579,11909,11921,11924,11999,12089,12140,12170,12179,12419,12434,12524]) (.node 13109 (.leaf [12611,12640,12644,12659,12689,12800,12808,12815,13055,13064,13094,13100]) (.leaf [13109,13196,13229,13235,13259,13319,13364,13394,13406,13429,13439,13466]))) (.node 15200 (.node 14225 (.leaf [13484,13595,13754,13768,13841,13859,14054,14090,14099,14129,14141,14159]) (.leaf [14225,14290,14315,14549,14570,14579,14624,14744,14779,14789,14804,15005])) (.node 15674 (.leaf [15200,15281,15284,15314,15344,15389,15419,15530,15551,15614,15626,15644]) (.leaf [15674,15740,15770,15866,15884,15904,15944,15950,15971,15995,16205,16244])))) (.node 17810 (.node 16715 (.leaf [16273,16289,16295,16376,16454,16460,16475,16499,16544,16559,16574,16595]) (.node 17450 (.leaf [16715,16739,16799,16886,16904,16934,16979,17366,17384,17399,17420,17441]) (.leaf [17450,17465,17519,17549,17609,17624,17681,17690,17714,17750,17765,17795]))) (.node 18884 (.node 18434 (.leaf [17810,17840,17879,17894,18020,18029,18044,18050,18104,18119,18140,18389]) (.leaf [18434,18449,18455,18545,18554,18629,18635,18641,18643,18745,18776,18860])) (.node 21749 (.leaf [18884,19034,19049,19070,19075,19094,19106,19124,19139,19250,21644,21709]) (.leaf [21749,21809,21899,21929,22061,22064,22184,22214,22235,22325,22334,22394])))))) (.node 32534 (.node 28244 (.node 25034 (.node 22979 (.leaf [22406,22409,22415,22430,22649,22664,22670,22805,22865,22904,22919,22955]) (.node 24035 (.leaf [22979,23204,23294,23335,23339,23399,23458,23549,23864,23975,23984,23999]) (.leaf [24035,24119,24149,24161,24221,24230,24245,24296,24356,24359,24440,24944]))) (.node 26384 (.node 25964 (.leaf [25034,25049,25279,25289,25315,25379,25385,25400,25564,25646,25730,25931]) (.leaf [25964,26000,26024,26030,26099,26114,26135,26234,26255,26285,26354,26369])) (.node 27026 (.leaf [26384,26444,26459,26540,26594,26621,26624,26699,26714,26924,26939,26954]) (.leaf [27026,27059,27089,27155,27389,27455,27584,27689,27755,27820,28079,28160])))) (.node 29864 (.node 28645 (.leaf [28244,28259,28274,28319,28364,28369,28439,28474,28475,28499,28526,28529]) (.node 29189 (.leaf [28645,28646,28685,28699,28739,28769,28784,28829,28850,28874,29069,29099]) (.leaf [29189,29234,29249,29321,29324,29480,29579,29609,29654,29690,29735,29819]))) (.node 30980 (.node 30554 (.leaf [29864,29884,29975,30245,30254,30266,30389,30419,30479,30500,30509,30551]) (.leaf [30554,30629,30710,30730,30755,30761,30794,30809,30839,30896,30958,30974])) (.node 31484 (.leaf [30980,31004,31210,31211,31220,31235,31244,31259,31279,31445,31460,31469]) (.leaf [31484,31580,31754,31829,31949,31979,32069,32399,32414,32440,32489,32525]))))) (.node 37010 (.node 34796 (.node 32995 (.leaf [32534,32579,32654,32699,32726,32774,32795,32810,32834,32909,32936,32966]) (.node 33806 (.leaf [32995,32999,33149,33374,33386,33434,33494,33524,33560,33599,33701,33770]) (.leaf [33806,33869,33959,34034,34151,34280,34550,34619,34691,34709,34724,34745]))) (.node 35774 (.node 35240 (.leaf [34796,34844,34859,34934,34979,35009,35015,35090,35126,35189,35195,35210]) (.leaf [35240,35245,35279,35294,35504,35531,35534,35549,35609,35699,35714,35750])) (.node 36665 (.leaf [35774,35804,36005,36029,36044,36119,36161,36179,36209,36254,36284,36329]) (.leaf [36665,36686,36689,36734,36761,36794,36869,36899,36944,36980,36989,36995])))) (.node 38939 (.node 37925 (.node 37364 (.leaf [37010,37061,37063,37079,37085,37091,37109,37151,37259,37271,37274,37349]) (.leaf [37364,37394,37409,37445,37649,37661,37685,37715,37739,37751,37810,37850])) (.node 38264 (.leaf [37925,37970,37985,38045,38050,38069,38144,38156,38209,38210,38225,38234]) (.leaf [38264,38279,38309,38354,38399,38516,38605,38804,38825,38840,38894,38924]))) (.node 39830 (.node 39299 (.leaf [38939,39014,39065,39074,39086,39104,39155,39164,39179,39239,39251,39269]) (.leaf [39299,39341,39365,39389,39401,39469,39530,39536,39539,39584,39599,39800])) (.node 40070 (.leaf [39830,39881,39884,39914,39929,39950,39974,39989,40031,40033,40040,40055]) (.leaf [40070,40169,40289,40325,40364,40385,40466,40469,40559])))))))

set_option maxRecDepth 100000 in
private def t16 : Tree :=
  (.node 23429 (.node 12209 (.node 4949 (.leaf [2474,2636,2795,2804,3629,3794,3950,4115,4289,4610,4619,4784]) (.node 7910 (.leaf [4949,5111,5114,5270,5279,5609,6104,6434,6764,7094,7745,7754]) (.leaf [7910,8246,8579,9566,10394,10550,11219,11375,11381,11540,11714,12044]))) (.node 14849 (.leaf [12209,12701,12869,13199,13529,13685,13856,13859,14180,14189,14345,14681]) (.node 18644 (.leaf [14849,15014,15344,15674,16334,17150,17159,17654,17819,18146,18479,18635]) (.leaf [18644,18974,19295,19304,21779,21944,22109,22430,22769,22925,22934,23426])))) (.node 31844 (.node 26069 (.leaf [23429,23585,23594,24080,24089,24245,24419,24584,24911,25241,25565,25574]) (.node 28544 (.leaf [26069,26225,26234,26390,26399,26729,27050,27221,27710,27884,28214,28370]) (.leaf [28544,29204,29699,29864,30029,30359,30686,30689,31010,31019,31349,31676]))) (.node 34649 (.leaf [31844,32174,32504,32660,32669,32834,33494,33815,33980,34319,34640,34646]) (.node 37454 (.leaf [34649,34814,34979,35135,35801,35969,36299,36461,36464,36794,37286,37289]) (.leaf [37454,37784,38105,38270,38600,38609,38939,39269,40091,40415])))))

set_option maxRecDepth 100000 in
private def t17 : Tree :=
  (.node 23234 (.node 12365 (.node 6734 (.node 4106 (.node 3073 (.node 2504 (.leaf [2353,2360,2369,2375,2381,2404,2420,2429,2435,2441,2459,2473]) (.node 2711 (.leaf [2504,2509,2525,2531,2534,2549,2594,2609,2624,2630,2674,2681]) (.leaf [2711,2734,2750,2759,2795,2833,2864,2899,2921,2930,2939,2945]))) (.node 3425 (.leaf [3073,3074,3089,3101,3110,3119,3328,3329,3344,3374,3404,3419]) (.node 3629 (.leaf [3425,3440,3460,3461,3499,3529,3530,3566,3575,3590,3599,3625]) (.leaf [3629,3650,3694,3724,3839,3860,3869,3920,3929,3944,4070,4100])))) (.node 5110 (.node 4495 (.leaf [4106,4109,4114,4154,4169,4190,4199,4244,4256,4280,4483,4489]) (.node 4879 (.leaf [4495,4520,4525,4559,4580,4609,4679,4720,4730,4825,4829,4859]) (.leaf [4879,4886,4901,4919,4939,4940,4945,4993,5051,5069,5075,5099]))) (.node 5819 (.node 5570 (.leaf [5110,5141,5159,5185,5231,5234,5240,5246,5269,5515,5519,5548]) (.leaf [5570,5579,5585,5653,5675,5684,5705,5714,5741,5765,5774,5818])) (.node 6224 (.leaf [5819,5870,5900,5939,5983,6014,6034,6086,6094,6095,6179,6206]) (.leaf [6224,6239,6245,6364,6628,6629,6640,6659,6664,6673,6674,6731]))))) (.node 8848 (.node 7409 (.node 6914 (.leaf [6734,6754,6764,6794,6809,6824,6839,6859,6866,6890,6896,6905]) (.node 7205 (.leaf [6914,6959,7001,7004,7024,7031,7049,7064,7076,7090,7120,7199]) (.leaf [7205,7241,7250,7259,7286,7289,7319,7334,7364,7376,7379,7394]))) (.node 8179 (.node 7856 (.leaf [7409,7421,7610,7618,7619,7661,7664,7700,7751,7790,7798,7825]) (.leaf [7856,7859,7865,7889,7895,7904,7945,8024,8039,8051,8074,8156])) (.node 8344 (.leaf [8179,8195,8216,8219,8225,8239,8240,8270,8279,8294,8300,8324]) (.leaf [8344,8375,8384,8405,8474,8489,8561,8564,8569,8576,8789,8809])))) (.node 10631 (.node 9374 (.leaf [8848,8879,8899,9011,9065,9073,9239,9259,9283,9311,9365,9371]) (.node 10136 (.leaf [9374,9425,9448,9508,9509,9769,9851,9898,9925,10034,10055,10090]) (.leaf [10136,10190,10219,10220,10273,10324,10340,10355,10370,10430,10454,10490]))) (.node 11540 (.node 11263 (.leaf [10631,10654,10700,10933,10961,10985,11009,11015,11036,11098,11156,11186]) (.leaf [11263,11264,11284,11285,11321,11330,11360,11411,11429,11449,11531,11534])) (.node 12073 (.leaf [11540,11549,11621,11644,11669,11690,11905,11950,11980,12020,12029,12070]) (.leaf [12073,12110,12115,12139,12185,12194,12199,12206,12283,12311,12344,12364])))))) (.node 16475 (.node 14324 (.node 13499 (.node 12700 (.leaf [12365,12394,12445,12449,12479,12524,12568,12614,12634,12650,12665,12695]) (.node 13190 (.leaf [12700,12748,12775,12805,12845,13069,13094,13100,13139,13160,13175,13189]) (.leaf [13190,13199,13220,13229,13259,13294,13331,13384,13439,13484,13490,13496]))) (.node 13684 (.leaf [13499,13505,13519,13520,13525,13555,13574,13630,13633,13655,13664,13679]) (.node 14069 (.leaf [13684,13690,13724,13766,13769,13790,13814,13826,13844,13850,14054,14068]) (.leaf [14069,14084,14099,14129,14144,14165,14189,14210,14234,14261,14290,14315])))) (.node 15439 (.node 14675 (.leaf [14324,14330,14336,14380,14456,14501,14545,14564,14614,14615,14639,14669]) (.node 14900 (.leaf [14675,14744,14759,14789,14804,14810,14816,14825,14834,14878,14879,14884]) (.leaf [14900,14924,14944,14960,14984,15010,15239,15274,15311,15334,15335,15404]))) (.node 15859 (.node 15665 (.leaf [15439,15440,15494,15539,15560,15569,15575,15604,15620,15650,15659,15664]) (.leaf [15665,15674,15701,15718,15719,15725,15745,15746,15806,15809,15815,15829])) (.node 16220 (.leaf [15859,15883,15899,15940,15959,15971,15974,15989,16189,16198,16199,16205]) (.leaf [16220,16229,16234,16235,16244,16319,16399,16406,16438,16439,16445,16466]))))) (.node 18554 (.node 17398 (.node 16769 (.leaf [16475,16495,16498,16544,16571,16664,16690,16699,16715,16729,16730,16766]) (.node 17024 (.leaf [16769,16805,16814,16819,16828,16874,16889,16904,16934,16949,16955,16979]) (.leaf [17024,17095,17114,17129,17144,17149,17150,17155,17158,17344,17354,17384]))) (.node 18005 (.node 17698 (.leaf [17398,17456,17459,17465,17474,17480,17519,17600,17624,17639,17674,17680]) (.leaf [17698,17705,17729,17759,17789,17819,17849,17870,17876,17920,17960,17969])) (.node 18131 (.leaf [18005,18028,18035,18050,18080,18095,18101,18104,18110,18116,18119,18125]) (.leaf [18131,18145,18149,18358,18374,18380,18385,18389,18409,18455,18479,18523])))) (.node 21839 (.node 18965 (.leaf [18554,18575,18581,18584,18614,18629,18634,18874,18880,18904,18926,18929]) (.node 21649 (.leaf [18965,19016,19018,19049,19070,19094,19129,19175,19235,19259,19274,19280]) (.leaf [21649,21665,21688,21719,21734,21740,21746,21749,21764,21776,21815,21830]))) (.node 22625 (.node 22099 (.leaf [21839,21854,21884,21911,21920,21970,21989,22009,22048,22064,22076,22094]) (.leaf [22099,22151,22214,22226,22241,22274,22325,22334,22394,22400,22424,22429])) (.node 22864 (.leaf [22625,22634,22646,22675,22699,22706,22730,22736,22759,22810,22829,22844]) (.leaf [22864,22895,22925,22979,23036,23089,23125,23143,23171,23173,23216,23219]))))))) (.node 32654 (.node 27739 (.node 25706 (.node 24440 (.node 23803 (.leaf [23234,23240,23264,23309,23330,23339,23384,23458,23470,23494,23788,23795]) (.node 24184 (.leaf [23803,23854,23914,23924,23953,23954,24059,24115,24133,24140,24163,24164]) (.leaf [24184,24191,24244,24250,24280,24290,24328,24349,24365,24386,24389,24409]))) (.node 24910 (.leaf [24440,24445,24449,24460,24485,24514,24530,24844,24845,24875,24881,24896]) (.node 25244 (.leaf [24910,24941,25025,25049,25055,25064,25100,25105,25120,25214,25234,25240]) (.leaf [25244,25264,25316,25346,25394,25406,25480,25484,25594,25610,25675,25685])))) (.node 26624 (.node 26144 (.leaf [25706,25930,25940,25964,25999,26024,26045,26054,26059,26111,26129,26143]) (.node 26354 (.leaf [26144,26180,26189,26210,26224,26254,26264,26269,26294,26299,26305,26339]) (.leaf [26354,26369,26395,26399,26441,26443,26464,26465,26501,26525,26594,26605]))) (.node 27215 (.node 26969 (.leaf [26624,26629,26635,26639,26666,26675,26684,26699,26705,26924,26930,26954]) (.leaf [26969,26989,27035,27041,27049,27050,27100,27134,27164,27191,27194,27209])) (.node 27521 (.leaf [27215,27245,27275,27281,27298,27379,27385,27433,27434,27455,27494,27500]) (.leaf [27521,27536,27539,27551,27553,27575,27614,27629,27659,27665,27686,27710]))))) (.node 30266 (.node 28708 (.node 28184 (.leaf [27739,27745,27748,27763,27814,27830,27839,27860,27869,27874,28169,28181]) (.node 28424 (.leaf [28184,28199,28214,28265,28274,28280,28340,28355,28364,28379,28399,28409]) (.leaf [28424,28481,28499,28535,28541,28543,28544,28588,28601,28646,28649,28676]))) (.node 29636 (.node 29233 (.leaf [28708,28745,28769,28805,28829,28835,29080,29114,29171,29189,29201,29225]) (.leaf [29233,29246,29279,29339,29434,29464,29471,29504,29524,29579,29585,29609])) (.node 29825 (.leaf [29636,29645,29654,29660,29666,29669,29684,29741,29750,29759,29765,29774]) (.leaf [29825,29834,29861,29924,29959,29969,29981,30014,30019,30214,30229,30254])))) (.node 31016 (.node 30553 (.leaf [30266,30269,30299,30335,30355,30388,30389,30419,30434,30509,30544,30545]) (.node 30794 (.leaf [30553,30559,30560,30589,30620,30626,30650,30656,30665,30679,30761,30793]) (.leaf [30794,30809,30815,30824,30844,30895,30914,30920,30959,30974,31001,31009]))) (.node 31901 (.node 31444 (.leaf [31016,31204,31214,31255,31256,31286,31304,31319,31325,31400,31421,31423]) (.leaf [31444,31445,31484,31490,31514,31585,31669,31709,31750,31799,31870,31895])) (.node 32404 (.leaf [31901,31904,31946,31955,31994,32009,32038,32074,32104,32369,32374,32399]) (.leaf [32404,32474,32489,32495,32501,32504,32534,32564,32621,32624,32630,32639])))))) (.node 36914 (.node 34784 (.node 33611 (.node 33029 (.leaf [32654,32699,32720,32735,32789,32824,32855,32878,32879,32906,32960,32966]) (.node 33424 (.leaf [33029,33041,33073,33119,33134,33140,33154,33163,33359,33364,33389,33394]) (.leaf [33424,33425,33446,33449,33461,33464,33490,33491,33515,33539,33589,33590]))) (.node 34064 (.node 33899 (.leaf [33611,33620,33626,33629,33641,33650,33695,33764,33776,33785,33791,33869]) (.leaf [33899,33926,33928,33944,33959,33965,33974,33988,34019,34025,34033,34055])) (.node 34528 (.leaf [34064,34084,34094,34109,34124,34130,34145,34183,34195,34214,34229,34316]) (.leaf [34528,34529,34579,34610,34619,34625,34639,34679,34709,34715,34744,34751])))) (.node 35668 (.node 34978 (.leaf [34784,34805,34814,34841,34874,34888,34909,34925,34940,34949,34964,34970]) (.node 35291 (.leaf [34978,35014,35030,35044,35074,35111,35165,35174,35179,35210,35219,35270]) (.leaf [35291,35299,35308,35309,35504,35534,35549,35569,35594,35606,35630,35659]))) (.node 36194 (.node 35959 (.leaf [35668,35699,35704,35734,35750,35774,35789,35875,35899,35906,35936,35951]) (.leaf [35959,35960,36014,36064,36080,36086,36101,36119,36124,36130,36134,36179])) (.node 36394 (.leaf [36194,36206,36229,36239,36254,36266,36290,36343,36344,36364,36371,36373]) (.leaf [36394,36401,36449,36454,36659,36704,36725,36730,36761,36779,36860,36889]))))) (.node 39005 (.node 37730 (.node 37114 (.leaf [36914,36941,36944,36959,36989,36994,37019,37064,37079,37085,37091,37100]) (.node 37333 (.leaf [37114,37115,37121,37166,37169,37175,37190,37235,37250,37265,37274,37319]) (.leaf [37333,37349,37361,37394,37400,37424,37430,37453,37649,37663,37664,37724]))) (.node 38351 (.node 38009 (.leaf [37730,37736,37745,37769,37784,37820,37849,37850,37879,37925,37993,38000]) (.leaf [38009,38015,38053,38066,38081,38084,38144,38149,38189,38264,38323,38330])) (.node 38549 (.leaf [38351,38354,38381,38384,38411,38420,38444,38464,38479,38486,38519,38540]) (.leaf [38549,38555,38570,38576,38795,38849,38876,38924,38935,38938,38939,38999])))) (.node 39869 (.node 39265 (.leaf [39005,39011,39034,39059,39080,39103,39104,39133,39134,39139,39239,39254]) (.node 39500 (.leaf [39265,39269,39289,39298,39343,39344,39364,39424,39455,39470,39475,39499]) (.leaf [39500,39509,39530,39554,39560,39566,39575,39599,39794,39800,39808,39824]))) (.node 40394 (.node 40120 (.leaf [39869,39875,39899,39919,39920,39929,40000,40003,40040,40049,40064,40070]) (.leaf [40120,40121,40129,40189,40220,40235,40255,40258,40288,40319,40370,40391])) (.node 40730 (.leaf [40394,40409,40454,40468,40499,40526,40556,40565,40574,40633,40684,40721]) (.leaf [40730,40744]))))))))

set_option maxRecDepth 100000 in
private def t18 : Tree :=
  (.node 22676 (.node 11354 (.node 5606 (.node 3491 (.node 2906 (.leaf [2339,2411,2413,2429,2459,2465,2474,2495,2600,2630,2705,2804]) (.leaf [2906,2990,2999,3064,3065,3074,3110,3326,3344,3359,3364,3416])) (.node 4124 (.leaf [3491,3521,3584,3734,3815,3830,3866,3950,3985,4019,4034,4109]) (.node 4934 (.leaf [4124,4250,4271,4280,4511,4571,4604,4619,4685,4775,4826,4880]) (.leaf [4934,4940,4970,4991,5015,5099,5144,5165,5210,5264,5546,5564])))) (.node 8195 (.node 6266 (.leaf [5606,5705,5744,5773,5774,5804,5879,5906,6095,6104,6209,6221]) (.node 7064 (.leaf [6266,6290,6326,6626,6659,6716,6746,6815,6830,6865,6989,7004]) (.leaf [7064,7070,7091,7094,7129,7169,7220,7361,7736,7754,7910,7916]))) (.node 8576 (.leaf [8195,8204,8219,8234,8249,8291,8294,8306,8309,8444,8450,8555]) (.node 9806 (.leaf [8576,8899,8906,8930,8954,9004,9074,9104,9176,9508,9761,9794]) (.leaf [9806,9896,9941,9944,10124,10181,10535,10556,10670,10919,11006,11330]))))) (.node 16499 (.node 14128 (.node 12344 (.leaf [11354,11384,11540,11549,11660,11675,11696,11921,12014,12041,12206,12209]) (.node 13106 (.leaf [12344,12356,12469,12485,12515,12599,12656,12674,12680,12761,13061,13094]) (.leaf [13106,13109,13199,13316,13319,13325,13334,13484,13754,13829,14054,14081]))) (.node 14816 (.leaf [14128,14141,14189,14215,14231,14249,14290,14336,14420,14489,14681,14711]) (.node 15695 (.leaf [14816,14819,14849,14981,14990,15299,15335,15395,15455,15509,15629,15650]) (.leaf [15695,15836,15875,15980,16274,16289,16301,16319,16334,16409,16439,16469])))) (.node 18829 (.node 17399 (.leaf [16499,16601,16649,16715,16784,16790,16856,16900,16925,17089,17150,17384]) (.node 18044 (.leaf [17399,17480,17510,17525,17540,17563,17630,17759,17810,17819,17861,17915]) (.leaf [18044,18050,18104,18149,18344,18389,18449,18479,18665,18671,18719,18776]))) (.node 19286 (.leaf [18829,18839,18854,18860,18875,18920,18995,19046,19078,19121,19124,19181]) (.node 22070 (.leaf [19286,19295,19301,21641,21671,21689,21709,21710,21776,21854,22004,22010]) (.leaf [22070,22076,22099,22100,22244,22250,22274,22301,22319,22325,22409,22430])))))) (.node 32669 (.node 27044 (.node 24821 (.node 23801 (.leaf [22676,22844,22865,22901,23051,23200,23249,23255,23264,23429,23450,23530]) (.leaf [23801,23831,23863,23885,24119,24149,24200,24245,24284,24305,24349,24575])) (.node 25385 (.leaf [24821,24854,24914,24986,25046,25241,25243,25244,25340,25345,25349,25376]) (.node 26399 (.leaf [25385,25481,25511,25964,26099,26173,26210,26219,26255,26276,26285,26384]) (.leaf [26399,26549,26600,26705,26714,26720,26726,26729,26921,26945,26954,26996])))) (.node 29930 (.node 27710 (.leaf [27044,27130,27215,27269,27326,27359,27419,27455,27461,27485,27584,27656]) (.node 28544 (.leaf [27710,27719,27791,27860,28184,28214,28244,28274,28310,28379,28499,28529]) (.leaf [28544,28664,28685,28775,28784,28820,29134,29300,29690,29804,29819,29825]))) (.node 30898 (.leaf [29930,29960,29996,30020,30224,30266,30335,30464,30509,30566,30635,30740]) (.node 31970 (.leaf [30898,31019,31285,31304,31484,31499,31514,31589,31799,31820,31901,31919]) (.leaf [31970,32009,32369,32414,32435,32471,32501,32504,32570,32579,32660,32665]))))) (.node 37781 (.node 35504 (.node 33461 (.leaf [32669,32699,32744,32795,32939,32960,32984,32990,33116,33125,33164,33404]) (.node 34316 (.leaf [33461,33569,33596,33611,33716,33815,33845,33866,34100,34121,34219,34265]) (.leaf [34316,34580,34814,34874,34915,34970,34979,35099,35165,35173,35264,35309]))) (.node 36134 (.leaf [35504,35549,35569,35606,35609,35621,35675,35834,35936,35966,36044,36119]) (.node 37079 (.leaf [36134,36170,36176,36194,36296,36659,36686,36794,36821,36854,36959,37025]) (.leaf [37079,37100,37109,37265,37280,37319,37346,37385,37406,37421,37445,37664])))) (.node 39884 (.node 38420 (.leaf [37781,37784,37844,37856,37931,37991,38171,38309,38354,38374,38380,38399]) (.node 39260 (.leaf [38420,38426,38444,38471,38479,38606,38804,38809,39014,39050,39065,39164]) (.leaf [39260,39329,39335,39344,39389,39506,39536,39545,39584,39590,39791,39800]))) (.node 40244 (.leaf [39884,39920,39926,39956,39959,39974,39989,40049,40169,40189,40214,40241]) (.node 40586 (.leaf [40244,40286,40289,40319,40364,40406,40454,40465,40490,40496,40520,40559]) (.leaf [40586,40618,40691,40715])))))))

set_option maxRecDepth 100000 in
private def t19 : Tree :=
  (.node 25435 (.node 10100 (.leaf [2594,3004,3041,3859,4595,5756,6074,6860,7334,8876,9769,10031]) (.node 17684 (.leaf [10100,10228,10295,10663,11285,12610,13138,13574,13826,14144,14554,16979]) (.leaf [17684,17884,18079,18134,18950,22048,22790,23165,23216,23414,24358,25385]))) (.node 30929 (.leaf [25435,26210,26294,27164,27605,27715,28249,28289,28813,29075,30229,30395]) (.node 37385 (.leaf [30929,31618,31895,32369,33529,33598,33950,33959,34769,34849,35090,36176]) (.leaf [37385,37679,37916,38480,39305,40423]))))

set_option maxRecDepth 100000 in
private def t20 : Tree :=
  (.node 23336 (.node 12155 (.node 6164 (.node 3914 (.node 2714 (.leaf [2330,2339,2366,2369,2420,2495,2534,2549,2585,2614,2669,2699]) (.node 3109 (.leaf [2714,2759,2779,2870,2915,2924,2944,2950,2990,3020,3029,3044]) (.leaf [3109,3115,3359,3371,3494,3584,3704,3749,3769,3824,3854,3905]))) (.node 4574 (.leaf [3914,3934,3989,4019,4076,4099,4154,4184,4264,4484,4511,4514]) (.node 5189 (.leaf [4574,4640,4676,4679,4691,4694,4814,4844,4859,5135,5144,5165]) (.leaf [5189,5225,5234,5260,5474,5564,5660,5729,5914,6005,6059,6134])))) (.node 7820 (.node 6719 (.leaf [6164,6176,6179,6224,6299,6329,6344,6380,6389,6415,6418,6659]) (.node 7154 (.leaf [6719,6794,6884,6910,6950,6986,6989,7001,7049,7078,7115,7124]) (.leaf [7154,7169,7205,7289,7310,7316,7370,7379,7640,7664,7709,7814]))) (.node 10250 (.node 8306 (.leaf [7820,7829,7874,7894,7940,7991,8065,8144,8204,8224,8276,8279]) (.leaf [8306,8369,8474,8534,8819,8984,9149,9314,9479,9809,9974,10045])) (.node 11120 (.leaf [10250,10280,10286,10369,10469,10543,10589,10634,10949,11075,11084,11114]) (.leaf [11120,11129,11279,11339,11435,11495,11501,11570,11606,11669,11939,11999]))))) (.node 17015 (.node 14090 (.node 12764 (.leaf [12155,12236,12260,12404,12425,12434,12449,12494,12514,12596,12599,12614]) (.node 13484 (.leaf [12764,12776,12779,12824,13094,13226,13229,13274,13319,13394,13421,13424]) (.leaf [13484,13589,13601,13646,13649,13724,13754,13760,13769,13814,14054,14075]))) (.node 15820 (.node 14924 (.leaf [14090,14173,14264,14500,14549,14570,14579,14639,14804,14879,14900,14909]) (.leaf [14924,14969,15209,15290,15299,15419,15539,15584,15629,15701,15749,15794])) (.node 16454 (.leaf [15820,15860,15869,15899,15914,15985,16199,16226,16244,16280,16409,16445]) (.leaf [16454,16556,16565,16571,16610,16724,16739,16804,16859,16901,16904,16946])))) (.node 19094 (.node 17774 (.leaf [17015,17024,17069,17114,17354,17375,17519,17564,17609,17711,17714,17720]) (.node 18389 (.leaf [17774,17800,17803,17879,17891,17894,17939,18044,18104,18130,18341,18344]) (.leaf [18389,18425,18509,18695,18701,18830,18884,18929,18949,19001,19004,19034]))) (.node 22184 (.node 21734 (.leaf [19094,19114,19160,19169,19190,19199,19214,19259,21644,21674,21686,21725]) (.leaf [21734,21760,21839,21854,21899,21925,21974,22004,22019,22064,22166,22181])) (.node 22724 (.leaf [22184,22304,22334,22346,22349,22385,22394,22625,22634,22676,22679,22715]) (.leaf [22724,22829,22841,22844,22918,23009,23159,23171,23174,23210,23239,23324])))))) (.node 32564 (.node 28244 (.node 25466 (.node 23999 (.leaf [23336,23339,23459,23480,23486,23489,23501,23504,23549,23575,23819,23879]) (.node 24898 (.leaf [23999,24044,24110,24209,24229,24326,24440,24476,24479,24539,24824,24869]) (.leaf [24898,24974,24989,25034,25100,25151,25196,25364,25384,25393,25430,25460]))) (.node 26189 (.leaf [25466,25484,25649,25694,25720,25925,25934,25964,26021,26053,26099,26129]) (.node 27529 (.leaf [26189,26624,26684,26713,26954,27014,27080,27089,27110,27119,27170,27509]) (.leaf [27529,27581,27584,27614,27749,27779,27839,28070,28079,28109,28195,28235])))) (.node 30245 (.node 29114 (.leaf [28244,28274,28280,28490,28499,28565,28739,28769,28784,28858,29069,29099]) (.node 29759 (.leaf [29114,29159,29234,29264,29279,29315,29324,29420,29444,29564,29609,29674]) (.leaf [29759,29774,29819,29885,29894,29924,29939,29981,29984,30013,30215,30224]))) (.node 31370 (.node 30644 (.leaf [30245,30254,30314,30340,30389,30419,30470,30479,30584,30599,30635,30641]) (.leaf [30644,30716,30719,30809,30829,30884,30911,30965,30974,31214,31244,31304])) (.node 31955 (.leaf [31370,31379,31460,31469,31544,31709,31754,31790,31799,31819,31874,31901]) (.leaf [31955,31964,32030,32039,32066,32069,32084,32120,32129,32369,32459,32534]))))) (.node 36989 (.node 34559 (.node 33029 (.leaf [32564,32615,32653,32696,32699,32729,32735,32744,32906,32909,32980,33020]) (.node 34046 (.leaf [33029,33145,33359,33389,33560,33614,33640,33734,33845,33854,33884,33964]) (.leaf [34046,34049,34100,34109,34184,34211,34214,34229,34514,34535,34541,34544]))) (.node 35831 (.node 35096 (.leaf [34559,34604,34633,34670,34709,34724,34841,34844,34874,34934,35039,35045]) (.leaf [35096,35165,35195,35204,35504,35525,35531,35534,35540,35696,35699,35714])) (.node 36329 (.leaf [35831,35864,35924,36029,36044,36080,36109,36118,36164,36194,36254,36320]) (.leaf [36329,36359,36374,36410,36419,36445,36659,36689,36704,36778,36824,36980])))) (.node 38834 (.node 37739 (.leaf [36989,37105,37154,37184,37319,37340,37349,37364,37400,37646,37649,37694]) (.node 38189 (.leaf [37739,37759,37814,37835,37841,37859,38024,38060,38069,38135,38141,38144]) (.leaf [38189,38234,38309,38354,38399,38425,38474,38504,38510,38519,38564,38804]))) (.node 40004 (.node 39494 (.leaf [38834,38894,38969,38999,39014,39134,39164,39179,39224,39326,39389,39464]) (.leaf [39494,39500,39545,39554,39794,39824,39839,39884,39910,39913,39950,39989])) (.node 40709 (.leaf [40004,40289,40334,40379,40399,40484,40499,40544,40619,40640,40649,40664]) (.leaf [40709])))))))

set_option maxRecDepth 100000 in
private def t21 : Tree :=
  (.node 23870 (.node 11570 (.node 6224 (.node 3935 (.leaf [2375,2381,2426,2456,2525,2666,2705,2996,3089,3680,3860,3914]) (.node 5060 (.leaf [3935,4235,4484,4520,4565,4676,4730,4739,4835,4931,4970,4979]) (.leaf [5060,5096,5225,5591,5660,5669,5681,5759,6005,6089,6155,6164]))) (.node 8486 (.leaf [6224,6245,6794,6875,6950,6995,7076,7376,7400,7736,7829,8324]) (.node 10016 (.leaf [8486,8795,8810,8984,9146,9221,9266,9311,9389,9455,9476,9524]) (.leaf [10016,10505,10706,11000,11279,11291,11330,11366,11450,11495,11501,11504])))) (.node 15911 (.node 13229 (.leaf [11570,11576,11600,11909,12065,12110,12191,12281,12425,12494,13151,13154]) (.node 14501 (.leaf [13229,13319,13385,13421,13475,13604,13676,13805,13841,14051,14240,14261]) (.leaf [14501,14579,14750,14804,14921,14996,15236,15455,15725,15740,15824,15899]))) (.node 19124 (.node 17636 (.leaf [15911,15950,16226,16859,16895,16940,17351,17384,17435,17465,17474,17555]) (.leaf [17636,17774,17801,18044,18386,18425,18461,18539,18590,18956,19085,19094])) (.node 22835 (.leaf [19124,21680,21761,21995,22010,22256,22304,22334,22346,22625,22664,22676]) (.leaf [22835,22955,23126,23129,23171,23174,23210,23339,23411,23549,23825,23831]))))) (.node 31499 (.node 27584 (.node 25265 (.leaf [23870,23906,23984,24035,24140,24161,24230,24311,24860,24869,24989,25025]) (.node 26711 (.leaf [25265,25295,25466,25640,25925,25961,25976,26135,26306,26465,26624,26636]) (.leaf [26711,26945,26954,27125,27179,27206,27275,27296,27464,27500,27536,27575]))) (.node 28784 (.leaf [27584,27785,27830,27866,28109,28115,28196,28244,28355,28445,28490,28769]) (.node 30470 (.leaf [28784,29105,29111,29324,29519,29564,29681,29765,29771,30305,30341,30389]) (.leaf [30470,30479,30509,30554,30635,30710,30761,30920,30974,31205,31379,31415])))) (.node 35210 (.node 32570 (.leaf [31499,31541,31580,31874,31955,31964,31991,32069,32366,32450,32489,32534]) (.node 33971 (.leaf [32570,32615,32699,32945,33026,33065,33071,33776,33806,33884,33890,33896]) (.leaf [33971,34055,34061,34109,34220,34505,34604,34709,35006,35030,35165,35204]))) (.node 38399 (.node 36866 (.leaf [35210,35534,35546,35549,35750,35789,36044,36161,36329,36740,36770,36824]) (.leaf [36866,36989,37031,37070,37079,37151,37196,37244,37436,37649,38189,38300])) (.node 40535 (.leaf [38399,38846,39005,39086,39410,39581,39830,39905,40076,40310,40325,40331]) (.leaf [40535,40655,40736]))))))

set_option maxRecDepth 100000 in
private def t22 : Tree :=
  (.leaf [3350,3605,6389,7400,10370,14141,23489,25550,26285,32039,34625,37760])

set_option maxRecDepth 100000 in
private def t23 : Tree :=
  (.node 22205 (.node 11126 (.node 4985 (.node 3596 (.leaf [2344,2501,2510,2575,2606,2699,2846,2909,2999,3005,3370,3590]) (.leaf [3596,3761,4100,4168,4199,4556,4676,4691,4721,4783,4850,4895])) (.node 7715 (.leaf [4985,5555,5609,5650,6215,6419,6719,6791,6959,7300,7400,7709]) (.node 8815 (.leaf [7715,7964,8014,8110,8188,8216,8285,8309,8510,8540,8564,8788]) (.leaf [8815,9026,9235,9275,9343,9371,9439,9530,10436,10496,10559,10604])))) (.node 14810 (.node 13154 (.leaf [11126,11158,11219,11455,11540,11653,12235,12418,12446,12680,12739,12839]) (.leaf [13154,13256,13274,13406,13595,13685,13729,14075,14165,14321,14489,14621])) (.node 16784 (.leaf [14810,14834,14890,15011,15209,15419,15446,15584,15670,15800,16229,16438]) (.node 18416 (.leaf [16784,16961,17036,17129,17428,17474,17488,17561,17690,17789,17860,18340]) (.leaf [18416,18464,18665,18715,19009,19109,19240,21770,21815,21926,22109,22144]))))) (.node 30359 (.node 26000 (.node 24215 (.leaf [22205,22270,22421,22625,22715,22730,23504,23533,23561,23785,23789,23920]) (.leaf [24215,24253,24515,24545,24584,24800,24949,25055,25241,25376,25618,25679])) (.node 27550 (.leaf [26000,26186,26269,26279,26549,26639,26915,26965,27014,27259,27430,27530]) (.node 28483 (.leaf [27550,27680,27686,27689,27845,27875,28190,28199,28241,28340,28346,28454]) (.leaf [28483,28505,28645,28859,29150,29234,29270,29405,29473,29531,29669,30356])))) (.node 36359 (.node 32444 (.leaf [30359,30401,30404,30425,31249,31250,31715,31841,32113,32129,32150,32380]) (.node 33859 (.leaf [32444,32624,32729,32770,33140,33149,33364,33380,33479,33569,33590,33686]) (.leaf [33859,34694,34796,34858,35285,35515,35570,35579,35684,35741,35930,36290]))) (.node 38474 (.leaf [36359,36701,36761,36929,37094,37145,37220,37685,37724,38219,38240,38345]) (.node 40034 (.leaf [38474,38938,39059,39134,39148,39175,39260,39314,39410,39509,39824,39925]) (.leaf [40034,40076,40138,40226,40325,40360,40394,40574]))))))

set_option maxRecDepth 100000 in
private def t24 : Tree :=
  (.node 17846 (.node 11174 (.node 5000 (.leaf [3419,3524,3584,3824,4154,4520,4565,4600,4670,4841,4933,4979]) (.node 7814 (.leaf [5000,5225,5231,5504,5720,5969,6164,6665,6719,6815,6950,7169]) (.leaf [7814,7865,8111,8474,8560,9299,9476,9785,10139,10256,10511,11084]))) (.node 13484 (.leaf [11174,11456,11533,11666,12104,12269,12494,12560,12611,13094,13183,13319]) (.node 15746 (.leaf [13484,13760,14219,14375,14665,14668,14879,14924,15490,15493,15584,15655]) (.leaf [15746,15794,16226,16235,17024,17114,17375,17549,17555,17675,17714,17765])))) (.node 29069 (.node 22061 (.leaf [17846,17879,18041,18365,18764,18920,19004,19259,19279,21635,21830,21974]) (.node 24944 (.leaf [22061,22175,22304,23315,23404,23990,24035,24374,24470,24479,24494,24895]) (.leaf [24944,25964,26630,26954,27254,27740,27839,27868,28079,28121,28235,28604]))) (.node 37409 (.node 32390 (.leaf [29069,29090,29114,29234,29845,29924,30245,31379,31495,31796,31819,31993]) (.leaf [32390,32699,32780,32809,33734,34214,35750,35756,36185,36209,36911,36940])) (.node 39415 (.leaf [37409,37691,38069,38089,38144,38165,38174,38891,38969,38996,39155,39329]) (.leaf [39415,39494,39785,39830,39904,39959,40240,40331,40535,40640])))))

set_option maxRecDepth 100000 in
private def t25 : Tree :=
  (.node 18554 (.node 11129 (.leaf [2450,3029,5174,5564,6245,6659,6746,7895,8369,8894,9545,9875]) (.leaf [11129,11615,12320,12659,13346,13814,14744,14831,15629,15650,16739,17885])) (.node 26630 (.leaf [18554,21809,22004,22019,22250,22751,24569,25556,26021,26129,26384,26594]) (.node 32414 (.leaf [26630,26960,29420,29654,29774,30224,30314,30590,30836,31655,31820,31961]) (.leaf [32414,33359,33644,35195,35705,37274,37925,38096]))))

set_option maxRecDepth 100000 in
private def t26 : Tree :=
  (.node 22709 (.node 11975 (.node 5849 (.node 4094 (.node 3029 (.node 2594 (.leaf [2339,2384,2414,2426,2429,2459,2474,2504,2519,2549,2576,2579]) (.leaf [2594,2665,2669,2684,2699,2714,2750,2774,2845,2846,2959,3020])) (.node 3506 (.leaf [3029,3044,3086,3089,3095,3104,3131,3329,3335,3374,3395,3494]) (.leaf [3506,3565,3581,3629,3733,3779,3869,3911,3944,4019,4064,4079]))) (.node 4844 (.node 4496 (.leaf [4094,4100,4109,4115,4184,4190,4219,4244,4259,4286,4484,4495]) (.leaf [4496,4499,4514,4529,4574,4640,4649,4664,4679,4724,4745,4835])) (.node 5189 (.leaf [4844,4850,4886,4919,4934,4940,4979,5009,5069,5075,5159,5174]) (.leaf [5189,5219,5234,5279,5479,5510,5579,5594,5600,5714,5744,5759])))) (.node 8159 (.node 6989 (.node 6674 (.leaf [5849,5876,5999,6059,6095,6104,6179,6329,6404,6629,6640,6641]) (.leaf [6674,6694,6704,6710,6719,6791,6806,6824,6865,6914,6959,6965])) (.node 7409 (.leaf [6989,7004,7079,7094,7154,7159,7160,7250,7304,7319,7334,7385]) (.leaf [7409,7619,7625,7649,7661,7685,7694,7709,7739,7745,7889,8129]))) (.node 9839 (.node 8444 (.leaf [8159,8189,8204,8210,8216,8219,8324,8351,8354,8366,8369,8399]) (.leaf [8444,8450,8489,8519,8534,8561,9004,9044,9056,9059,9449,9779])) (.node 11009 (.leaf [9839,10004,10034,10064,10214,10229,10361,10424,10460,10721,10955,10990]) (.node 11480 (.leaf [11009,11024,11039,11051,11159,11180,11201,11216,11240,11294,11339,11369]) (.leaf [11480,11489,11495,11519,11540,11594,11606,11609,11645,11651,11920,11930])))))) (.node 16334 (.node 13570 (.node 12809 (.node 12311 (.leaf [11975,11983,11999,12014,12026,12041,12074,12164,12206,12209,12236,12284]) (.leaf [12311,12404,12410,12500,12524,12530,12584,12605,12614,12659,12689,12704])) (.node 13271 (.leaf [12809,12824,13064,13094,13136,13139,13154,13175,13184,13199,13229,13259]) (.leaf [13271,13274,13334,13349,13385,13424,13481,13484,13490,13514,13526,13529]))) (.node 14749 (.node 14159 (.leaf [13570,13574,13580,13600,13649,13724,13739,13769,13844,14051,14054,14084]) (.leaf [14159,14174,14249,14264,14324,14459,14486,14576,14654,14669,14726,14729])) (.node 15290 (.leaf [14749,14804,14810,14819,14834,14849,14876,14879,14954,14999,15209,15239]) (.node 15659 (.leaf [15290,15299,15374,15386,15404,15419,15464,15479,15539,15554,15569,15581]) (.leaf [15659,15779,15869,15943,15959,15974,15995,16229,16240,16289,16304,16319]))))) (.node 17921 (.node 17144 (.node 16735 (.leaf [16334,16379,16409,16436,16439,16484,16535,16619,16646,16661,16694,16709]) (.leaf [16735,16739,16799,16814,16931,16964,16979,17035,17039,17054,17069,17105])) (.node 17654 (.leaf [17144,17399,17429,17444,17456,17459,17549,17564,17594,17615,17636,17639]) (.leaf [17654,17681,17684,17695,17699,17729,17759,17789,17804,17819,17849,17855]))) (.node 19004 (.node 18584 (.leaf [17921,17924,18059,18089,18344,18374,18410,18419,18434,18464,18479,18524]) (.leaf [18584,18611,18629,18686,18704,18779,18839,18869,18914,18920,18929,18944])) (.node 21719 (.leaf [19004,19079,19094,19109,19136,19169,19181,19240,19244,19259,21644,21689]) (.node 22019 (.leaf [21719,21740,21749,21764,21809,21824,21839,21854,21884,21899,21914,21944]) (.leaf [22019,22049,22055,22079,22094,22229,22235,22379,22394,22634,22640,22664]))))))) (.node 31616 (.node 27160 (.node 25241 (.node 23945 (.node 23294 (.leaf [22709,22739,22799,22826,22829,22904,22975,23096,23174,23204,23234,23249]) (.leaf [23294,23309,23324,23339,23366,23429,23459,23531,23555,23579,23876,23914])) (.node 24523 (.leaf [23945,23999,24029,24041,24194,24224,24236,24314,24329,24419,24460,24464]) (.leaf [24523,24806,24815,24824,24850,24884,24899,25016,25076,25121,25151,25184]))) (.node 26201 (.node 25934 (.leaf [25241,25319,25339,25379,25391,25394,25409,25451,25529,25550,25610,25730]) (.leaf [25934,25955,25964,25970,25979,26060,26069,26126,26144,26173,26174,26189])) (.node 26669 (.leaf [26201,26255,26264,26309,26384,26519,26534,26540,26555,26624,26639,26660]) (.leaf [26669,26714,26729,26924,26930,26969,27005,27011,27014,27044,27101,27119])))) (.node 29069 (.node 28199 (.node 27599 (.leaf [27160,27164,27329,27359,27416,27419,27434,27491,27493,27509,27539,27575]) (.leaf [27599,27629,27674,27704,27760,27794,27854,27881,28124,28154,28169,28184])) (.node 28544 (.leaf [28199,28214,28250,28334,28349,28399,28409,28424,28439,28454,28511,28514]) (.leaf [28544,28574,28640,28649,28664,28694,28739,28769,28814,28844,28859,28865]))) (.node 29999 (.node 29486 (.leaf [29069,29096,29104,29105,29114,29159,29165,29174,29204,29308,29330,29339]) (.leaf [29486,29609,29636,29639,29669,29675,29729,29759,29834,29849,29924,29960])) (.node 30665 (.leaf [29999,30260,30269,30314,30329,30344,30400,30419,30461,30494,30554,30659]) (.node 31226 (.leaf [30665,30674,30764,30824,30845,30851,30884,30959,30974,30980,31019,31214]) (.leaf [31226,31244,31289,31304,31319,31334,31349,31409,31421,31454,31571,31609])))))) (.node 35840 (.node 33464 (.node 32501 (.node 31979 (.leaf [31616,31649,31700,31709,31724,31739,31784,31829,31841,31889,31919,31964]) (.leaf [31979,31994,32006,32084,32126,32135,32144,32399,32411,32414,32459,32474])) (.node 32861 (.leaf [32501,32534,32579,32609,32624,32639,32669,32720,32729,32741,32744,32789]) (.leaf [32861,32879,32969,32984,33059,33074,33104,33119,33149,33350,33389,33449]))) (.node 34709 (.node 34094 (.leaf [33464,33470,33554,33599,33644,33704,33755,33854,33920,33959,34049,34064]) (.leaf [34094,34115,34151,34226,34274,34289,34304,34310,34315,34514,34559,34634])) (.node 34979 (.leaf [34709,34769,34781,34784,34814,34844,34874,34889,34910,34934,34949,34964]) (.node 35294 (.leaf [34979,35000,35024,35054,35081,35099,35105,35129,35204,35219,35249,35264]) (.leaf [35294,35300,35504,35519,35600,35624,35684,35734,35759,35789,35795,35801]))))) (.node 37760 (.node 36824 (.node 36269 (.leaf [35840,35909,35999,36080,36086,36104,36110,36164,36170,36209,36238,36239]) (.leaf [36269,36290,36350,36419,36449,36659,36689,36704,36731,36749,36779,36794])) (.node 37219 (.leaf [36824,36836,36839,36854,36869,36914,36929,36959,37004,37034,37064,37169]) (.leaf [37219,37259,37334,37391,37409,37424,37439,37454,37649,37664,37679,37754]))) (.node 38834 (.node 38159 (.leaf [37760,37769,37784,37811,37829,37844,37856,37859,37889,37904,37910,37994]) (.leaf [38159,38174,38189,38219,38270,38324,38330,38429,38489,38504,38519,38795])) (.node 39149 (.leaf [38834,38849,38870,38879,38906,38909,38924,38936,39035,39044,39089,39146]) (.node 39839 (.leaf [39149,39161,39170,39209,39224,39254,39410,39475,39476,39560,39569,39809]) (.leaf [39839,39899,40124,40226,40331,40526,40529,40535,40616,40660]))))))))

set_option maxRecDepth 100000 in
private def t27 : Tree :=
  (.node 23390 (.node 14786 (.leaf [3404,4969,5744,6701,7880,8413,9940,11180,12515,13060,13184,14593]) (.leaf [14786,14825,15410,16594,16970,17149,17774,18344,18419,19085,23249,23329])) (.node 33146 (.leaf [23390,24521,25046,25405,26690,28109,28514,29666,30725,30760,30989,31919]) (.leaf [33146,33956,34799,35264,36839,36854,36988,37694,38186])))

set_option maxRecDepth 100000 in
private def t28 : Tree :=
  (.node 23159 (.node 11609 (.node 6299 (.node 3604 (.node 2999 (.leaf [2369,2381,2449,2504,2531,2594,2620,2660,2699,2785,2855,2864]) (.leaf [2999,3026,3041,3044,3080,3089,3115,3326,3329,3515,3524,3539])) (.node 4484 (.leaf [3604,3695,3778,3824,3854,3860,3914,3943,4010,4154,4199,4235]) (.node 5231 (.leaf [4484,4571,4594,4649,4814,4844,4904,4933,5006,5021,5060,5189]) (.leaf [5231,5234,5495,5519,5675,5729,5849,5969,6134,6164,6224,6253])))) (.node 7949 (.node 7049 (.leaf [6299,6326,6329,6415,6656,6659,6794,6815,6824,6875,6950,6956]) (.leaf [7049,7214,7234,7319,7334,7655,7709,7805,7829,7865,7874,7903])) (.node 9191 (.leaf [7949,8036,8105,8201,8279,8309,8321,8324,8360,8864,8984,9146]) (.node 10445 (.leaf [9191,9311,9479,9515,9761,9800,9806,9883,9971,10094,10139,10181]) (.leaf [10445,10543,10670,11000,11035,11165,11171,11203,11279,11459,11576,11600]))))) (.node 16280 (.node 13559 (.node 12614 (.leaf [11609,11695,11939,11954,11999,12071,12104,12281,12434,12449,12494,12569]) (.leaf [12614,12764,12824,13064,13145,13256,13259,13394,13439,13475,13484,13556])) (.node 14414 (.leaf [13559,13589,13760,13843,14054,14084,14090,14144,14219,14249,14300,14405]) (.node 15629 (.leaf [14414,14429,14579,14585,14711,14735,14759,14804,14900,14995,15328,15419]) (.leaf [15629,15704,15749,15791,15869,15899,15911,15956,15959,16199,16226,16244])))) (.node 18869 (.node 17060 (.leaf [16280,16318,16355,16364,16445,16520,16694,16724,16736,16775,16940,16949]) (.node 17894 (.leaf [17060,17140,17351,17354,17375,17444,17519,17549,17555,17609,17726,17794]) (.leaf [17894,17936,18044,18095,18104,18133,18374,18425,18434,18590,18716,18719]))) (.node 21754 (.leaf [18869,18881,18920,18949,18955,19049,19196,21644,21665,21671,21674,21680]) (.node 22325 (.leaf [21754,21830,21839,21899,21919,21928,21974,22010,22064,22093,22229,22304]) (.leaf [22325,22334,22625,22664,22676,22790,22880,22889,22964,22985,23000,23080])))))) (.node 32576 (.node 27344 (.node 25025 (.node 23999 (.leaf [23159,23171,23216,23239,23245,23450,23459,23540,23810,23816,23870,23990]) (.leaf [23999,24044,24161,24200,24305,24374,24400,24491,24530,24869,24898,24980])) (.node 25979 (.leaf [25025,25060,25304,25355,25460,25520,25529,25549,25555,25694,25723,25964]) (.node 26636 (.leaf [25979,26024,26186,26264,26294,26354,26420,26429,26474,26519,26615,26624]) (.leaf [26636,26684,26713,26915,26924,26945,26960,27034,27089,27110,27208,27341])))) (.node 29810 (.node 28289 (.leaf [27344,27419,27509,27584,27614,27700,27785,28160,28198,28244,28274,28280]) (.node 29090 (.leaf [28289,28409,28439,28451,28604,28616,28655,28664,28760,28829,29060,29069]) (.leaf [29090,29099,29114,29255,29324,29429,29489,29515,29585,29651,29680,29729]))) (.node 30761 (.leaf [29810,29885,30004,30254,30305,30340,30389,30431,30554,30575,30635,30740]) (.node 31874 (.leaf [30761,30809,30838,31214,31244,31324,31409,31631,31654,31730,31739,31754]) (.leaf [31874,31895,31955,32036,32120,32149,32369,32399,32414,32534,32555,32564]))))) (.node 36934 (.node 34303 (.node 33554 (.leaf [32576,32615,32650,32885,32894,32906,33026,33029,33065,33139,33380,33475]) (.leaf [33554,33614,33640,33725,33845,33896,33899,33973,34049,34055,34129,34181])) (.node 35293 (.leaf [34303,34556,34835,34844,34865,34871,34880,35030,35054,35210,35219,35261]) (.node 36044 (.leaf [35293,35585,35591,35660,35690,35696,35699,35750,35756,35915,35950,35999]) (.leaf [36044,36164,36254,36280,36320,36350,36445,36650,36746,36845,36866,36914])))) (.node 39344 (.node 37640 (.leaf [36934,37010,37019,37034,37076,37190,37310,37316,37340,37349,37364,37435]) (.node 38849 (.leaf [37640,37765,37904,38135,38144,38165,38180,38254,38351,38354,38399,38834]) (.leaf [38849,38885,38894,38969,39170,39179,39215,39224,39253,39290,39296,39341]))) (.node 40075 (.leaf [39344,39389,39415,39464,39485,39494,39836,39839,39989,40004,40040,40049]) (.node 40570 (.leaf [40075,40078,40151,40169,40289,40310,40319,40334,40379,40454,40484,40544]) (.leaf [40570,40619,40649,40738])))))))

set_option maxRecDepth 100000 in
private def t29 : Tree :=
  (.node 19120 (.node 8474 (.node 4514 (.leaf [2455,2534,2660,2785,2950,3610,3769,3821,3940,4079,4105,4154]) (.node 6913 (.leaf [4514,4594,5095,5141,5263,5684,5969,6014,6050,6085,6125,6250]) (.leaf [6913,7075,7240,7310,7379,7619,7646,7735,8065,8159,8389,8395]))) (.node 14309 (.node 11365 (.leaf [8474,8560,8890,9385,9550,9883,10045,10139,10210,10375,10540,11339]) (.leaf [11365,11524,11689,12104,12116,12190,12431,12520,12685,13229,13669,14084])) (.node 16474 (.leaf [14309,14494,14500,14665,14830,14879,14969,15299,15319,15404,15985,15988]) (.leaf [16474,16685,17114,17140,17384,17800,18005,18059,18460,18949,18955,19094])))) (.node 30914 (.node 24235 (.leaf [19120,19123,19259,21760,22255,22420,22750,23080,23219,23245,23384,23410]) (.node 27449 (.leaf [24235,24374,24400,24824,24895,25295,25555,26264,26710,27089,27199,27205]) (.leaf [27449,27629,27779,27868,28160,28334,28409,28769,29924,29939,30340,30664]))) (.node 37079 (.node 34229 (.leaf [30914,31330,31333,31660,31828,31904,31990,32650,32744,33119,34019,34184]) (.leaf [34229,34303,34679,34886,35128,35174,35284,35549,35699,36445,36740,36775])) (.node 38849 (.leaf [37079,37105,37270,37435,37730,37765,37930,38095,38144,38260,38519,38590]) (.leaf [38849,38920,39244,40075,40240,40570,40619,40649,40709])))))

set_option maxRecDepth 100000 in
private def t30 : Tree :=
  (.node 40451 (.leaf [4034,11495,13760,17045,17675,25151,29846,31304,34271,34874,36659,37676]) (.leaf [40451]))

set_option maxRecDepth 100000 in
private def t31 : Tree :=
  (.node 19139 (.node 10385 (.node 6695 (.node 4826 (.node 2801 (.leaf [2429,2435,2444,2474,2549,2578,2615,2735,2740,2759,2789,2795]) (.node 3896 (.leaf [2801,2804,2846,2906,2936,2960,3044,3329,3359,3434,3500,3794]) (.leaf [3896,3898,3995,4010,4025,4100,4124,4151,4289,4475,4601,4604]))) (.node 5549 (.leaf [4826,4859,4904,4925,4940,4949,4985,5000,5045,5234,5264,5504]) (.node 6170 (.leaf [5549,5609,5729,5741,5750,5870,5909,6014,6080,6100,6104,6164]) (.leaf [6170,6176,6179,6215,6245,6251,6266,6269,6310,6620,6659,6665])))) (.node 8249 (.node 7034 (.leaf [6695,6716,6719,6746,6764,6824,6869,6884,6950,6959,7004,7025]) (.node 7754 (.leaf [7034,7085,7094,7190,7220,7391,7409,7619,7631,7655,7700,7724]) (.leaf [7754,7775,7795,7820,7985,8075,8081,8135,8180,8185,8216,8231]))) (.node 8945 (.leaf [8249,8276,8285,8300,8353,8390,8399,8405,8579,8780,8795,8816]) (.node 9800 (.leaf [8945,9224,9275,9350,9371,9389,9395,9404,9539,9566,9569,9770]) (.leaf [9800,9809,9835,9920,9944,9950,10003,10010,10166,10271,10330,10355]))))) (.node 14684 (.node 12560 (.node 11099 (.leaf [10385,10391,10393,10430,10544,10580,10586,10603,10663,10949,11024,11030]) (.node 11990 (.leaf [11099,11150,11174,11219,11249,11354,11450,11459,11675,11900,11954,11983]) (.leaf [11990,12005,12044,12080,12110,12194,12209,12446,12494,12506,12530,12539]))) (.node 13295 (.leaf [12560,12614,12635,12674,12745,12805,13135,13154,13166,13175,13181,13196]) (.node 14090 (.leaf [13295,13319,13364,13385,13424,13435,13469,13529,13595,13670,13676,13789]) (.leaf [14090,14156,14165,14219,14285,14294,14324,14455,14501,14615,14621,14675])))) (.node 16490 (.node 15284 (.leaf [14684,14735,14780,14816,14834,14840,14906,14945,14969,15014,15206,15230]) (.node 15821 (.leaf [15284,15344,15404,15416,15449,15470,15509,15545,15575,15584,15613,15629]) (.leaf [15821,15914,15950,15959,16190,16229,16264,16319,16331,16355,16430,16435]))) (.node 16940 (.leaf [16490,16499,16520,16600,16601,16760,16768,16775,16796,16799,16826,16895]) (.node 17840 (.leaf [16940,16964,17030,17159,17435,17489,17684,17696,17705,17729,17750,17819]) (.leaf [17840,18014,18050,18335,18350,18530,18845,18875,18971,19031,19124,19135])))))) (.node 29501 (.node 25183 (.node 22745 (.node 21821 (.leaf [19139,19205,19240,19250,19289,19300,21674,21710,21734,21746,21764,21779]) (.node 22241 (.leaf [21821,21839,21854,21974,21980,22004,22076,22079,22094,22106,22109,22211]) (.leaf [22241,22259,22265,22304,22340,22348,22385,22394,22430,22439,22625,22730]))) (.node 23900 (.leaf [22745,22976,23000,23099,23159,23171,23200,23240,23330,23384,23429,23834]) (.node 24395 (.leaf [23900,23915,24074,24080,24089,24119,24194,24209,24221,24320,24380,24389]) (.leaf [24395,24419,24461,24494,24584,24854,24989,25010,25055,25070,25076,25079])))) (.node 27350 (.node 26039 (.leaf [25183,25265,25271,25349,25505,25520,25565,25610,25640,25925,25934,25961]) (.node 26585 (.leaf [26039,26045,26069,26204,26219,26375,26390,26465,26470,26500,26540,26546]) (.leaf [26585,26639,26665,26669,26705,26945,26954,27059,27110,27125,27260,27275]))) (.node 27740 (.leaf [27350,27356,27425,27455,27524,27539,27575,27598,27620,27629,27680,27719]) (.node 28751 (.leaf [27740,27779,27884,28145,28150,28169,28214,28340,28454,28589,28648,28730]) (.leaf [28751,28784,28874,29084,29143,29150,29159,29204,29240,29248,29366,29398]))))) (.node 34139 (.node 31805 (.node 30299 (.leaf [29501,29516,29576,29630,29669,29795,29855,29939,30029,30224,30269,30290]) (.node 30854 (.leaf [30299,30335,30344,30350,30359,30419,30521,30524,30650,30659,30665,30785]) (.leaf [30854,30914,30958,31019,31214,31228,31280,31304,31424,31475,31490,31558]))) (.node 32624 (.leaf [31805,31835,31874,31901,31945,31955,31985,32036,32113,32444,32465,32540]) (.node 33404 (.leaf [32624,32639,32699,32714,32780,32834,32861,32960,32975,32999,33119,33164]) (.leaf [33404,33479,33485,33515,33536,33560,33599,33896,33971,34010,34064,34115])))) (.node 37235 (.node 35504 (.leaf [34139,34184,34319,34559,34634,34640,34679,34745,34814,34874,34940,35165]) (.node 36245 (.leaf [35504,35516,35630,35639,35765,35804,35915,35990,36005,36013,36020,36089]) (.leaf [36245,36290,36341,36416,36461,36659,36680,36740,36889,36995,37055,37124]))) (.node 39269 (.node 38540 (.leaf [37235,37430,37720,37784,37888,38090,38105,38255,38279,38339,38495,38516]) (.leaf [38540,38579,38600,38819,38831,38840,38870,38939,38975,39134,39146,39148])) (.node 40355 (.leaf [39269,39305,39401,39485,39860,39920,39971,40040,40046,40070,40280,40310]) (.leaf [40355,40520,40550,40625,40745,40751])))))))

set_option maxRecDepth 100000 in
private def t32 : Tree :=
  (.node 22925 (.node 6764 (.leaf [2474,2630,2804,3464,3791,3959,4124,4289,5111,5774,6095,6104]) (.node 14840 (.leaf [6764,6929,7094,7421,7754,8249,8579,11045,11549,12206,12209,13199]) (.leaf [14840,15014,15344,15509,16004,16334,16499,16655,17159,17819,18479,19304]))) (.node 34649 (.node 29690 (.leaf [22925,23264,23429,24251,24419,25070,25244,27059,27719,27884,28214,28544]) (.leaf [29690,30029,30689,31019,32009,32174,32669,32834,32999,33164,34310,34319])) (.node 39599 (.leaf [34649,34814,35309,36464,36950,36959,37115,37784,38609,38939,39104,39269]) (.leaf [39599,39929,40094,40424,40589]))))

set_option maxRecDepth 100000 in
private def t33 : Tree :=
  (.node 19120 (.node 12434 (.leaf [4105,4933,5254,5999,6134,6250,7160,8395,9956,10540,12164,12193]) (.leaf [12434,12514,12685,13174,14420,14830,14998,16975,17549,18095,18551,18949])) (.node 27700 (.leaf [19120,23294,23410,23495,23908,24229,24329,25265,25555,26135,26209,27373]) (.node 40310 (.leaf [27700,29069,29645,30838,31990,33065,35284,36280,37409,38351,40069,40243]) (.leaf [40310,40570]))))

set_option maxRecDepth 100000 in
private def t34 : Tree :=
  (.node 26630 (.node 12446 (.node 6035 (.leaf [2456,2474,2765,2996,3356,3596,4166,4190,4556,4670,5480,5666]) (.node 9499 (.leaf [6035,6215,6290,6386,6395,7094,7691,8185,8360,8540,8561,8861]) (.leaf [9499,9838,10346,10495,10496,10535,11158,11330,11525,11666,11690,12086]))) (.node 17705 (.node 14849 (.leaf [12446,12761,12799,12806,13241,13505,14119,14486,14615,14651,14735,14831]) (.leaf [14849,14891,14950,15890,15935,16334,16685,17090,17096,17105,17590,17696])) (.node 23120 (.leaf [17705,17780,18056,18356,19010,19070,19280,22378,22421,22841,22976,23029]) (.leaf [23120,23291,23480,23876,24545,24821,25211,25339,25460,25541,26336,26540])))) (.node 34106 (.node 28181 (.leaf [26630,26666,26690,26729,26921,26990,27026,27131,27446,27695,27815,28145]) (.node 31886 (.leaf [28181,28325,28475,29140,29171,29246,29699,29794,30425,30454,30785,31790]) (.leaf [31886,32434,32465,32630,32669,32810,33485,33551,33860,33935,34010,34031]))) (.node 39455 (.node 37316 (.leaf [34106,34196,34226,35180,35240,35786,35870,36200,36260,36281,36326,36701]) (.leaf [37316,37324,37355,37721,37736,38180,38300,38383,38576,38801,38876,39170])) (.node 40550 (.leaf [39455,39575,39911,39965,40030,40031,40046,40301,40310,40385,40481,40520]) (.leaf [40550,40556])))))

set_option maxRecDepth 100000 in
private def t35 : Tree :=
  (.node 27884 (.leaf [4289,6434,8579,12869,14675,15014,17159,18635,19304,22760,23594,27050]) (.leaf [27884,28865,30029,32000,32174,34319,36464,36785,38609]))

set_option maxRecDepth 100000 in
private def t36 : Tree :=
  (.node 24890 (.node 13799 (.node 7004 (.node 3599 (.leaf [2429,2471,2504,2516,2774,2804,2939,3089,3095,3101,3319,3538]) (.node 6040 (.leaf [3599,3611,3865,3929,4033,4739,4849,4945,5135,5189,5609,5680]) (.leaf [6040,6089,6104,6364,6629,6659,6674,6704,6719,6734,6749,6970]))) (.node 10225 (.node 8410 (.leaf [7004,7319,7370,7624,7694,7754,7774,7859,8125,8240,8320,8324]) (.leaf [8410,8815,8905,8981,9041,9110,9148,9455,9500,9839,9869,9995])) (.node 13064 (.leaf [10225,10364,10420,10964,11015,11024,11039,11155,11219,11624,12179,12689]) (.leaf [13064,13094,13243,13319,13424,13664,13715,13724,13736,13739,13769,13796])))) (.node 17564 (.node 15539 (.leaf [13799,13820,13829,13844,13855,14231,14353,14710,14759,14825,14990,15509]) (.node 15980 (.leaf [15539,15554,15569,15584,15604,15614,15629,15644,15659,15719,15770,15775]) (.leaf [15980,16199,16265,16319,16496,16640,16814,16930,16949,17105,17420,17465]))) (.node 22664 (.node 18914 (.leaf [17564,17819,17846,18058,18344,18374,18380,18389,18434,18580,18685,18854]) (.leaf [18914,18929,18944,19124,19135,19205,21899,21941,22079,22109,22145,22270])) (.node 23335 (.leaf [22664,23129,23141,23144,23159,23174,23204,23219,23234,23249,23290,23308]) (.leaf [23335,23339,23429,23870,24191,24224,24239,24253,24359,24485,24584,24860]))))) (.node 33449 (.node 28439 (.node 26165 (.leaf [24890,24913,25235,25274,25379,25559,25570,25925,25934,25945,26114,26144]) (.node 27209 (.leaf [26165,26174,26189,26195,26204,26219,26465,26471,26684,26954,27041,27185]) (.leaf [27209,27449,27485,27595,27719,27746,27754,27821,27851,28184,28214,28409]))) (.node 31340 (.node 29849 (.leaf [28439,28499,28784,28805,29159,29474,29666,29744,29759,29804,29810,29834]) (.leaf [29849,29996,30344,30359,30554,30568,30620,30974,30995,31019,31244,31249])) (.node 31979 (.leaf [31340,31379,31579,31799,31820,31874,31904,31915,31919,31940,31949,31964]) (.leaf [31979,31994,32564,32639,32699,32735,33050,33164,33374,33389,33404,33434])))) (.node 38155 (.node 36011 (.node 34814 (.leaf [33449,33464,33479,33605,33701,33899,34019,34198,34226,34280,34295,34709]) (.leaf [34814,34844,35024,35174,35186,35204,35219,35264,35279,35294,35495,35930])) (.node 37091 (.leaf [36011,36194,36230,36269,36790,36824,36854,36869,36890,36914,36944,37001]) (.leaf [37091,37319,37355,37439,37649,37685,37784,37828,37829,37859,37889,38050]))) (.node 39865 (.node 39200 (.leaf [38155,38249,38305,38320,38350,38375,38440,38585,38846,38849,38969,38999]) (.leaf [39200,39215,39254,39374,39410,39470,39478,39494,39554,39794,39806,39836])) (.node 40550 (.leaf [39865,39899,40064,40120,40220,40226,40334,40361,40409,40465,40499,40544]) (.leaf [40550]))))))

set_option maxRecDepth 100000 in
private def t37 : Tree :=
  (.node 24581 (.node 11015 (.leaf [2420,3104,3950,4004,4559,4880,5270,6710,7916,8135,8354,10061]) (.node 16685 (.leaf [11015,11045,11210,11264,11921,12701,13100,13196,13490,14714,15880,16451]) (.leaf [16685,16775,16985,17774,17789,18455,18599,21710,22766,22841,23369,23810]))) (.node 33551 (.leaf [24581,24941,25400,26045,28109,28199,29141,29594,30680,30989,31790,32360]) (.node 39134 (.leaf [33551,33566,33986,34799,35245,35786,36926,37199,37694,38180,39059,39086]) (.leaf [39134,39509,39824,39830,40135,40574]))))

set_option maxRecDepth 100000 in
private def t38 : Tree :=
  (.node 28361 (.node 9386 (.leaf [2990,3359,3851,4181,4604,6419,6659,6719,6884,8306,8444,8480]) (.node 17141 (.leaf [9386,13109,13229,14090,14336,14924,14999,15584,15629,15914,17024,17054]) (.leaf [17141,18710,18869,19025,19094,23504,24980,26219,27116,27455,27794,27839]))) (.node 34274 (.leaf [28361,28529,28769,29729,30971,31664,31961,32129,33404,33845,34139,34214]) (.node 39914 (.leaf [34274,34700,35054,35195,36281,36359,37355,37904,38231,38474,38894,39179]) (.leaf [39914,40406,40490,40619,40649,40664,40709]))))

set_option maxRecDepth 100000 in
private def t39 : Tree :=
  (.node 16813 (.node 6671 (.leaf [2455,2785,2950,2953,3610,3914,3989,4933,5260,5891,6415,6418]) (.node 10375 (.leaf [6671,6745,7399,7735,7829,8065,8144,8233,8360,9385,9550,9920]) (.leaf [10375,12349,12355,13180,13669,14735,14995,15209,15655,15890,16190,16736]))) (.node 29518 (.node 23080 (.leaf [16813,17606,17800,17965,18014,18460,19288,21763,22019,22160,22249,22820]) (.leaf [23080,23245,23575,24070,24568,25390,26539,26591,27014,27040,27043,29090])) (.node 37273 (.leaf [29518,29975,30314,30835,31489,32561,32690,32729,33964,35785,35999,36769]) (.leaf [37273,38584,38960,39088,39250,39491,39904,40075,40405,40655]))))

set_option maxRecDepth 100000 in
private def t40 : Tree :=
  (.node 26399 (.node 13850 (.leaf [2474,2804,3959,4940,5276,5279,7094,7754,7919,9890,12041,12704]) (.leaf [13850,14684,14849,15341,15509,15665,16334,17984,18644,19136,21935,21944])) (.node 33164 (.leaf [26399,26561,26729,27380,27719,28865,29360,29369,29699,31349,32504,32669]) (.leaf [33164,33650,34979,35969,36125,36794,37289,38930,39266,39425])))

set_option maxRecDepth 100000 in
private def t41 : Tree :=
  (.node 13754 (.node 9799 (.leaf [3104,3334,4489,4904,5480,5705,7895,7955,8354,8789,8945,9178]) (.leaf [9799,9934,11149,11360,11954,12305,12409,12535,12724,13130,13399,13633])) (.node 26435 (.leaf [13754,15806,16709,17884,18884,21674,22108,22378,24325,24881,25678,26099]) (.node 32443 (.leaf [26435,26960,27328,27371,28421,29635,29819,30220,30349,30889,30890,31453]) (.leaf [32443,32875,32900,34025,34648,35114,35188,35600,35945,37934,40423]))))

set_option maxRecDepth 100000 in
private def t42 : Tree :=
  (.node 23294 (.node 12326 (.node 7001 (.node 4694 (.node 2669 (.leaf [2330,2339,2369,2381,2384,2420,2429,2455,2504,2534,2549,2585]) (.node 3419 (.leaf [2669,2696,2759,2825,2999,3029,3041,3044,3115,3329,3356,3410]) (.leaf [3419,3494,3524,3686,3749,3824,3989,4034,4244,4514,4649,4679]))) (.node 5510 (.leaf [4694,4739,4768,4814,4859,5000,5069,5095,5135,5144,5174,5504]) (.node 6134 (.leaf [5510,5630,5639,5660,5666,5684,5729,5804,5831,5969,5999,6014]) (.leaf [6134,6176,6179,6250,6299,6629,6656,6659,6794,6824,6986,6989])))) (.node 9809 (.node 7640 (.leaf [7001,7004,7075,7124,7154,7214,7289,7310,7319,7331,7379,7619]) (.node 8279 (.leaf [7640,7649,7664,7700,7735,7814,7949,7976,8105,8114,8195,8270]) (.leaf [8279,8300,8309,8369,8395,8444,8489,8795,8981,9149,9314,9553]))) (.node 10910 (.leaf [9809,9974,10124,10130,10139,10184,10304,10340,10346,10349,10454,10634]) (.node 11579 (.leaf [10910,10916,10949,10961,11174,11270,11339,11414,11441,11444,11459,11501]) (.leaf [11579,11609,11624,11660,11669,11909,11939,12028,12074,12104,12164,12284]))))) (.node 16813 (.node 14909 (.node 13229 (.leaf [12326,12434,12569,12596,12599,12734,12764,13064,13094,13151,13154,13226]) (.node 14144 (.leaf [13229,13316,13319,13339,13385,13424,13724,13769,13805,13814,14099,14135]) (.leaf [14144,14264,14309,14420,14471,14579,14705,14714,14795,14804,14879,14906]))) (.node 15629 (.leaf [14909,15239,15299,15325,15404,15461,15464,15484,15493,15536,15539,15569]) (.node 16385 (.leaf [15629,15725,15794,15820,15869,15899,15959,16199,16220,16235,16280,16289]) (.leaf [16385,16391,16406,16445,16480,16559,16574,16721,16724,16739,16781,16784])))) (.node 18830 (.node 17546 (.leaf [16813,16850,16889,16904,16946,16949,17054,17105,17140,17354,17384,17519]) (.node 17930 (.leaf [17546,17564,17684,17705,17714,17729,17771,17774,17800,17840,17891,17894]) (.leaf [17930,18041,18056,18130,18380,18434,18454,18551,18599,18625,18671,18793]))) (.node 22249 (.node 19259 (.leaf [18830,18839,18860,18929,19001,19025,19034,19094,19166,19196,19214,19250]) (.leaf [19259,19279,21734,21809,21851,21854,21974,22019,22130,22184,22226,22229])) (.node 22829 (.leaf [22249,22349,22385,22394,22420,22634,22655,22661,22664,22679,22724,22796]) (.leaf [22829,22844,22886,22964,22991,23009,23120,23150,23159,23171,23174,23219])))))) (.node 32075 (.node 28244 (.node 25964 (.node 24314 (.leaf [23294,23339,23384,23504,23575,23834,23879,23990,24070,24146,24209,24284]) (.node 25364 (.leaf [24314,24329,24374,24449,24494,24824,24860,24866,24895,25034,25139,25199]) (.leaf [25364,25390,25460,25469,25481,25484,25529,25604,25634,25694,25925,25934]))) (.node 26539 (.leaf [25964,26024,26129,26144,26180,26189,26215,26261,26294,26354,26450,26456]) (.node 27509 (.leaf [26539,26624,26945,26954,26966,27086,27119,27281,27341,27364,27449,27464]) (.leaf [27509,27584,27629,27740,27749,28079,28100,28109,28121,28169,28189,28235])))) (.node 30386 (.node 29060 (.leaf [28244,28286,28289,28325,28360,28439,28445,28454,28490,28739,28769,28784]) (.node 29759 (.leaf [29060,29090,29105,29159,29234,29315,29324,29435,29561,29594,29609,29645]) (.leaf [29759,29771,29810,29885,29924,29930,29984,30221,30251,30269,30314,30340]))) (.node 30929 (.leaf [30386,30419,30434,30479,30545,30554,30584,30644,30710,30809,30838,30914]) (.node 31586 (.leaf [30929,30974,31003,31214,31295,31304,31330,31400,31406,31409,31469,31574]) (.leaf [31586,31631,31709,31730,31796,31799,31819,31874,31904,31916,31955,31964]))))) (.node 36041 (.node 33944 (.node 32699 (.leaf [32075,32129,32155,32369,32396,32399,32414,32534,32564,32579,32621,32690]) (.node 33359 (.leaf [32699,32780,32789,32815,32855,32885,32906,32980,33026,33074,33119,33145]) (.leaf [33359,33389,33404,33449,33515,33560,33569,33614,33734,33854,33881,33899]))) (.node 34709 (.leaf [33944,34019,34049,34064,34109,34226,34274,34514,34544,34601,34630,34679]) (.node 35255 (.leaf [34709,34769,34871,34874,34889,35009,35030,35045,35090,35174,35201,35204]) (.leaf [35255,35501,35504,35534,35594,35699,35714,35876,35950,35990,35999,36029])))) (.node 38189 (.node 36815 (.leaf [36041,36185,36191,36194,36254,36359,36365,36371,36445,36650,36659,36749]) (.node 37649 (.leaf [36815,36824,36869,36940,36989,37019,37199,37235,37270,37310,37319,37349]) (.leaf [37649,37670,37679,37694,37841,37859,37901,37924,38006,38015,38021,38144]))) (.node 39554 (.node 38891 (.leaf [38189,38234,38309,38345,38390,38428,38474,38519,38555,38795,38804,38849]) (.leaf [38891,38920,38996,38999,39059,39125,39134,39164,39250,39329,39485,39509])) (.node 40610 (.leaf [39554,39785,39794,39821,39824,39913,39959,39986,40280,40325,40499,40541]) (.leaf [40610,40646])))))))

set_option maxRecDepth 100000 in
private def t43 : Tree :=
  (.node 23375 (.node 12656 (.leaf [3086,4924,5095,5165,6011,7729,7738,8893,10204,11365,12404,12590]) (.leaf [12656,12688,14338,14665,16474,16813,17803,18830,21854,22724,23074,23156])) (.node 32456 (.leaf [23375,24895,24974,24980,25549,26465,26539,27205,30584,31304,31660,31865]) (.leaf [32456,34514,34633,34874,35293,36659,37841,39461])))

set_option maxRecDepth 100000 in
private def t44 : Tree :=
  (.node 16736 (.leaf [2585,3485,4835,7331,8360,9049,11996,14261,14795,14989,16364,16639]) (.node 32120 (.leaf [16736,19211,23501,24116,26300,26704,27500,27611,29606,29674,29750,29975]) (.leaf [32120,33020,35051,37895,39380,39409])))

set_option maxRecDepth 100000 in
private def t45 : Tree :=
  (.node 30584 (.leaf [3110,7310,8225,9224,12440,16946,17465,22130,22745,23834,23876,26285]) (.leaf [30584,34514,34595,35780,38420]))

set_option maxRecDepth 100000 in
private def t46 : Tree :=
  (.node 28214 (.leaf [3791,4940,6761,12041,12530,15500,17819,19130,23429,23591,25076,27716]) (.leaf [28214,31019,32165,33155,33161,34814,37784,38276]))

set_option maxRecDepth 100000 in
private def t47 : Tree :=
  (.node 18913 (.node 9400 (.node 4946 (.node 3625 (.leaf [2344,2369,2380,2504,2639,2675,2734,2870,3395,3431,3464,3506]) (.leaf [3625,3655,3890,3898,4025,4055,4244,4550,4580,4819,4844,4849])) (.node 6764 (.leaf [4946,4969,4975,4985,5090,5215,5480,5515,6134,6148,6344,6725]) (.node 7993 (.leaf [6764,6806,6929,7040,7049,7129,7319,7615,7625,7730,7960,7990]) (.leaf [7993,8083,8126,8285,8314,8410,8450,8489,8575,8905,9314,9343])))) (.node 13390 (.node 10919 (.leaf [9400,9439,9805,9854,9925,9934,10031,10265,10385,10420,10589,10664]) (.node 12739 (.leaf [10919,11030,11260,11261,11290,11614,11653,11945,11999,12434,12560,12643]) (.leaf [12739,12805,12854,12860,13100,13190,13229,13259,13295,13303,13331,13364]))) (.node 14719 (.leaf [13390,13469,13525,13664,13849,13859,14069,14293,14353,14354,14590,14593]) (.node 17098 (.leaf [14719,15250,15344,15545,15635,15674,15715,15739,15980,16004,16244,16949]) (.leaf [17098,17120,17144,17725,17750,17774,17786,17804,18125,18415,18475,18523]))))) (.node 30794 (.node 25709 (.node 22345 (.leaf [18913,18964,18974,19049,19094,19138,21644,21770,22091,22105,22135,22145]) (.node 23999 (.leaf [22345,22378,22736,22798,22979,23119,23125,23164,23335,23533,23549,23863]) (.leaf [23999,24124,24149,24221,24460,24580,24775,24949,25034,25190,25385,25444]))) (.node 27059 (.leaf [25709,26039,26173,26234,26339,26531,26599,26600,26699,26924,27035,27049]) (.node 28640 (.leaf [27059,27160,27209,27220,27433,27554,27883,28109,28124,28150,28190,28483]) (.leaf [28640,28648,28751,28769,28829,29084,29474,29660,29675,29864,30260,30665])))) (.node 36065 (.node 32834 (.leaf [30794,30899,31420,31550,31675,31679,31886,31948,32069,32374,32474,32654]) (.node 34619 (.leaf [32834,33364,33431,33494,33635,33695,33755,33763,33899,34121,34154,34289]) (.leaf [34619,34754,35140,35144,35240,35276,35606,35774,35789,35900,36004,36011]))) (.node 38053 (.leaf [36065,36070,36101,36133,36329,36340,36935,37100,37154,37661,37754,37949]) (.node 40619 (.leaf [38053,38149,38189,38264,38375,38411,38420,38980,39499,39799,40294,40465]) (.leaf [40619,40649,40664,40709]))))))

set_option maxRecDepth 100000 in
private def t48 : Tree :=
  (.node 21986 (.node 9404 (.node 6170 (.leaf [2474,2639,2683,2765,2905,2945,3590,4228,4595,4820,4880,5540]) (.leaf [6170,6269,6794,6860,6950,7055,7094,7424,7640,8015,8051,8855])) (.node 13730 (.leaf [9404,9995,10520,11096,11285,11510,11645,11980,12155,12539,13415,13694]) (.node 16700 (.leaf [13730,14066,14330,14339,14375,14390,15440,15695,15710,15899,16334,16640]) (.leaf [16700,16765,16994,17450,17489,17525,17795,17885,18530,18665,18905,19085])))) (.node 30830 (.node 25145 (.leaf [21986,22085,22160,22235,22439,22790,22865,23203,24028,24125,24193,25079]) (.node 27755 (.leaf [25145,25310,25475,26030,26330,26345,27125,27224,27245,27464,27590,27605]) (.leaf [27755,28145,28679,29534,29570,29795,29803,30215,30290,30524,30685,30821]))) (.node 34685 (.leaf [30830,32375,32383,32770,32975,33041,33455,33950,33989,34109,34520,34550]) (.node 37220 (.leaf [34685,35006,35090,35639,35740,35780,35846,36275,36680,36725,36730,37124]) (.leaf [37220,37445,37685,38060,39305,39535,39830,40198])))))

set_option maxRecDepth 100000 in
private def t49 : Tree :=
  (.leaf [2534,4555,7379,13634,16904,17585,24298,27194,29414,33974,36395,37331])

set_option maxRecDepth 100000 in
private def t50 : Tree :=
  (.node 19091 (.node 11990 (.node 5999 (.leaf [3365,3746,4070,4241,4481,4856,5225,5263,5471,5846,5914,5969]) (.leaf [5999,6380,6656,7820,7900,8156,8230,10616,11006,11029,11906,11930])) (.node 14830 (.leaf [11990,12164,12440,12566,12590,12611,12776,12815,13721,13834,14173,14741]) (.leaf [14830,14876,15290,15560,16361,16445,16715,16850,17510,17870,18005,18551]))) (.node 29645 (.node 24485 (.leaf [19091,19211,21725,22220,22661,23006,23294,23413,23486,23831,23996,24329]) (.leaf [24485,24889,24941,25595,25646,25720,26209,26585,27011,27116,27626,28760])) (.node 33446 (.leaf [29645,29680,29975,30545,30800,31819,32030,32488,32720,32741,32906,33110]) (.node 37355 (.leaf [33446,33611,33845,34055,34795,34886,35284,35546,36200,36740,37070,37346]) (.leaf [37355,37970,38066,38336,39088,40001,40286,40370,40610,40646,40729])))))

set_option maxRecDepth 100000 in
private def t51 : Tree :=
  (.node 18044 (.node 8114 (.leaf [2369,2450,2504,4529,5066,5225,5591,5750,6059,7049,7319,7895]) (.node 14240 (.leaf [8114,8225,8444,8885,9545,10949,11270,11369,12119,13271,13430,13835]) (.leaf [14240,14759,14999,16190,16199,16220,16244,16394,16949,17054,17675,17684]))) (.node 30929 (.node 24866 (.leaf [18044,18785,19025,19115,22010,22250,22820,23075,23324,23414,24209,24404]) (.leaf [24866,24890,26684,27005,27299,27335,27536,27794,28244,29684,29930,30884])) (.node 34274 (.leaf [30929,31499,31820,32150,32564,32621,32654,32810,32954,33029,34055,34205]) (.leaf [34274,34769,35051,36029,36044,37679,37895,38231,38309,38399,38585,39905]))))

set_option maxRecDepth 100000 in
private def t52 : Tree :=
  (.leaf [34550])

set_option maxRecDepth 100000 in
private def t53 : Tree :=
  (.node 23150 (.node 9371 (.leaf [2846,3860,5255,5726,5765,5960,6419,7385,7901,8210,8375,8405]) (.node 15665 (.leaf [9371,9898,9935,10604,11983,12101,12365,12671,12839,13271,13409,14306]) (.leaf [15665,16436,16460,16766,16775,16931,18125,18904,18950,18965,19240,22415]))) (.node 31609 (.leaf [23150,23504,25055,25679,26009,26369,26690,27005,27440,29404,31288,31549]) (.node 38411 (.leaf [31609,32129,32489,33524,33566,33650,35630,35666,36359,37280,37916,37946]) (.leaf [38411,38474]))))

set_option maxRecDepth 100000 in
private def t54 : Tree :=
  (.node 25225 (.node 11035 (.node 6085 (.leaf [2426,2504,2669,2714,2759,2779,3445,3775,4600,5144,5263,5849]) (.leaf [6085,7240,7319,7405,7649,7664,7900,9194,9220,9379,9880,10048])) (.node 15820 (.leaf [11035,12190,12599,12688,13229,13550,13675,13769,14500,14639,15539,15575]) (.node 19285 (.leaf [15820,15950,16355,16810,16949,17384,18130,18704,18761,19004,19094,19199]) (.leaf [19285,21686,21760,22090,22229,22915,23248,23569,23819,23834,23899,24235])))) (.node 33029 (.node 28595 (.leaf [25225,25393,25549,26050,26189,26309,26516,26545,27254,27614,28525,28574]) (.leaf [28595,28769,29185,29279,29426,29894,30829,31330,31409,31825,32459,32891])) (.node 35999 (.leaf [33029,33359,33389,33475,33545,33805,33899,34061,34676,35549,35759,35950]) (.node 38174 (.leaf [35999,36115,36374,36704,36775,37079,37105,37270,37435,37765,37930,38095]) (.leaf [38174,38189,38260,38425,38564,38590,38920,38999,39554,39794,40399,40499])))))

set_option maxRecDepth 100000 in
private def t55 : Tree :=
  (.node 33059 (.leaf [5471,10616,14594,15236,15374,18665,18761,25595,26264,27674,28595,29231]) (.leaf [33059,34874,34886,36659,36740,38260,39344,40049,40319,40454]))

set_option maxRecDepth 100000 in
private def t56 : Tree :=
  (.node 24089 (.node 12044 (.leaf [2639,3134,4115,4619,4949,7085,7424,8246,8414,9074,9569,11384]) (.leaf [12044,13199,14180,15344,15830,16829,16994,17489,18479,18641,21779,23591])) (.node 34970 (.leaf [24089,24914,26564,28376,28544,29690,31346,32009,32165,33659,33821,33989]) (.node 40424 (.leaf [34970,35309,35639,36959,37124,38939,39104,39269,39434,39599,39929,40094]) (.leaf [40424,40589,40754]))))

set_option maxRecDepth 100000 in
private def t57 : Tree :=
  (.node 16220 (.node 10699 (.leaf [3359,3365,3940,4649,5263,5501,5584,7069,7243,8398,10181,10304]) (.leaf [10699,11038,11359,11609,12605,13109,13265,13513,13669,13834,14465,15740])) (.node 24305 (.leaf [16220,16648,17143,17470,18500,18628,18949,21754,21965,22955,23404,24073]) (.node 34633 (.leaf [24305,24403,25529,26053,26630,26704,27208,27529,29435,30334,31828,32158]) (.leaf [34633,35750,37181,39079,39415,40069,40243]))))

set_option maxRecDepth 100000 in
private def t58 : Tree :=
  (.node 28706 (.node 15809 (.leaf [3869,4558,4655,4940,7693,7904,11705,12041,12313,14345,14623,15695]) (.leaf [15809,17540,18515,18829,21896,22099,22340,22873,24980,25969,26336,27791])) (.node 35636 (.leaf [28706,28813,29075,30545,31235,32465,33650,33815,34219,34265,34849,35083]) (.leaf [35636,36035,37115,37325,37406,38135,38809,39208,39589])))

set_option maxRecDepth 100000 in
private def t59 : Tree :=
  (.node 29690 (.leaf [4616,5600,5765,7250,13529,14675,15335,17150,18140,23420,26069,27050]) (.leaf [29690,34145,34316,34640,35960,37115,37940,38441]))

set_option maxRecDepth 100000 in
private def t60 : Tree :=
  (.node 17794 (.leaf [2660,3326,6253,6326,7646,8059,10181,11038,12019,14966,15988,17726]) (.node 35119 (.leaf [17794,18463,23450,24305,25436,26383,27199,27296,27770,28160,32945,33973]) (.leaf [35119,40078])))

set_option maxRecDepth 100000 in
private def t61 : Tree :=
  (.node 23591 (.node 13631 (.node 5774 (.leaf [2369,2444,2789,2951,2990,3119,3359,3509,3824,3995,4124,5744]) (.node 8306 (.leaf [5774,6041,6236,6239,6254,6719,6884,7034,7049,7724,7814,8249]) (.leaf [8306,8384,8779,9200,9284,10271,10421,10435,11660,12509,13199,13259]))) (.node 15914 (.leaf [13631,13670,13799,14294,14594,14714,14786,14789,14846,15374,15449,15584]) (.node 18599 (.leaf [15914,16214,16244,16264,16499,17354,17789,17921,17954,18344,18476,18479]) (.leaf [18599,19049,19091,22349,22415,22424,22799,22979,23249,23264,23291,23390])))) (.node 32654 (.node 27674 (.leaf [23591,25019,25481,25505,26204,26279,26690,26699,26720,26924,27185,27524]) (.node 30479 (.leaf [27674,28199,28535,28544,28760,28829,29330,29354,29501,29594,29744,30434]) (.leaf [30479,30560,30731,30794,31286,31469,31886,31919,31945,32009,32165,32444]))) (.node 35594 (.leaf [32654,33044,33059,33479,34139,34694,34940,34969,35240,35264,35309,35534]) (.node 39464 (.leaf [35594,35735,35774,36029,36854,36959,36989,37019,37724,38054,38264,38309]) (.leaf [39464,39545,40004,40379,40484,40496,40654])))))

set_option maxRecDepth 100000 in
private def t62 : Tree :=
  (.node 32660 (.leaf [6095,6266,9896,12206,14681,19301,21776,22430,24245,26726,27710,30020]) (.leaf [32660]))

set_option maxRecDepth 100000 in
private def t63 : Tree :=
  (.leaf [4916,5159,9994,21755,21884,30296,31319,31504,34964,36704])

set_option maxRecDepth 100000 in
private def t64 : Tree :=
  (.node 21725 (.node 10375 (.node 7078 (.leaf [2705,3575,3989,4730,4856,5060,5660,5720,6088,6125,6164,7040]) (.leaf [7078,7160,7370,7405,7610,8068,8144,8975,9095,9305,9920,10295])) (.node 15560 (.leaf [10375,10955,11330,11365,11621,12110,12281,12485,12494,13145,14630,15230]) (.leaf [15560,16454,16895,17060,17435,17606,17705,17840,17930,17965,19288,21665]))) (.node 33643 (.node 26450 (.leaf [21725,21760,22304,22325,22420,22625,23285,24365,24485,24821,24989,25145]) (.leaf [26450,27275,27500,29090,30508,30590,30673,31700,32360,32720,32885,32909])) (.node 37895 (.leaf [33643,33680,33805,34100,34715,34925,35051,36695,36778,36860,36980,37145]) (.leaf [37895,37930,38021,39011,39875,39910]))))

set_option maxRecDepth 100000 in
private def t65 : Tree :=
  (.leaf [2455,2953,22346,30470])

set_option maxRecDepth 100000 in
private def t66 : Tree :=
  (.leaf [31421,36080])

set_option maxRecDepth 100000 in
private def t67 : Tree :=
  (.node 17474 (.leaf [3434,6419,6869,8390,9506,10324,10604,12139,12839,13294,14969,16796]) (.node 31609 (.leaf [17474,19289,22699,23504,23861,24050,24184,25679,27779,29939,29959,30404]) (.leaf [31609,32129,34184,34858,35579,36359,36404,36454,37094,38474,38579])))

set_option maxRecDepth 100000 in
private def t68 : Tree :=
  (.node 17396 (.leaf [3575,4244,4904,5681,7166,9095,9544,11954,14659,14921,15455,15484]) (.node 35119 (.leaf [17396,21674,22090,23210,25271,25355,25714,27830,29255,29509,30425,33071]) (.leaf [35119,36041,38390,38923])))

set_option maxRecDepth 100000 in
private def t69 : Tree :=
  (.leaf [10136,11615,17885,19046,24365,25556,28820,38096])

set_option maxRecDepth 100000 in
private def t70 : Tree :=
  (.leaf [2710,6749,8455,10060,15284,15644,26114,30568,33434,36011,38375])

set_option maxRecDepth 100000 in
private def t71 : Tree :=
  (.node 23870 (.node 9146 (.leaf [2458,2540,2750,2924,3581,4594,5135,5758,6011,7078,7661,7994]) (.node 17021 (.leaf [9146,10204,12095,12155,12260,13504,13640,14300,15950,16775,16804,16969]) (.leaf [17021,17105,17396,17765,18374,18551,19279,21754,22184,22340,23375,23834]))) (.node 35216 (.node 29645 (.leaf [23870,24326,24776,24889,25393,25549,26209,27461,28409,28616,29188,29441]) (.leaf [29645,30004,30994,31370,31469,32155,32735,32980,33566,34061,34100,35119])) (.node 39485 (.leaf [35216,35284,35705,36029,36704,36905,36914,37273,37691,38135,38309,39079]) (.leaf [39485,40243]))))

set_option maxRecDepth 100000 in
private def t72 : Tree :=
  (.node 21928 (.leaf [3943,4835,6176,8150,8224,8563,8795,10534,11405,13385,14096,18793]) (.leaf [21928,22385,22414,23990,26345,30343,32450,32983,34294,34624,39244]))

set_option maxRecDepth 100000 in
private def t73 : Tree :=
  (.leaf [5990,9524,11909,23984,38098])

set_option maxRecDepth 100000 in
private def t74 : Tree :=
  (.leaf [4019,8204,16409,36281,37355])

set_option maxRecDepth 100000 in
private def t75 : Tree :=
  (.leaf [8075,9395,14840,16490,23915,33485])

set_option maxRecDepth 100000 in
private def t76 : Tree :=
  (.leaf [2420,3044,5263,7001,14329,17441])

set_option maxRecDepth 100000 in
private def t77 : Tree :=
  (.node 26714 (.node 7379 (.leaf [2339,2519,2534,3374,3929,4064,4079,4934,5264,5969,6914,6989]) (.node 16289 (.leaf [7379,8129,8159,9449,12014,12580,12674,13139,13634,14714,14819,15974]) (.leaf [16289,16904,17474,17729,18014,18524,21689,21854,23309,23921,24029,25349]))) (.node 34094 (.leaf [26714,27194,27430,27434,28169,28424,29594,29639,30959,31304,32579,33974]) (.node 39509 (.leaf [34094,34784,34874,35579,36089,36659,37094,37769,38339,39059,39134,39314]) (.leaf [39509,39824,40034,40394,40574]))))

set_option maxRecDepth 100000 in
private def t78 : Tree :=
  (.leaf [18641,29690])

set_option maxRecDepth 100000 in
private def t79 : Tree :=
  (.node 19139 (.leaf [2495,4091,4259,4558,6785,13340,13364,15344,15395,17585,17645,18080]) (.node 38321 (.leaf [19139,23803,26135,27059,28340,28874,32615,32834,33095,34715,36830,37325]) (.leaf [38321])))

set_option maxRecDepth 100000 in
private def t80 : Tree :=
  (.leaf [2614,12184,14795,15319,29606,36109,38089,39409])

set_option maxRecDepth 100000 in
private def t81 : Tree :=
  (.node 32155 (.leaf [2699,5584,5755,7709,8230,8890,13513,13840,15419,18790,19085,22255]) (.leaf [32155,36749,38186,39910]))

set_option maxRecDepth 100000 in
private def t82 : Tree :=
  (.leaf [9791,13754,18884,24110,26099,29819,35950])

set_option maxRecDepth 100000 in
private def t83 : Tree :=
  (.leaf [6764,13859,15674,18140,18974,26234,29864,33494,37949,38441])

set_option maxRecDepth 100000 in
private def t84 : Tree :=
  (.leaf [12080,16534,35578])

set_option maxRecDepth 100000 in
private def t85 : Tree :=
  (.node 29609 (.node 16244 (.leaf [2369,3029,3584,6179,7049,7169,8369,13424,13769,14804,14830,15539]) (.leaf [16244,16739,17564,18869,19034,22394,25934,26189,26624,27419,28739,29159])) (.node 37904 (.leaf [29609,29680,29729,30251,30419,31739,32534,33389,35054,35504,35714,36164]) (.leaf [37904,38234,39464,40379,40484])))

set_option maxRecDepth 100000 in
private def t86 : Tree :=
  (.leaf [11195])

set_option maxRecDepth 100000 in
private def t87 : Tree :=
  (.leaf [5000,5024,10375,11249,12326,22889,24809,31739,36164])

set_option maxRecDepth 100000 in
private def t88 : Tree :=
  (.node 36029 (.leaf [6085,12190,14264,14500,15869,22184,24235,26710,27509,31330,31469,34049]) (.leaf [36029,38309,38920]))

set_option maxRecDepth 100000 in
private def t89 : Tree :=
  (.leaf [13199,18479,23264,28544,32009,35309,36959])

set_option maxRecDepth 100000 in
private def t90 : Tree :=
  (.leaf [37768,38089,39995])

set_option maxRecDepth 100000 in
private def t91 : Tree :=
  (.leaf [39095])

set_option maxRecDepth 100000 in
private def t92 : Tree :=
  (.leaf [3604,22016,30305])

set_option maxRecDepth 100000 in
private def t93 : Tree :=
  (.node 22676 (.node 11705 (.node 6694 (.node 4265 (.node 3095 (.node 2624 (.node 2420 (.leaf [2330,2339,2345,2360,2369,2375,2380,2384,2404,2405,2410,2414]) (.node 2510 (.leaf [2420,2426,2429,2435,2444,2456,2459,2464,2471,2474,2494,2504]) (.leaf [2510,2519,2525,2534,2540,2549,2578,2579,2585,2594,2600,2609]))) (.node 2846 (.node 2743 (.leaf [2624,2630,2636,2639,2669,2675,2684,2699,2705,2713,2714,2735]) (.leaf [2743,2744,2759,2774,2780,2786,2789,2795,2801,2804,2831,2840])) (.node 2996 (.leaf [2846,2870,2879,2906,2908,2909,2915,2921,2924,2930,2945,2995]) (.leaf [2996,2999,3004,3014,3035,3044,3065,3070,3073,3074,3080,3089])))) (.node 3794 (.node 3494 (.node 3400 (.leaf [3095,3104,3110,3119,3134,3319,3326,3335,3340,3359,3365,3395]) (.leaf [3400,3401,3404,3410,3416,3419,3431,3434,3440,3449,3464,3485])) (.node 3605 (.leaf [3494,3506,3509,3515,3524,3530,3539,3575,3581,3584,3596,3599]) (.leaf [3605,3611,3620,3629,3656,3659,3674,3686,3731,3755,3779,3791]))) (.node 4055 (.node 3905 (.leaf [3794,3815,3821,3824,3836,3839,3851,3854,3869,3890,3895,3896]) (.leaf [3905,3914,3929,3944,3950,3959,3980,3989,3995,4019,4034,4054])) (.node 4169 (.leaf [4055,4061,4064,4079,4094,4100,4106,4115,4121,4124,4151,4154]) (.leaf [4169,4184,4190,4196,4199,4219,4220,4229,4235,4244,4250,4259]))))) (.node 5261 (.node 4784 (.node 4565 (.leaf [4265,4274,4286,4289,4475,4483,4484,4489,4514,4529,4550,4558]) (.node 4664 (.leaf [4565,4571,4574,4580,4586,4589,4595,4604,4609,4610,4655,4661]) (.leaf [4664,4670,4679,4694,4714,4720,4723,4739,4745,4754,4766,4769]))) (.node 5009 (.node 4889 (.leaf [4784,4811,4814,4825,4829,4835,4841,4844,4850,4859,4880,4886]) (.leaf [4889,4904,4910,4919,4925,4934,4940,4949,4976,4985,4991,4994])) (.node 5141 (.leaf [5009,5015,5021,5045,5060,5069,5075,5084,5090,5111,5114,5135]) (.leaf [5141,5144,5159,5165,5171,5174,5180,5189,5210,5215,5231,5255])))) (.node 6005 (.node 5609 (.node 5546 (.leaf [5261,5264,5270,5279,5465,5474,5480,5486,5489,5504,5510,5519]) (.leaf [5546,5548,5549,5555,5561,5564,5570,5576,5585,5594,5600,5606])) (.node 5831 (.leaf [5609,5639,5675,5683,5684,5720,5741,5765,5771,5774,5804,5816]) (.leaf [5831,5849,5876,5894,5921,5960,5966,5968,5969,5975,5996,5999]))) (.node 6268 (.node 6164 (.leaf [6005,6014,6043,6044,6056,6059,6065,6074,6080,6095,6104,6155]) (.leaf [6164,6206,6209,6215,6221,6224,6230,6239,6251,6254,6260,6266])) (.node 6404 (.leaf [6268,6269,6299,6304,6314,6329,6344,6370,6371,6374,6389,6395]) (.leaf [6404,6410,6419,6425,6434,6626,6629,6650,6656,6659,6665,6674])))))) (.node 9004 (.node 7739 (.node 7094 (.node 6815 (.leaf [6694,6695,6704,6716,6719,6734,6749,6760,6764,6794,6806,6809]) (.node 6956 (.leaf [6815,6830,6839,6860,6865,6869,6884,6896,6905,6920,6929,6950]) (.leaf [6956,6959,6980,6989,6995,7025,7034,7040,7046,7049,7064,7079]))) (.node 7364 (.node 7280 (.leaf [7094,7151,7166,7189,7199,7205,7211,7226,7241,7250,7256,7259]) (.leaf [7280,7286,7289,7295,7303,7304,7319,7325,7330,7355,7361,7363])) (.node 7625 (.leaf [7364,7370,7376,7379,7385,7394,7406,7409,7415,7421,7610,7619]) (.leaf [7625,7631,7634,7640,7649,7655,7664,7700,7709,7721,7724,7736])))) (.node 8240 (.node 8021 (.node 7880 (.leaf [7739,7744,7754,7775,7796,7805,7811,7814,7826,7829,7859,7874]) (.leaf [7880,7889,7895,7904,7910,7916,7940,7954,7960,7964,7985,7991])) (.node 8125 (.leaf [8021,8023,8030,8051,8060,8066,8069,8075,8080,8105,8111,8114]) (.leaf [8125,8129,8135,8141,8144,8159,8180,8188,8189,8195,8204,8234]))) (.node 8456 (.node 8324 (.leaf [8240,8246,8249,8270,8276,8279,8290,8291,8294,8309,8314,8321]) (.leaf [8324,8344,8345,8351,8354,8360,8384,8399,8405,8414,8444,8450])) (.node 8564 (.leaf [8456,8459,8474,8480,8486,8489,8518,8519,8534,8546,8549,8555]) (.leaf [8564,8570,8579,8773,8801,8819,8848,8849,8891,8894,8906,8936]))))) (.node 10454 (.node 9845 (.node 9425 (.node 9185 (.leaf [9004,9005,9020,9041,9044,9050,9101,9119,9131,9140,9170,9175]) (.leaf [9185,9206,9230,9269,9284,9305,9341,9350,9359,9380,9389,9395])) (.node 9545 (.leaf [9425,9431,9434,9446,9449,9461,9475,9505,9506,9508,9509,9521]) (.leaf [9545,9554,9566,9755,9761,9770,9779,9785,9791,9830,9836,9838]))) (.node 10181 (.node 10004 (.leaf [9845,9851,9866,9881,9890,9896,9899,9944,9950,9965,9971,10003]) (.leaf [10004,10016,10049,10064,10085,10091,10124,10130,10139,10165,10169,10175])) (.node 10346 (.leaf [10181,10196,10205,10220,10250,10265,10271,10280,10286,10301,10331,10334]) (.leaf [10346,10349,10361,10364,10370,10379,10384,10391,10394,10415,10424,10439])))) (.node 11174 (.node 10985 (.node 10663 (.leaf [10454,10496,10499,10511,10514,10520,10550,10586,10595,10604,10616,10631]) (.leaf [10663,10685,10691,10694,10715,10721,10724,10910,10916,10925,10940,10955])) (.node 11074 (.leaf [10985,10991,10994,11000,11009,11015,11024,11030,11039,11045,11051,11054]) (.leaf [11074,11080,11081,11084,11090,11099,11105,11111,11114,11120,11150,11156]))) (.node 11381 (.node 11279 (.leaf [11174,11180,11189,11195,11204,11210,11219,11240,11246,11249,11270,11276]) (.leaf [11279,11285,11291,11294,11321,11323,11324,11339,11345,11360,11369,11375])) (.node 11578 (.leaf [11381,11435,11444,11456,11525,11531,11534,11539,11540,11546,11549,11570]) (.leaf [11578,11579,11585,11615,11624,11645,11651,11654,11666,11669,11684,11699]))))))) (.node 16273 (.node 14099 (.node 12704 (.node 12194 (.node 11980 (.leaf [11705,11714,11905,11906,11909,11915,11921,11924,11939,11945,11954,11974]) (.node 12065 (.leaf [11980,11981,11983,11984,11990,11996,11999,12005,12011,12014,12026,12029]) (.leaf [12065,12071,12089,12095,12101,12104,12119,12145,12149,12155,12176,12191]))) (.node 12449 (.node 12329 (.leaf [12194,12206,12209,12239,12251,12275,12281,12284,12311,12313,12314,12320]) (.leaf [12329,12335,12341,12356,12365,12395,12404,12410,12419,12439,12445,12446])) (.node 12596 (.leaf [12449,12476,12479,12491,12494,12509,12515,12530,12536,12539,12569,12590]) (.leaf [12596,12605,12650,12659,12665,12674,12680,12686,12689,12694,12695,12701])))) (.node 13439 (.node 13175 (.node 12869 (.leaf [12704,12725,12749,12764,12779,12806,12809,12815,12824,12836,12839,12866]) (.leaf [12869,13055,13061,13064,13094,13106,13109,13135,13136,13139,13154,13169])) (.node 13316 (.leaf [13175,13184,13196,13199,13220,13229,13259,13265,13271,13274,13295,13304]) (.leaf [13316,13319,13334,13340,13349,13354,13355,13364,13394,13409,13415,13424]))) (.node 13723 (.node 13559 (.leaf [13439,13459,13460,13466,13469,13475,13484,13496,13499,13514,13520,13529]) (.leaf [13559,13565,13571,13573,13589,13625,13631,13646,13649,13655,13664,13715])) (.node 13835 (.leaf [13723,13724,13736,13739,13745,13751,13754,13769,13799,13811,13814,13820]) (.leaf [13835,13844,13856,13859,14045,14050,14051,14054,14069,14075,14084,14090]))))) (.node 14953 (.node 14455 (.node 14186 (.leaf [14099,14120,14126,14128,14129,14135,14144,14150,14165,14171,14174,14180]) (.node 14321 (.leaf [14186,14189,14219,14240,14246,14290,14291,14294,14300,14306,14309,14315]) (.leaf [14321,14330,14336,14339,14344,14345,14354,14396,14399,14420,14426,14450]))) (.node 14735 (.node 14624 (.leaf [14455,14465,14495,14504,14519,14549,14570,14579,14585,14591,14615,14623]) (.leaf [14624,14630,14639,14651,14654,14669,14675,14681,14684,14704,14705,14713])) (.node 14840 (.leaf [14735,14744,14750,14759,14780,14786,14795,14804,14810,14816,14819,14834]) (.leaf [14840,14846,14849,14879,14894,14909,14915,14921,14923,14924,14950,14951])))) (.node 15613 (.node 15365 (.node 15251 (.leaf [14953,14954,14969,14975,14981,14984,15011,15014,15199,15200,15209,15239]) (.leaf [15251,15254,15283,15284,15290,15299,15305,15311,15314,15320,15335,15344])) (.node 15494 (.leaf [15365,15395,15401,15404,15410,15419,15448,15449,15464,15470,15479,15491]) (.leaf [15494,15500,15509,15530,15539,15551,15554,15560,15569,15574,15575,15584]))) (.node 15869 (.node 15704 (.leaf [15613,15620,15626,15629,15644,15650,15656,15659,15665,15674,15695,15701]) (.leaf [15704,15719,15725,15740,15749,15778,15779,15791,15800,15806,15809,15830])) (.node 15989 (.leaf [15869,15881,15884,15899,15914,15935,15943,15950,15956,15965,15971,15980]) (.leaf [15989,15995,16004,16196,16199,16205,16211,16214,16220,16229,16241,16243])))))) (.node 18146 (.node 17105 (.node 16603 (.node 16364 (.leaf [16273,16274,16280,16286,16289,16295,16304,16316,16325,16334,16355,16361]) (.node 16454 (.leaf [16364,16376,16379,16385,16394,16406,16409,16430,16435,16438,16445,16451]) (.leaf [16454,16469,16475,16484,16489,16490,16496,16499,16529,16540,16544,16550]))) (.node 16886 (.node 16768 (.leaf [16603,16625,16655,16661,16664,16693,16706,16715,16724,16730,16736,16759]) (.leaf [16768,16775,16784,16790,16799,16814,16820,16826,16829,16850,16855,16874])) (.node 16985 (.leaf [16886,16889,16901,16904,16925,16931,16933,16934,16940,16949,16964,16970]) (.leaf [16985,16991,17015,17024,17030,17039,17054,17060,17069,17090,17098,17099])))) (.node 17690 (.node 17474 (.node 17365 (.leaf [17105,17114,17120,17126,17129,17135,17141,17144,17159,17345,17351,17354]) (.leaf [17365,17369,17375,17384,17396,17399,17426,17429,17444,17450,17456,17459])) (.node 17594 (.leaf [17474,17480,17486,17489,17510,17519,17524,17534,17546,17549,17564,17591]) (.leaf [17594,17600,17609,17624,17630,17639,17644,17645,17650,17654,17684,17689]))) (.node 17920 (.node 17780 (.leaf [17690,17699,17705,17714,17720,17729,17750,17755,17756,17759,17765,17774]) (.leaf [17780,17789,17795,17804,17819,17846,17855,17870,17876,17879,17885,17894])) (.node 18035 (.leaf [17920,17921,17924,17930,17936,17939,17951,17960,17966,17969,18005,18014]) (.leaf [18035,18044,18049,18050,18059,18080,18088,18089,18095,18104,18119,18134]))))) (.node 19265 (.node 18836 (.node 18581 (.node 18434 (.leaf [18146,18149,18335,18340,18344,18350,18365,18374,18389,18410,18416,18419]) (.leaf [18434,18449,18455,18464,18479,18509,18515,18524,18536,18545,18551,18575])) (.node 18680 (.leaf [18581,18583,18584,18596,18605,18611,18614,18620,18629,18635,18644,18674]) (.leaf [18680,18695,18701,18710,18746,18749,18764,18770,18791,18806,18809,18830]))) (.node 19045 (.node 18944 (.leaf [18836,18839,18860,18866,18869,18875,18884,18913,18914,18920,18929,18935]) (.leaf [18944,18956,18959,18965,18971,18974,19004,19015,19019,19025,19034,19040])) (.node 19139 (.leaf [19045,19046,19049,19075,19079,19085,19091,19094,19109,19115,19124,19136]) (.leaf [19139,19160,19169,19181,19184,19190,19199,19214,19235,19240,19241,19259])))) (.node 22064 (.node 21815 (.node 21719 (.leaf [19265,19274,19289,19295,19301,19304,21635,21641,21644,21674,21689,21710]) (.leaf [21719,21731,21734,21740,21746,21749,21764,21776,21779,21800,21806,21809])) (.node 21920 (.leaf [21815,21820,21821,21824,21830,21845,21851,21854,21884,21896,21899,21914]) (.leaf [21920,21935,21941,21944,21974,21980,21989,21995,22004,22019,22040,22049]))) (.node 22295 (.node 22160 (.leaf [22064,22070,22076,22079,22085,22094,22100,22109,22130,22136,22145,22154]) (.leaf [22160,22166,22169,22175,22184,22205,22226,22229,22235,22241,22244,22259])) (.node 22400 (.leaf [22295,22304,22310,22315,22325,22334,22340,22346,22349,22370,22375,22385]) (.leaf [22400,22406,22409,22424,22430,22439,22634,22639,22640,22649,22664,22670])))))))) (.node 32114 (.node 27119 (.node 24899 (.node 23530 (.node 23029 (.node 22799 (.leaf [22676,22679,22700,22709,22721,22724,22745,22754,22760,22766,22769,22790]) (.node 22919 (.leaf [22799,22805,22829,22865,22871,22873,22874,22880,22886,22895,22904,22916]) (.leaf [22919,22925,22931,22934,22955,22961,22970,22979,22985,22994,23000,23009]))) (.node 23285 (.node 23141 (.leaf [23029,23035,23039,23045,23060,23069,23075,23081,23096,23126,23129,23135]) (.leaf [23141,23144,23204,23210,23219,23225,23234,23240,23249,23255,23263,23264])) (.node 23405 (.leaf [23285,23291,23294,23306,23309,23315,23324,23336,23339,23384,23396,23399]) (.leaf [23405,23411,23414,23426,23429,23459,23465,23474,23489,23495,23501,23504])))) (.node 24215 (.node 23900 (.node 23786 (.leaf [23530,23531,23533,23534,23549,23555,23561,23564,23579,23585,23594,23780]) (.leaf [23786,23800,23804,23810,23819,23824,23831,23834,23855,23861,23864,23885])) (.node 24074 (.leaf [23900,23921,23945,23965,23969,23975,23999,24020,24029,24044,24050,24059]) (.leaf [24074,24080,24110,24116,24134,24140,24146,24155,24161,24164,24194,24206]))) (.node 24479 (.node 24320 (.leaf [24215,24221,24230,24236,24245,24251,24254,24274,24281,24284,24305,24311]) (.leaf [24320,24326,24349,24371,24374,24380,24389,24395,24404,24440,24449,24470])) (.node 24806 (.leaf [24479,24494,24521,24524,24530,24536,24545,24554,24566,24581,24584,24779]) (.leaf [24806,24820,24824,24845,24850,24866,24869,24875,24881,24884,24890,24896]))))) (.node 26054 (.node 25376 (.node 25018 (.leaf [24899,24911,24935,24941,24959,24965,24971,24974,24985,24989,25009,25015]) (.node 25196 (.leaf [25018,25019,25040,25055,25064,25070,25076,25079,25100,25106,25123,25145]) (.leaf [25196,25214,25241,25244,25274,25295,25316,25319,25346,25348,25349,25355]))) (.node 25639 (.node 25514 (.leaf [25376,25379,25391,25409,25430,25451,25460,25469,25475,25484,25505,25513]) (.leaf [25514,25520,25535,25544,25550,25559,25565,25574,25595,25610,25619,25631])) (.node 25961 (.leaf [25639,25640,25646,25670,25679,25685,25715,25724,25730,25739,25934,25955]) (.leaf [25961,25964,25969,25979,26009,26015,26021,26024,26030,26039,26045,26051])))) (.node 26495 (.node 26261 (.node 26165 (.leaf [26054,26060,26069,26090,26096,26099,26105,26111,26114,26120,26129,26144]) (.leaf [26165,26170,26173,26174,26189,26195,26201,26204,26219,26225,26234,26255])) (.node 26351 (.leaf [26261,26264,26270,26275,26279,26291,26294,26300,26309,26335,26339,26345]) (.leaf [26351,26354,26360,26369,26384,26390,26399,26444,26456,26464,26471,26474]))) (.node 26714 (.node 26606 (.leaf [26495,26501,26504,26510,26516,26525,26561,26564,26585,26591,26594,26600]) (.leaf [26606,26609,26615,26624,26630,26639,26660,26665,26684,26690,26705,26711])) (.node 27005 (.leaf [26714,26720,26726,26729,26915,26921,26923,26924,26945,26954,26969,26990]) (.leaf [27005,27011,27014,27029,27044,27056,27059,27080,27089,27101,27104,27110])))))) (.node 29570 (.node 28286 (.node 27584 (.node 27296 (.leaf [27119,27125,27131,27155,27160,27170,27185,27209,27215,27221,27251,27275]) (.node 27455 (.leaf [27296,27299,27329,27374,27410,27418,27419,27425,27440,27446,27449,27454]) (.leaf [27455,27464,27491,27494,27500,27509,27515,27521,27524,27530,27553,27554]))) (.node 27836 (.node 27704 (.leaf [27584,27596,27605,27614,27620,27626,27629,27665,27680,27689,27695,27701]) (.leaf [27704,27710,27719,27749,27760,27764,27779,27784,27790,27815,27824,27830])) (.node 28124 (.leaf [27836,27839,27845,27854,27860,27869,27875,27880,27884,28076,28079,28109]) (.leaf [28124,28154,28169,28175,28184,28190,28199,28211,28214,28244,28256,28274])))) (.node 28820 (.node 28544 (.node 28424 (.leaf [28286,28289,28316,28334,28349,28361,28364,28370,28376,28379,28409,28420]) (.leaf [28424,28439,28454,28475,28484,28490,28499,28505,28511,28514,28520,28529])) (.node 28709 (.leaf [28544,28565,28580,28604,28610,28616,28661,28670,28676,28679,28700,28706]) (.leaf [28709,28739,28754,28760,28766,28769,28775,28780,28784,28805,28813,28814]))) (.node 29225 (.node 29084 (.leaf [28820,28829,28835,28844,28856,28859,28865,28871,28874,29060,29069,29075]) (.leaf [29084,29099,29105,29111,29114,29140,29144,29159,29165,29174,29189,29204])) (.node 29324 (.leaf [29225,29234,29246,29249,29255,29264,29270,29276,29279,29300,29305,29315]) (.leaf [29324,29330,29339,29345,29351,29366,29471,29474,29480,29489,29555,29561]))))) (.node 30764 (.node 30025 (.node 29800 (.node 29675 (.leaf [29570,29576,29585,29591,29609,29630,29636,29639,29645,29651,29660,29669]) (.leaf [29675,29684,29690,29699,29720,29729,29734,29744,29750,29759,29765,29774])) (.node 29909 (.leaf [29800,29803,29816,29819,29834,29849,29854,29855,29864,29894,29900,29908]) (.leaf [29909,29924,29929,29939,29960,29968,29969,29984,29990,30011,30014,30020]))) (.node 30509 (.node 30344 (.leaf [30025,30029,30215,30224,30254,30269,30295,30299,30314,30326,30329,30335]) (.leaf [30344,30356,30359,30389,30416,30424,30434,30461,30470,30479,30491,30500])) (.node 30635 (.leaf [30509,30521,30524,30554,30575,30581,30584,30590,30599,30620,30626,30629]) (.leaf [30635,30644,30659,30665,30680,30686,30689,30709,30719,30724,30755,30761])))) (.node 31415 (.node 31010 (.node 30911 (.leaf [30764,30784,30791,30794,30806,30809,30821,30824,30839,30845,30884,30905]) (.leaf [30911,30914,30920,30926,30929,30950,30958,30959,30965,30974,30995,31004])) (.node 31295 (.leaf [31010,31019,31210,31219,31225,31226,31235,31241,31244,31256,31280,31289]) (.leaf [31295,31304,31319,31334,31340,31349,31370,31376,31379,31391,31400,31409]))) (.node 31844 (.node 31649 (.leaf [31415,31421,31424,31454,31469,31490,31499,31505,31535,31550,31609,31619]) (.leaf [31649,31708,31709,31715,31730,31745,31754,31805,31811,31814,31829,31835])) (.node 31955 (.leaf [31844,31871,31880,31886,31889,31901,31904,31919,31940,31945,31948,31949]) (.leaf [31955,31964,31979,31994,32000,32009,32036,32039,32054,32069,32081,32084]))))))) (.node 36724 (.node 34310 (.node 33134 (.node 32630 (.node 32399 (.leaf [32114,32120,32129,32135,32144,32150,32156,32159,32174,32360,32369,32390]) (.node 32540 (.leaf [32399,32411,32414,32441,32444,32459,32465,32474,32489,32504,32534,32539]) (.leaf [32540,32549,32555,32564,32570,32575,32576,32579,32600,32609,32621,32624]))) (.node 32906 (.node 32741 (.leaf [32630,32660,32666,32669,32690,32699,32705,32714,32720,32726,32729,32735]) (.leaf [32741,32744,32771,32789,32795,32801,32819,32825,32831,32834,32876,32899])) (.node 33029 (.leaf [32906,32909,32939,32945,32951,32954,32960,32969,32984,32996,32999,33026]) (.leaf [33029,33044,33050,33056,33065,33074,33095,33101,33110,33116,33119,33125])))) (.node 33821 (.node 33515 (.node 33404 (.leaf [33134,33146,33149,33155,33161,33163,33164,33359,33365,33386,33389,33394]) (.leaf [33404,33425,33434,33446,33449,33461,33464,33470,33479,33485,33491,33494])) (.node 33641 (.leaf [33515,33521,33524,33545,33569,33590,33599,33605,33611,33614,33620,33629]) (.leaf [33641,33650,33656,33659,33686,33704,33719,33755,33761,33763,33770,33776]))) (.node 34061 (.node 33929 (.leaf [33821,33844,33845,33851,33854,33860,33866,33869,33881,33896,33899,33920]) (.leaf [33929,33935,33944,33950,33956,33980,33986,34010,34019,34025,34031,34049])) (.node 34199 (.leaf [34061,34091,34109,34115,34124,34130,34139,34154,34175,34184,34195,34196]) (.leaf [34199,34205,34214,34219,34226,34229,34256,34259,34286,34289,34295,34304]))))) (.node 35305 (.node 34856 (.node 34619 (.leaf [34310,34319,34505,34514,34541,34544,34550,34556,34588,34589,34604,34610]) (.node 34709 (.leaf [34619,34631,34634,34640,34649,34670,34679,34685,34691,34693,34694,34700]) (.leaf [34709,34724,34751,34760,34766,34769,34781,34784,34814,34835,34840,34844]))) (.node 35114 (.node 34979 (.leaf [34856,34859,34874,34880,34889,34910,34915,34925,34931,34934,34949,34964]) (.leaf [34979,35009,35020,35024,35050,35051,35054,35075,35084,35090,35099,35105])) (.node 35240 (.leaf [35114,35120,35126,35129,35141,35144,35165,35174,35180,35195,35204,35219]) (.leaf [35240,35245,35248,35249,35255,35261,35264,35276,35279,35294,35299,35300])))) (.node 36041 (.node 35750 (.node 35600 (.leaf [35305,35309,35495,35503,35510,35519,35531,35534,35549,35569,35591,35594]) (.leaf [35600,35615,35630,35636,35639,35666,35680,35684,35690,35699,35714,35735])) (.node 35855 (.leaf [35750,35759,35765,35771,35774,35780,35786,35789,35795,35801,35846,35849]) (.leaf [35855,35905,35909,35924,35936,35966,35969,35996,35999,36004,36014,36029]))) (.node 36284 (.node 36170 (.leaf [36041,36044,36065,36071,36080,36089,36104,36125,36131,36134,36155,36161]) (.leaf [36170,36179,36185,36200,36209,36236,36238,36239,36254,36266,36275,36281])) (.node 36401 (.leaf [36284,36296,36299,36329,36335,36341,36344,36350,36359,36365,36374,36394]) (.leaf [36401,36404,36410,36419,36434,36449,36461,36464,36659,36680,36689,36704])))))) (.node 38600 (.node 37670 (.node 37061 (.node 36839 (.leaf [36724,36725,36734,36746,36749,36770,36779,36791,36793,36794,36824,36836]) (.node 36959 (.leaf [36839,36845,36854,36869,36895,36905,36911,36914,36929,36935,36944,36950]) (.leaf [36959,36980,36986,36989,36995,37000,37004,37010,37016,37019,37025,37034]))) (.node 37334 (.node 37184 (.leaf [37061,37064,37076,37079,37085,37115,37121,37124,37145,37166,37169,37175]) (.leaf [37184,37220,37226,37229,37259,37265,37271,37280,37286,37289,37319,37325])) (.node 37415 (.leaf [37334,37340,37346,37349,37355,37361,37364,37384,37393,37394,37400,37409]) (.leaf [37415,37421,37424,37430,37445,37451,37454,37640,37646,37649,37661,37664])))) (.node 38135 (.node 37889 (.node 37784 (.leaf [37670,37679,37715,37724,37736,37739,37745,37754,37760,37766,37769,37775]) (.leaf [37784,37805,37810,37814,37820,37828,37829,37844,37850,37859,37886,37888])) (.node 37994 (.leaf [37889,37895,37904,37910,37919,37934,37940,37946,37948,37949,37970,37976]) (.leaf [37994,38015,38021,38024,38066,38069,38075,38081,38084,38096,38105,38110]))) (.node 38380 (.node 38255 (.leaf [38135,38141,38144,38159,38174,38180,38186,38189,38219,38225,38234,38249]) (.leaf [38255,38261,38264,38270,38279,38300,38309,38324,38330,38336,38339,38354])) (.node 38480 (.leaf [38380,38383,38384,38390,38399,38405,38414,38429,38435,38444,38465,38474]) (.leaf [38480,38486,38495,38501,38504,38519,38540,38549,38564,38570,38579,38594]))))) (.node 39884 (.node 39230 (.node 38990 (.node 38885 (.leaf [38600,38606,38609,38804,38831,38834,38846,38849,38870,38875,38876,38879]) (.leaf [38885,38894,38909,38915,38921,38924,38929,38930,38936,38939,38969,38975])) (.node 39125 (.leaf [38990,38999,39005,39014,39035,39044,39050,39059,39065,39089,39095,39104]) (.leaf [39125,39134,39146,39149,39164,39176,39199,39200,39208,39209,39215,39224]))) (.node 39464 (.node 39335 (.leaf [39230,39236,39254,39260,39266,39269,39295,39299,39305,39310,39314,39320]) (.leaf [39335,39365,39374,39380,39386,39389,39410,39416,39419,39425,39434,39455])) (.node 39590 (.leaf [39464,39470,39494,39506,39509,39545,39554,39560,39569,39575,39584,39589]) (.leaf [39590,39599,39785,39791,39794,39800,39806,39809,39815,39824,39836,39839])))) (.node 40409 (.node 40195 (.node 40024 (.leaf [39884,39899,39920,39926,39929,39956,39965,39980,39989,39995,40001,40004]) (.leaf [40024,40034,40049,40064,40085,40091,40094,40115,40121,40136,40154,40169])) (.node 40304 (.leaf [40195,40205,40226,40229,40235,40241,40255,40256,40259,40280,40286,40289]) (.leaf [40304,40316,40319,40331,40334,40361,40364,40370,40379,40394,40400,40406]))) (.node 40631 (.node 40535 (.leaf [40409,40414,40415,40421,40424,40445,40454,40484,40490,40496,40499,40529]) (.leaf [40535,40544,40550,40556,40559,40565,40574,40580,40589,40609,40610,40619])) (.node 40724 (.leaf [40631,40633,40634,40640,40646,40649,40655,40664,40685,40694,40700,40709]) (.leaf [40724,40730,40736,40739,40745,40751])))))))))

set_option maxRecDepth 100000 in
private def t94 : Tree :=
  (.node 22376 (.node 11458 (.node 6224 (.node 4019 (.node 3359 (.leaf [2339,2369,2384,2435,2549,2735,2780,2849,3035,3040,3041,3089]) (.leaf [3359,3403,3434,3506,3536,3599,3614,3625,3784,3823,3829,3949])) (.node 5075 (.leaf [4019,4030,4055,4079,4288,4601,4604,4715,4739,4931,4934,5050]) (.leaf [5075,5489,5629,5744,5759,5909,5983,6041,6100,6125,6139,6209]))) (.node 8030 (.node 7049 (.leaf [6224,6245,6254,6340,6365,6659,6734,6805,6884,6890,6989,7000]) (.leaf [7049,7079,7090,7130,7199,7229,7249,7303,7409,7631,7721,7775])) (.node 9769 (.leaf [8030,8159,8204,8324,8360,8509,8764,8879,8954,9169,9545,9754]) (.leaf [9769,10090,10130,10168,10445,10555,10720,10915,10955,11024,11354,11414])))) (.node 15239 (.node 13406 (.node 12470 (.leaf [11458,11489,11584,11624,11644,11713,12014,12115,12305,12419,12431,12449]) (.leaf [12470,12506,12509,12565,12680,12746,13054,13064,13160,13189,13235,13349])) (.node 14135 (.leaf [13406,13409,13439,13496,13570,13736,13738,13754,13768,13790,13829,14129]) (.leaf [14135,14174,14209,14294,14380,14429,14780,14788,14789,14819,14825,14969]))) (.node 16873 (.node 16408 (.leaf [15239,15614,15629,15650,15731,15815,15914,15941,16244,16289,16304,16370]) (.leaf [16408,16409,16484,16543,16544,16604,16690,16694,16738,16759,16814,16825])) (.node 18014 (.leaf [16873,16964,16990,17120,17365,17384,17444,17479,17624,17860,17863,18005]) (.node 19018 (.leaf [18014,18344,18434,18440,18469,18505,18524,18640,18740,18854,18884,19016]) (.leaf [19018,19289,21680,21689,21988,21989,22018,22048,22049,22259,22334,22349])))))) (.node 32471 (.node 26609 (.node 24823 (.node 23249 (.leaf [22376,22391,22409,22630,22664,22675,22759,22798,22978,22985,23174,23246]) (.leaf [23249,23390,23470,23561,23779,23800,24029,24115,24118,24190,24236,24250])) (.node 26099 (.leaf [24823,24854,24956,24979,25040,25139,25559,25618,26000,26009,26024,26045]) (.leaf [26099,26104,26165,26216,26219,26254,26276,26309,26369,26419,26470,26519]))) (.node 28589 (.node 27359 (.leaf [26609,26629,26699,26714,26725,26969,27026,27088,27104,27125,27154,27200]) (.leaf [27359,27524,27584,27625,27779,27823,28123,28259,28349,28415,28439,28564])) (.node 29819 (.leaf [28589,28775,28805,28844,29189,29530,29576,29638,29639,29666,29800,29804]) (.node 31225 (.leaf [29819,29939,30299,30329,30389,30410,30479,30485,30509,30554,30763,30926]) (.leaf [31225,31255,31424,31534,31910,31919,31964,32051,32054,32150,32435,32459]))))) (.node 36110 (.node 33929 (.node 32984 (.leaf [32471,32489,32579,32605,32609,32654,32713,32765,32789,32810,32869,32908]) (.leaf [32984,33035,33370,33374,33395,33404,33545,33554,33629,33791,33823,33895])) (.node 35111 (.leaf [33929,34030,34139,34184,34504,34525,34760,34910,34925,34969,35005,35021]) (.leaf [35111,35204,35264,35518,35534,35549,35624,35705,35899,35921,36034,36089]))) (.node 38800 (.node 37079 (.leaf [36110,36179,36229,36395,36404,36733,36755,36790,36824,36854,36989,37034]) (.leaf [37079,37175,37190,37394,37828,37880,37925,37934,38155,38336,38339,38579])) (.node 39790 (.leaf [38800,38804,38875,39014,39164,39169,39364,39475,39499,39500,39505,39584]) (.node 40694 (.leaf [39790,39815,39884,40130,40360,40364,40559,40619,40633,40634,40649,40664]) (.leaf [40694,40709,40724,40739])))))))

set_option maxRecDepth 100000 in
private def t95 : Tree :=
  (.node 18434 (.node 10541 (.node 6329 (.leaf [2585,3440,3524,3776,3914,4184,4805,4844,5510,5729,5966,6125]) (.leaf [6329,6335,6794,7214,7280,7325,7400,7655,7829,8534,9215,9794])) (.node 14240 (.leaf [10541,10709,11120,11450,11459,11936,11999,12824,12851,13064,13676,13724]) (.leaf [14240,14249,14339,14420,15491,15824,15869,15899,16574,16691,16730,17399]))) (.node 27125 (.node 24119 (.leaf [18434,18671,18830,18875,19280,21644,22001,22910,23159,23459,23780,23999]) (.leaf [24119,24485,24566,24800,25226,25229,25520,25649,26015,26381,26384,26966])) (.node 31874 (.leaf [27125,27419,27464,28199,28439,28445,28661,29234,30215,30755,30911,31730]) (.node 35705 (.leaf [31874,32405,32414,32780,33641,34049,34109,34220,34670,34871,35204,35294]) (.leaf [35705,36650,36740,36824,36869,38894,39179,40406,40490])))))

set_option maxRecDepth 100000 in
private def t96 : Tree :=
  (.node 17639 (.node 8051 (.node 4604 (.node 3065 (.leaf [2339,2369,2404,2450,2549,2710,2714,2735,2771,2945,3010,3026]) (.node 3836 (.leaf [3065,3074,3089,3124,3370,3440,3454,3491,3530,3611,3665,3764]) (.leaf [3836,3980,3995,4010,4025,4030,4055,4070,4085,4100,4159,4525]))) (.node 5990 (.leaf [4604,4879,4969,4984,4990,5081,5681,5720,5726,5840,5965,5980]) (.node 7130 (.leaf [5990,6040,6230,6314,6374,6404,6419,6674,6989,7049,7055,7061]) (.leaf [7130,7235,7285,7409,7619,7631,7633,7640,7739,7858,7909,7915])))) (.node 12749 (.node 9760 (.leaf [8051,8119,8149,8290,8291,8294,8324,8555,8816,8954,9224,9235]) (.node 11284 (.leaf [9760,10060,10190,10265,10361,10445,10520,10555,10595,10601,10660,10915]) (.leaf [11284,11354,11380,11410,11584,11980,12064,12085,12161,12253,12634,12748]))) (.node 15404 (.node 14593 (.leaf [12749,12839,13408,13484,13655,13690,13739,14120,14156,14330,14425,14455]) (.leaf [14593,14620,14623,14669,14719,14816,14819,14825,14879,15199,15283,15314])) (.node 16814 (.leaf [15404,15439,15479,15659,15694,15775,15838,16244,16289,16660,16715,16790]) (.leaf [16814,16825,16900,16940,16964,17120,17126,17390,17420,17510,17525,17630]))))) (.node 30460 (.node 25670 (.node 21665 (.leaf [17639,17680,17804,17924,18748,18808,18875,19075,19169,19199,19210,19259]) (.node 23564 (.leaf [21665,21979,22015,22310,22648,22910,23125,23126,23150,23210,23504,23534]) (.leaf [23564,23579,23831,23834,24050,24125,24820,24854,25120,25130,25535,25550]))) (.node 26990 (.leaf [25670,25945,25964,25969,26174,26375,26470,26638,26665,26699,26705,26714]) (.node 28256 (.leaf [26990,27104,27116,27185,27191,27433,27460,27575,27580,27629,27823,28124]) (.leaf [28256,28480,28804,28835,29114,29305,29339,29765,29840,29894,29924,30229])))) (.node 35209 (.node 32129 (.leaf [30460,30463,30553,30896,30899,31345,31496,31540,31558,31669,31948,32084]) (.node 33464 (.leaf [32129,32144,32159,32440,32471,32579,32654,32710,32774,33034,33119,33370]) (.leaf [33464,33523,33611,33629,33845,33929,33965,34055,34318,34745,34754,34781]))) (.node 37931 (.node 36449 (.leaf [35209,35518,35825,36035,36043,36176,36230,36266,36295,36359,36374,36419]) (.leaf [36449,36673,36790,37001,37085,37346,37385,37421,37424,37430,37754,37760])) (.node 39311 (.leaf [37931,37994,38060,38075,38474,38504,38519,38564,38815,38929,38935,39050]) (.leaf [39311,39506,40000,40025,40189,40286,40460,40630]))))))

set_option maxRecDepth 100000 in
private def t97 : Tree :=
  (.node 22910 (.node 11999 (.node 6830 (.leaf [2870,2945,3029,3575,3614,4019,4184,4505,4604,4844,5504,6299]) (.leaf [6830,7166,7289,8066,8534,9356,9554,10256,10544,11120,11174,11240])) (.node 17384 (.leaf [11999,12764,13109,13145,13154,13430,13679,14579,15410,16889,16970,17069]) (.leaf [17384,17675,17795,17804,17894,18050,18344,18464,21644,21974,22010,22256]))) (.node 33935 (.node 28454 (.leaf [22910,23120,23249,23384,23999,24494,24566,24965,25694,27134,27584,28124]) (.leaf [28454,28529,29186,29324,30509,30914,31250,31415,31919,33380,33470,33524])) (.node 38090 (.leaf [33935,33944,34304,34679,34796,35264,35549,36854,37079,37676,37685,38060]) (.leaf [38090,38099,38426,38585,38894,38921]))))

set_option maxRecDepth 100000 in
private def t98 : Tree :=
  (.node 22409 (.node 12310 (.node 6629 (.node 3695 (.node 2921 (.leaf [2339,2420,2429,2435,2570,2585,2606,2660,2714,2834,2879,2905]) (.leaf [2921,2930,3029,3134,3359,3515,3530,3560,3590,3614,3620,3680])) (.node 5000 (.leaf [3695,3785,3929,4031,4145,4228,4619,4694,4769,4784,4910,4949]) (.node 5675 (.leaf [5000,5009,5135,5218,5225,5240,5510,5555,5564,5591,5645,5653]) (.leaf [5675,5710,5713,5900,5915,5969,6065,6134,6380,6419,6431,6620])))) (.node 9104 (.node 7241 (.leaf [6629,6671,6700,6755,6800,6884,6959,7004,7031,7124,7160,7229]) (.node 7798 (.leaf [7241,7250,7256,7310,7331,7370,7619,7700,7730,7739,7775,7790]) (.leaf [7798,7979,8015,8105,8369,8375,8414,8471,8540,8804,8819,9070]))) (.node 10631 (.leaf [9104,9146,9380,9401,9470,9530,9875,9890,9920,10139,10184,10274]) (.node 11690 (.leaf [10631,10691,10700,10946,10964,11054,11129,11195,11384,11480,11510,11684]) (.leaf [11690,11699,11714,11981,12020,12065,12074,12104,12140,12200,12245,12305]))))) (.node 15710 (.node 13715 (.node 13349 (.leaf [12310,12365,12425,12434,12440,12515,12611,12839,13055,13064,13130,13184]) (.leaf [13349,13354,13460,13475,13496,13514,13520,13556,13564,13571,13646,13670])) (.node 14405 (.leaf [13715,13814,13835,13844,14144,14174,14264,14309,14315,14384,14390,14398]) (.node 15239 (.leaf [14405,14459,14560,14585,14639,14669,14744,14804,14834,14876,14960,15209]) (.leaf [15239,15245,15305,15329,15365,15404,15440,15545,15553,15569,15605,15671])))) (.node 18365 (.node 16661 (.leaf [15710,15731,15869,15905,15914,15943,15980,16229,16235,16319,16559,16565]) (.node 17675 (.leaf [16661,16739,16765,16766,16829,17096,17105,17354,17384,17390,17429,17594]) (.leaf [17675,17749,17759,17795,17819,17885,17891,17924,17930,18026,18089,18134]))) (.node 18830 (.leaf [18365,18410,18419,18425,18440,18509,18539,18584,18605,18629,18710,18779]) (.node 21779 (.leaf [18830,18839,18905,18914,18959,18965,19070,19079,19190,19250,19271,21635]) (.leaf [21779,21986,22004,22010,22076,22085,22091,22109,22130,22136,22325,22370])))))) (.node 31640 (.node 26594 (.node 24254 (.node 23045 (.leaf [22409,22424,22640,22670,22679,22708,22724,22760,22769,22799,22865,22895]) (.leaf [23045,23150,23465,23471,23473,23504,23585,23870,24020,24155,24190,24193])) (.node 25031 (.leaf [24254,24311,24314,24320,24374,24410,24455,24463,24551,24569,24770,24914]) (.node 25925 (.leaf [25031,25034,25070,25145,25310,25340,25475,25514,25565,25595,25685,25715]) (.leaf [25925,25979,26045,26129,26143,26144,26285,26294,26309,26456,26531,26534])))) (.node 28694 (.node 27260 (.leaf [26594,26624,26639,26675,26915,26969,27086,27110,27119,27125,27155,27163]) (.node 27686 (.leaf [27260,27365,27380,27449,27455,27509,27524,27530,27545,27590,27614,27629]) (.leaf [27686,27746,27880,28184,28214,28289,28310,28349,28445,28514,28580,28645]))) (.node 29669 (.leaf [28694,28844,29165,29174,29279,29315,29339,29465,29564,29609,29645,29654]) (.node 30359 (.leaf [29669,29774,29795,29831,29834,29885,29968,30005,30224,30260,30290,30335]) (.leaf [30359,30434,30509,30551,30584,30644,30689,30710,30740,31205,31460,31589]))))) (.node 37004 (.node 33890 (.node 32795 (.leaf [31640,32105,32129,32369,32459,32480,32534,32624,32639,32690,32771,32789]) (.node 33359 (.leaf [32795,32804,32816,32861,33020,33029,33041,33050,33056,33095,33119,33140]) (.leaf [33359,33371,33425,33449,33455,33515,33524,33635,33644,33659,33815,33854]))) (.node 34910 (.leaf [33890,34019,34049,34139,34226,34514,34544,34589,34649,34685,34814,34850]) (.node 35908 (.leaf [34910,35099,35210,35255,35549,35594,35636,35780,35846,35855,35870,35879]) (.leaf [35908,35924,36074,36275,36359,36416,36730,36749,36764,36830,36836,36839])))) (.node 39245 (.node 37390 (.leaf [37004,37019,37063,37079,37085,37115,37169,37184,37220,37244,37334,37355]) (.node 38090 (.leaf [37390,37400,37655,37664,37685,37784,37829,37844,37919,37970,37994,38015]) (.leaf [38090,38141,38159,38240,38324,38414,38474,38495,38840,38906,38939,39104]))) (.node 39995 (.leaf [39245,39269,39305,39344,39434,39530,39575,39599,39860,39896,39920,39929]) (.node 40589 (.leaf [39995,40049,40070,40094,40244,40259,40319,40370,40415,40424,40454,40466]) (.leaf [40589,40655,40690,40736])))))))

set_option maxRecDepth 100000 in
private def t99 : Tree :=
  (.node 22048 (.node 10489 (.node 5081 (.node 3836 (.leaf [2330,2414,2426,2575,2624,3029,3116,3374,3419,3449,3659,3776]) (.leaf [3836,3905,3929,3944,4094,4190,4595,4724,4835,4916,4934,5009])) (.node 6899 (.leaf [5081,5180,5219,5240,5519,5705,5741,5924,5969,6179,6380,6839]) (.node 8023 (.leaf [6899,6914,6974,6986,7130,7295,7310,7385,7394,7826,7889,8020]) (.leaf [8023,8189,8210,8276,8369,8510,8846,9169,9770,10139,10259,10330])))) (.node 15539 (.node 11660 (.leaf [10489,10498,10541,11000,11105,11204,11351,11411,11426,11576,11585,11594]) (.node 13676 (.leaf [11660,11996,12014,12104,12329,12478,12524,12584,12641,13181,13340,13633]) (.leaf [13676,13724,13769,13789,14081,14125,14225,14315,14480,14639,14756,14804]))) (.node 16436 (.leaf [15539,15560,15704,15779,15875,15935,15944,15974,15989,16220,16379,16435]) (.node 18629 (.leaf [16436,16739,16850,16934,16946,17036,17450,17681,17891,17969,18005,18446]) (.leaf [18629,18680,18686,18905,18929,18944,19016,19075,21689,21755,21821,21914]))))) (.node 30419 (.node 26008 (.node 23524 (.leaf [22048,22064,22184,22394,22646,22739,22799,22826,22910,23171,23240,23501]) (.leaf [23524,23816,24028,24161,24374,24485,24536,24554,24776,25174,25175,25999])) (.node 27434 (.leaf [26008,26189,26255,26339,26351,26585,26624,26675,26915,27041,27125,27326]) (.node 28805 (.leaf [27434,27485,27494,27611,27614,27755,27770,27823,28250,28520,28640,28646]) (.leaf [28805,28841,29180,29279,29308,29315,29609,29660,29759,29849,30236,30254])))) (.node 34588 (.node 32120 (.leaf [30419,30620,30626,30674,30958,31256,31279,31280,31334,31469,31700,31955]) (.node 33521 (.leaf [32120,32390,32474,32534,32735,32960,33020,33029,33140,33389,33395,33446]) (.leaf [33521,33704,33719,33869,33881,33919,33965,34031,34094,34124,34511,34559]))) (.node 37061 (.leaf [34588,34610,34889,34925,35024,35195,35504,35585,36029,36116,36400,36749]) (.node 39065 (.leaf [37061,37259,37385,37826,37889,38084,38309,38336,38345,38465,38870,38906]) (.leaf [39065,39146,39365,39410,39536,39868,40136,40226,40295,40319,40454,40730]))))))

set_option maxRecDepth 100000 in
private def t100 : Tree :=
  (.node 22249 (.node 11009 (.node 6079 (.node 3740 (.leaf [2339,2381,2750,2779,2785,2944,2950,2953,3359,3374,3539,3610]) (.node 4895 (.leaf [3740,3769,3940,4019,4105,4244,4273,4529,4594,4600,4768,4859]) (.leaf [4895,4904,4930,4933,5089,5263,5584,5755,5831,5920,5969,5996]))) (.node 8395 (.node 7234 (.leaf [6079,6085,6250,6415,6710,6745,6748,6875,6884,6913,6989,7075]) (.leaf [7234,7240,7661,7729,7735,7784,7985,8059,8204,8230,8233,8389])) (.node 9965 (.leaf [8395,8398,8444,8489,8560,8884,8890,9214,9521,9550,9809,9883]) (.leaf [9965,10045,10048,10139,10210,10369,10375,10378,10540,10949,11000,11006])))) (.node 15988 (.node 13394 (.node 11954 (.leaf [11009,11029,11035,11165,11200,11246,11524,11600,11615,11689,11930,11951]) (.leaf [11954,12025,12104,12190,12395,12520,12685,12688,12844,13094,13180,13274])) (.node 14500 (.leaf [13394,13475,13504,13513,13669,13675,13721,13840,14054,14170,14300,14335]) (.leaf [14500,14503,14579,14830,15209,15319,15581,15734,15820,15860,15914,15979]))) (.node 18014 (.node 17054 (.leaf [15988,16280,16289,16318,16409,16474,16480,16648,16694,16813,16940,16975]) (.leaf [17054,17140,17143,17470,17519,17609,17794,17800,17803,17879,17894,17959])) (.node 18955 (.leaf [18014,18044,18104,18454,18463,18506,18530,18539,18551,18590,18790,18949]) (.leaf [18955,19034,19120,19123,19250,21674,21734,21760,21763,21919,21965,22130]))))) (.node 31990 (.node 27335 (.node 24374 (.node 23285 (.leaf [22249,22255,22258,22334,22420,22655,22750,22799,22889,22918,23080,23083]) (.leaf [23285,23375,23404,23410,23549,23834,23975,23990,24161,24164,24209,24235])) (.node 25955 (.leaf [24374,24400,24403,24491,24898,25225,25390,25393,25549,25555,25558,25720]) (.leaf [25955,26050,26380,26519,26539,26545,26548,26704,26710,27014,27116,27199]))) (.node 30004 (.node 28616 (.leaf [27335,27364,27529,27584,27700,27791,27794,27868,28100,28244,28274,28610]) (.leaf [28616,28739,28820,29099,29111,29185,29234,29324,29564,29645,29845,29915])) (.node 31000 (.leaf [30004,30334,30340,30389,30499,30505,30641,30664,30670,30829,30835,30994]) (.leaf [31000,31330,31421,31489,31654,31739,31754,31796,31819,31825,31828,31984])))) (.node 37244 (.node 34931 (.node 33605 (.leaf [31990,32069,32149,32155,32405,32485,32531,32576,32579,32650,32729,33554]) (.leaf [33605,33805,33808,33845,33890,33896,34135,34265,34274,34300,34303,34535])) (.node 36164 (.leaf [34931,35128,35284,35290,35293,35714,35879,36044,36080,36089,36109,36115]) (.leaf [36164,36185,36206,36254,36280,36329,36448,36680,36769,36775,37105,37196]))) (.node 38969 (.node 38095 (.leaf [37244,37270,37273,37349,37400,37435,37438,37765,37924,37930,38069,38089]) (.leaf [38095,38144,38234,38260,38339,38354,38399,38419,38428,38516,38590,38920])) (.node 40078 (.leaf [38969,39244,39253,39389,39409,39415,39494,39574,39910,39989,39995,40075]) (.leaf [40078,40169,40240,40289,40334,40408,40544,40570,40661,40700]))))))

set_option maxRecDepth 100000 in
private def t101 : Tree :=
  (.node 24905 (.node 11384 (.node 4940 (.leaf [2630,2795,2801,2804,3464,3791,3959,4115,4124,4289,4619,4775]) (.node 7745 (.leaf [4940,5111,5600,5765,5774,6095,6269,6434,6755,6764,6929,7421]) (.leaf [7745,7751,7754,8246,8249,8405,8579,9071,9074,9404,10724,11045]))) (.node 16826 (.node 14684 (.leaf [11384,11549,12200,12206,12530,12539,12869,13199,13364,13520,13529,13859]) (.leaf [14684,14840,14846,15014,15344,15509,15665,15671,15674,16004,16499,16655])) (.node 19139 (.leaf [16826,17150,17159,17489,17654,17984,18140,18470,18479,18641,18806,18974]) (.leaf [19139,19304,21770,21779,22265,22439,22925,23264,23591,23594,24251,24416])))) (.node 32999 (.node 27719 (.leaf [24905,24914,25070,25079,25244,25739,26069,26234,26390,26720,27059,27710]) (.node 30524 (.leaf [27719,27884,28544,28700,28865,28874,29204,29369,29525,29690,29864,30029]) (.leaf [30524,30689,31016,31346,31676,31679,32009,32165,32174,32501,32660,32834]))) (.node 37949 (.node 35135 (.leaf [32999,33155,33164,33491,33494,34310,34319,34640,34649,34805,34970,34979]) (.leaf [35135,35144,35309,35639,35804,36455,36464,36794,36959,37115,37124,37454])) (.node 40424 (.leaf [37949,38114,38279,38609,38930,38939,39104,39269,39599,39929,40094,40415]) (.leaf [40424,40589,40745,40751])))))

set_option maxRecDepth 100000 in
private def t102 : Tree :=
  (.node 23591 (.node 12449 (.node 6254 (.node 4055 (.node 3104 (.leaf [2456,2465,2534,2549,2699,2714,2759,2789,2834,3020,3065,3089]) (.leaf [3104,3320,3341,3419,3464,3524,3596,3746,3776,3791,3929,3959])) (.node 4739 (.leaf [4055,4079,4166,4169,4184,4229,4289,4558,4565,4580,4670,4724]) (.node 5801 (.leaf [4739,4835,4916,4940,4946,5090,5480,5519,5609,5635,5645,5654]) (.leaf [5801,5990,6035,6050,6095,6101,6155,6170,6209,6215,6224,6245])))) (.node 9806 (.node 7379 (.leaf [6254,6266,6329,6344,6395,6650,6664,6665,6761,6839,7115,7214]) (.node 8366 (.leaf [7379,7409,7709,7739,7859,7919,8159,8185,8195,8276,8324,8354]) (.leaf [8366,8390,8459,8465,8534,8579,8876,9131,9299,9374,9499,9524]))) (.node 10589 (.leaf [9806,9838,9851,9896,10001,10061,10100,10346,10376,10393,10495,10496]) (.node 11909 (.leaf [10589,11000,11030,11158,11204,11219,11321,11594,11624,11650,11666,11906]) (.leaf [11909,11996,12041,12086,12116,12206,12313,12320,12341,12410,12419,12446]))))) (.node 17024 (.node 14615 (.node 13190 (.leaf [12449,12478,12506,12509,12530,12799,12806,12824,12845,12854,13055,13064]) (.leaf [13190,13199,13229,13241,13550,13571,13589,13835,14084,14096,14119,14306])) (.node 14924 (.leaf [14615,14623,14624,14630,14651,14660,14681,14705,14714,14759,14831,14840]) (.node 15626 (.leaf [14924,14950,14954,14969,15014,15290,15419,15479,15500,15539,15605,15610]) (.leaf [15626,15719,15839,15935,15989,16199,16406,16556,16685,16709,16904,16964])))) (.node 21755 (.node 17966 (.leaf [17024,17069,17090,17111,17159,17384,17390,17590,17644,17696,17780,17870]) (.node 18614 (.leaf [17966,18014,18056,18085,18116,18344,18356,18374,18434,18479,18574,18599]) (.leaf [18614,18710,18839,18860,18866,18965,19010,19048,19130,19289,19301,19304]))) (.node 22378 (.leaf [21755,21770,21776,22016,22046,22061,22064,22109,22211,22303,22334,22349]) (.node 22976 (.leaf [22378,22409,22421,22430,22624,22664,22700,22708,22739,22796,22841,22969]) (.leaf [22976,23000,23008,23029,23195,23204,23234,23420,23459,23486,23501,23549])))))) (.node 32741 (.node 28145 (.node 25475 (.node 24545 (.leaf [23591,23779,23780,23810,23825,23861,23876,23984,24140,24161,24200,24245]) (.leaf [24545,24554,24584,24944,25019,25064,25076,25339,25370,25400,25445,25460])) (.node 26666 (.leaf [25475,25649,25706,25709,26264,26345,26381,26459,26494,26516,26599,26630]) (.node 27500 (.leaf [26666,26684,26726,26990,27026,27089,27104,27155,27194,27350,27440,27446]) (.leaf [27500,27599,27611,27689,27695,27710,27716,27779,27839,27854,27866,27884])))) (.node 30320 (.node 28544 (.leaf [28145,28181,28325,28334,28355,28406,28409,28415,28439,28450,28475,28541]) (.node 29720 (.leaf [28544,28769,29140,29246,29270,29276,29336,29426,29594,29600,29638,29684]) (.leaf [29720,29794,29810,29891,29939,30014,30020,30029,30215,30245,30254,30305]))) (.node 30674 (.leaf [30320,30359,30389,30425,30430,30454,30479,30509,30551,30554,30641,30659]) (.node 32030 (.leaf [30674,30719,30785,30809,31444,31475,31618,31723,31790,31886,31979,31994]) (.leaf [32030,32039,32069,32120,32165,32366,32405,32434,32564,32630,32660,32696]))))) (.node 36770 (.node 34124 (.node 33824 (.leaf [32741,32810,33020,33104,33125,33149,33155,33161,33470,33524,33545,33551]) (.leaf [33824,33850,33860,33929,33935,33965,33974,33980,33988,34010,34031,34115])) (.node 34946 (.leaf [34124,34184,34196,34214,34220,34304,34319,34505,34535,34541,34559,34634]) (.node 35534 (.leaf [34946,35083,35099,35171,35180,35209,35219,35240,35261,35264,35294,35309]) (.leaf [35534,35549,35630,35699,35741,35786,35849,35966,35990,36200,36326,36329])))) (.node 39224 (.node 37229 (.leaf [36770,36823,36845,36854,36869,36914,36959,36989,37079,37106,37115,37199]) (.node 38240 (.leaf [37229,37280,37316,37325,37330,37721,37783,37844,37946,38066,38144,38180]) (.leaf [38240,38276,38383,38579,38795,38834,38876,38909,39089,39131,39161,39209]))) (.node 40030 (.leaf [39224,39230,39299,39311,39313,39380,39575,39590,39839,39866,39965,40025]) (.node 40690 (.leaf [40030,40085,40166,40301,40520,40556,40586,40610,40619,40646,40649,40664]) (.leaf [40690,40709])))))))

set_option maxRecDepth 100000 in
private def t103 : Tree :=
  (.node 18340 (.node 12656 (.leaf [2908,4154,4184,4271,5165,5906,8474,8534,9176,9430,11158,11255]) (.leaf [12656,13061,13565,14165,14749,14890,14984,15709,17069,17114,17861,18019])) (.node 27869 (.leaf [18340,18941,19184,22250,22676,23300,23500,23885,24349,25948,27754,27854]) (.node 35510 (.leaf [27869,29300,29840,29969,30635,31550,32008,33484,33763,33859,34229,34304]) (.leaf [35510,35606,36004,36073,37100,39175,39964,40693]))))

set_option maxRecDepth 100000 in
private def t104 : Tree :=
  (.node 31655 (.leaf [5090,7784,9515,11360,14660,14744,15734,18554,24890,26594,27200,29654]) (.leaf [31655,33779,38495]))

set_option maxRecDepth 100000 in
private def t105 : Tree :=
  (.node 21806 (.leaf [2519,2531,3454,4574,4736,6973,8981,9044,9829,11294,13459,17636]) (.node 37760 (.leaf [21806,22655,23524,24860,24899,25339,29105,29299,32599,34781,36790,36793]) (.leaf [37760,38155])))

set_option maxRecDepth 100000 in
private def t106 : Tree :=
  (.leaf [3080,8321,15905,34136,38891,38894,39179])

set_option maxRecDepth 100000 in
private def t107 : Tree :=
  (.node 23159 (.node 12190 (.node 5009 (.leaf [2339,2360,2669,2785,3374,3416,3539,3701,3749,4565,4694,4805]) (.node 7735 (.leaf [5009,5165,5260,5729,5840,6059,6131,6989,7046,7160,7408,7649]) (.leaf [7735,8114,9269,9950,9959,10130,10210,10949,11459,11936,11990,12028]))) (.node 15236 (.leaf [12190,12329,12425,12605,12656,13061,13094,13394,13580,13754,14135,14375]) (.node 18884 (.leaf [15236,15410,15464,15649,16289,16394,17390,17435,17444,17965,18425,18784]) (.leaf [18884,19004,19199,21686,21925,22169,22676,22679,22724,22799,22835,22909])))) (.node 32060 (.node 27131 (.leaf [23159,23324,23381,23480,23546,23575,24559,25031,25274,25355,25475,26099]) (.node 29845 (.leaf [27131,27506,27581,27700,27770,27859,28070,28286,28499,29270,29750,29819]) (.leaf [29845,29848,29894,30251,30584,30599,30635,30644,30884,30905,31379,31874]))) (.node 35855 (.leaf [32060,32390,32485,32488,32900,33074,33808,33935,34040,34514,34544,34604]) (.node 39253 (.leaf [35855,35864,36251,36374,36866,36943,37031,37154,37340,38174,38564,38914]) (.leaf [39253,39299,40049,40319,40405,40454])))))

set_option maxRecDepth 100000 in
private def t108 : Tree :=
  (.node 22655 (.node 9974 (.node 5141 (.leaf [2420,2495,2915,3029,3485,3746,4016,4076,4670,4691,4933,5069]) (.node 7616 (.leaf [5141,5144,5225,5516,5561,5639,5999,6224,6409,7001,7151,7316]) (.leaf [7616,7738,7781,7784,7991,8135,8150,8369,9269,9470,9755,9956]))) (.node 14824 (.node 12611 (.leaf [9974,10045,10586,10631,10916,11444,11666,12236,12284,12449,12514,12599]) (.leaf [12611,12755,13091,13154,13229,13504,13805,13814,14090,14306,14665,14714])) (.node 17143 (.leaf [14824,14833,15319,15328,15530,15734,15890,16385,16739,16775,17060,17105]) (.leaf [17143,17441,17635,17705,17771,18599,18701,18881,21995,22001,22055,22334])))) (.node 31654 (.node 25364 (.leaf [22655,22715,22829,22841,23294,24403,24559,24895,24980,25199,25265,25271]) (.node 28454 (.leaf [25364,25685,25691,25976,26129,26291,26713,27034,27254,27440,27446,28100]) (.leaf [28454,28565,28610,28769,28775,29515,29518,29594,29810,30215,30389,30508]))) (.node 37199 (.node 34226 (.leaf [31654,31709,31790,31799,32360,32951,33359,33386,33566,33854,34010,34205]) (.leaf [34226,34931,35006,35870,35876,35915,35990,36194,36206,36280,36680,36778])) (.node 39341 (.leaf [37199,37235,37310,37319,37400,37736,38306,38590,38999,39059,39134,39299]) (.leaf [39341,39455,39500,39509,39554,39794,39824,40040,40154,40408,40481,40499])))))

set_option maxRecDepth 100000 in
private def t109 : Tree :=
  (.node 22739 (.node 12070 (.leaf [2441,2759,2848,2930,3619,3979,6065,6754,7664,8021,8779,10468]) (.leaf [12070,12370,12845,13319,15494,15550,15575,17155,18095,18440,19124,19204])) (.node 33476 (.leaf [22739,25315,25706,26635,26954,27659,28784,29959,30674,30715,32699,33134]) (.leaf [33476,34559,35998,36896,38249,38351,38480,38879,39149])))

set_option maxRecDepth 100000 in
private def t110 : Tree :=
  (.node 26450 (.leaf [2786,3905,4145,5189,5669,8471,11504,14471,21899,23129,24776,26306]) (.leaf [26450,31244,32450,34844]))

set_option maxRecDepth 100000 in
private def t111 : Tree :=
  (.node 22265 (.node 11189 (.node 5906 (.node 3494 (.node 2825 (.leaf [2330,2369,2444,2474,2519,2578,2591,2594,2630,2690,2735,2795]) (.leaf [2825,2864,2870,2905,2909,3029,3073,3101,3320,3371,3455,3464])) (.node 4228 (.leaf [3494,3575,3584,3590,3599,3779,3845,3854,3941,3956,3959,4085]) (.node 5540 (.leaf [4228,4265,4505,4555,4601,4679,4820,4828,4949,5060,5069,5519]) (.leaf [5540,5594,5654,5680,5705,5713,5720,5765,5795,5810,5840,5870])))) (.node 7805 (.node 6725 (.leaf [5906,5921,5936,5960,5980,6170,6215,6266,6335,6389,6629,6665]) (.node 7145 (.leaf [6725,6740,6835,6926,6950,6995,7025,7040,7049,7055,7094,7115]) (.leaf [7145,7154,7169,7195,7199,7250,7334,7610,7640,7706,7784,7790]))) (.node 8369 (.leaf [7805,7874,7919,7964,8015,8039,8060,8066,8075,8210,8300,8360]) (.node 9899 (.leaf [8369,8515,8546,8885,9035,9065,9140,9335,9395,9440,9508,9791]) (.leaf [9899,10031,10085,10250,10379,10496,10520,10694,10949,11039,11054,11096]))))) (.node 15734 (.node 14120 (.node 12044 (.leaf [11189,11240,11255,11330,11426,11428,11585,11615,11669,11975,11980,11990]) (.node 13199 (.leaf [12044,12155,12284,12446,12470,12530,12590,12650,12725,12779,13064,13184]) (.leaf [13199,13229,13391,13415,13529,13565,13633,13721,13769,13844,14066,14090]))) (.node 14563 (.leaf [14120,14144,14180,14285,14290,14330,14390,14456,14459,14486,14501,14555]) (.node 15299 (.leaf [14563,14593,14630,14660,14675,14840,14849,14975,15230,15245,15251,15284]) (.leaf [15299,15335,15344,15365,15440,15535,15539,15569,15611,15650,15665,15710])))) (.node 18335 (.node 16640 (.leaf [15734,15740,15749,15839,16205,16213,16244,16334,16436,16460,16490,16619]) (.node 17525 (.leaf [16640,16700,16736,16739,16765,16781,16850,16903,16979,17030,17450,17486]) (.leaf [17525,17585,17654,17795,17801,17861,17885,17915,17960,17975,18131,18134]))) (.node 18905 (.leaf [18335,18380,18434,18446,18479,18530,18545,18704,18770,18785,18866,18875]) (.node 21709 (.leaf [18905,18914,18944,19076,19085,19094,19169,19175,19183,19265,21635,21665]) (.leaf [21709,21779,21800,21911,21986,22019,22064,22070,22160,22175,22235,22250])))))) (.node 31556 (.node 26189 (.node 23465 (.node 22925 (.leaf [22265,22310,22318,22348,22430,22436,22634,22679,22736,22745,22829,22865]) (.leaf [22925,22994,23000,23038,23039,23165,23203,23204,23210,23264,23306,23360])) (.node 24320 (.leaf [23465,23489,23555,23825,23879,23915,24089,24110,24125,24193,24209,24254]) (.node 25205 (.leaf [24320,24448,24485,24520,24545,24580,24800,24806,24935,24950,24958,25145]) (.leaf [25205,25295,25316,25339,25385,25484,25631,25724,25964,26024,26069,26144])))) (.node 28769 (.node 26936 (.leaf [26189,26210,26294,26330,26338,26465,26525,26534,26540,26636,26699,26729]) (.node 27875 (.leaf [26936,26998,27050,27059,27245,27335,27500,27521,27590,27596,27649,27860]) (.leaf [27875,28115,28280,28289,28325,28439,28514,28520,28544,28574,28586,28655]))) (.node 29795 (.leaf [28769,28835,29200,29204,29225,29300,29420,29570,29585,29645,29699,29720]) (.node 30515 (.leaf [29795,29803,29834,29849,29965,29966,30215,30254,30290,30298,30314,30389]) (.leaf [30515,30644,30665,30680,30686,30719,30824,30950,30971,31211,31250,31325]))))) (.node 36035 (.node 33760 (.node 32615 (.leaf [31556,31625,31709,31805,31835,31844,31979,32009,32039,32369,32441,32600]) (.node 33056 (.leaf [32615,32654,32669,32714,32720,32735,32744,32765,32770,32834,32975,33041]) (.leaf [33056,33095,33389,33449,33455,33461,33485,33491,33493,33530,33635,33644]))) (.node 34544 (.leaf [33760,33779,33806,33809,33824,33881,33959,34010,34130,34145,34514,34520]) (.node 35309 (.leaf [34544,34588,34640,34685,34691,34700,34715,34835,34961,35075,35111,35294]) (.leaf [35309,35585,35591,35621,35636,35660,35740,35789,35801,35846,35936,35960])))) (.node 38270 (.node 36959 (.leaf [36035,36073,36074,36170,36299,36695,36701,36725,36730,36761,36830,36869]) (.node 37670 (.leaf [36959,36980,37010,37025,37070,37115,37220,37250,37265,37330,37331,37454]) (.leaf [37670,37685,37715,37723,37805,37889,37925,37940,38060,38081,38189,38240]))) (.node 39461 (.leaf [38270,38414,38924,38939,39050,39059,39134,39205,39239,39245,39269,39305]) (.node 40286 (.leaf [39461,39509,39535,39790,39800,39824,39956,40034,40124,40190,40198,40250]) (.leaf [40286,40394,40574,40633,40693])))))))

set_option maxRecDepth 100000 in
private def t112 : Tree :=
  (.node 17729 (.leaf [3434,3505,4256,4720,4904,6629,6869,7825,11954,13844,15569,16903]) (.node 27763 (.leaf [17729,18145,18838,19235,21674,21970,23309,24050,24074,25639,26144,27574]) (.leaf [27763,28169,29834,30959,32570,33449,34784,37769,38486])))

set_option maxRecDepth 100000 in
private def t113 : Tree :=
  (.node 26219 (.node 6884 (.leaf [2459,2714,3074,3089,3344,3359,4094,4604,4769,4826,6134,6659]) (.node 15914 (.leaf [6884,7064,7739,8294,8324,8954,11354,11684,13724,13829,15479,15629]) (.leaf [15914,16274,17399,17519,17759,18854,21710,22319,22679,23200,24854,25514]))) (.node 35609 (.leaf [26219,27599,28184,29759,29804,29825,30464,30644,33104,33404,34139,34544]) (.node 40520 (.leaf [35609,36254,37109,37349,37664,38804,39014,39164,39584,39884,39974,40364]) (.leaf [40520,40559]))))

set_option maxRecDepth 100000 in
private def t114 : Tree :=
  (.node 28100 (.node 17968 (.leaf [4264,6170,6296,6739,8224,8563,10121,12358,12650,12734,15530,17771]) (.leaf [17968,18793,19199,21928,22414,23156,24275,24320,25316,25384,25634,27290])) (.node 36775 (.leaf [28100,29894,30343,30829,31865,33148,33350,33386,33395,35051,35779,36374]) (.node 38263 (.leaf [36775,37105,37264,37270,37435,37685,37765,37895,37930,38095,38254,38260]) (.leaf [38263,38564,38590,39088,39170,39574]))))

set_option maxRecDepth 100000 in
private def t115 : Tree :=
  (.node 33884 (.leaf [2711,5096,6290,12761,13604,16859,22835,23051,26921,27179,29519,30740]) (.leaf [33884]))

set_option maxRecDepth 100000 in
private def t116 : Tree :=
  (.node 39260 (.leaf [2960,8075,14345,16490,25400,27380,28706,31340,32495,33485,38939,39104]) (.leaf [39260,39269,39599,39929,40094,40424,40589]))

set_option maxRecDepth 100000 in
private def t117 : Tree :=
  (.node 19214 (.node 9809 (.node 6659 (.leaf [2459,2474,2519,2714,3374,3920,4010,4244,4814,4934,5564,6215]) (.leaf [6659,6671,6914,7064,7094,7739,7856,8345,8360,8489,9449,9800])) (.node 14735 (.leaf [9809,10949,11939,11975,12014,12401,12425,13139,14065,14069,14150,14555]) (.leaf [14735,14909,14969,15365,15629,15974,16274,16334,16736,17144,17804,18836]))) (.node 30224 (.node 27575 (.leaf [19214,19289,21689,22004,23470,23474,24029,24209,25031,25475,26339,26924]) (.leaf [27575,27686,27749,27779,27824,28124,28424,29651,29825,29855,29939,29984])) (.node 36026 (.leaf [30224,31391,31826,32114,32474,33056,33140,33404,33430,34184,34289,35504]) (.node 39254 (.leaf [36026,36041,36065,36200,36434,37754,38141,38300,38390,38594,38849,39044]) (.leaf [39254,39899,40528,40565])))))

set_option maxRecDepth 100000 in
private def t118 : Tree :=
  (.node 16483 (.leaf [3118,3445,3769,4933,7405,9220,10534,12028,12844,12853,13669,15484]) (.leaf [16483,19285,22915,23413,24559,25219,26053,26374,31828,33634,40399]))

set_option maxRecDepth 100000 in
private def t119 : Tree :=
  (.node 26564 (.leaf [3134,3626,4616,6260,8414,8570,12536,14519,16829,19136,22271,22436]) (.leaf [26564,28865,30515,31505,33659,35636,37115]))

set_option maxRecDepth 100000 in
private def t120 : Tree :=
  (.node 17855 (.node 12208 (.leaf [2410,2780,5488,6035,6860,7721,7909,8518,9866,11015,11575,11653]) (.leaf [12208,12245,13400,15694,15778,15838,15881,15980,16699,17429,17444,17854])) (.node 28249 (.leaf [17855,17884,22309,22648,23375,24154,24230,24949,25939,25969,26465,27790]) (.node 36170 (.leaf [28249,28705,29165,30494,32045,32410,32608,34121,34955,35624,35908,36043]) (.leaf [36170,37004,37034,38374,38849,39254,40363,40423,40624]))))

set_option maxRecDepth 100000 in
private def t121 : Tree :=
  (.node 17114 (.leaf [3566,4154,6080,8150,8474,9830,9956,10430,12176,12410,14984,16481]) (.node 33920 (.leaf [17114,18551,18995,19184,23375,24850,25265,27101,27650,27869,29645,29969]) (.leaf [33920,34040,34229,35666,36238,36260,40046,40310,40565])))

set_option maxRecDepth 100000 in
private def t122 : Tree :=
  (.node 23495 (.node 9880 (.leaf [2429,2614,2785,3775,3854,5098,6253,7004,8059,8560,8816,9026]) (.leaf [9880,10045,11038,12019,12440,14989,15319,15988,17794,18463,22090,22420])) (.node 40078 (.leaf [23495,24800,26383,27199,33148,33973,35119,35779,38089,38914,39134,39824]) (.leaf [40078])))

set_option maxRecDepth 100000 in
private def t123 : Tree :=
  (.node 21919 (.leaf [2381,2449,5021,6875,7234,9806,10256,11165,14735,15911,16940,18041]) (.node 35585 (.leaf [21919,22880,24200,24491,28121,28235,29651,30004,30431,31324,33139,33896]) (.leaf [35585,35756,38165])))

set_option maxRecDepth 100000 in
private def t124 : Tree :=
  (.node 22799 (.leaf [4505,4595,5009,6830,8804,11240,12020,12329,13670,14141,16475,18131]) (.leaf [22799,23216,25220,26285,26375,28280,31820,31895,33935]))

set_option maxRecDepth 100000 in
private def t125 : Tree :=
  (.node 19301 (.leaf [2639,4124,6095,6266,7424,8249,9896,12206,13190,14681,16499,17816]) (.node 35966 (.leaf [19301,21776,22430,24245,25400,26726,27710,28205,28541,30020,32660,32999]) (.leaf [35966,37280])))

set_option maxRecDepth 100000 in
private def t126 : Tree :=
  (.node 29570 (.node 14614 (.leaf [2369,2789,3730,4760,5249,7049,7190,7724,9259,10654,11681,13099]) (.leaf [14614,15449,16244,16541,21929,22864,22924,23066,23173,24844,26699,29239])) (.node 36095 (.leaf [29570,29803,30454,30830,30853,31259,32654,32764,33044,34024,34934,35216]) (.leaf [36095,36689,36905])))

set_option maxRecDepth 100000 in
private def t127 : Tree :=
  (.node 28499 (.node 14144 (.leaf [2534,2711,3914,5189,6085,7379,7829,8300,12650,13094,13274,13814]) (.leaf [14144,15209,16904,18044,18389,21899,22679,26129,26294,27014,27584,28244])) (.node 38399 (.leaf [28499,29774,30644,31244,31904,32369,32729,33359,34544,34844,35174,36044]) (.leaf [38399,38969,39494,40544])))

set_option maxRecDepth 100000 in
private def t128 : Tree :=
  (.leaf [2546,6950,10700,13265,16775,36680])

set_option maxRecDepth 100000 in
private def t129 : Tree :=
  (.leaf [3835,10165,15275,27103,39365,40136])

set_option maxRecDepth 100000 in
private def t130 : Tree :=
  (.leaf [3449,23330])

set_option maxRecDepth 100000 in
private def t131 : Tree :=
  (.node 17786 (.node 7121 (.leaf [2765,2936,2966,3425,5051,5540,5576,5675,5720,6659,6866,6950]) (.node 13829 (.leaf [7121,7220,7691,9356,9761,11096,11285,11456,13235,13394,13415,13586]) (.leaf [13829,14096,14230,15320,15620,15629,15830,16226,17450,17465,17609,17756]))) (.node 32704 (.node 26915 (.leaf [17786,17816,18854,22085,22256,22895,23854,24896,24965,26219,26345,26516]) (.leaf [26915,27080,28151,28175,28190,28205,29099,29156,29804,31415,31814,32173])) (.node 37364 (.leaf [32704,32801,33401,33404,33545,34130,34909,35740,35855,36284,37061,37091]) (.leaf [37364,39791,40033,40624]))))

set_option maxRecDepth 100000 in
private def t132 : Tree :=
  (.leaf [4888])

set_option maxRecDepth 100000 in
private def t133 : Tree :=
  (.leaf [28850])

set_option maxRecDepth 100000 in
private def t134 : Tree :=
  (.leaf [14540,15296,21854,26050,29261,31304,32414,34874,35171,36659,37895])

set_option maxRecDepth 100000 in
private def t135 : Tree :=
  (.node 24539 (.node 9779 (.leaf [2579,2684,2909,3029,3590,5474,6959,7196,7304,7805,8369,9116]) (.node 16229 (.leaf [9779,10469,11024,11114,11314,13334,13625,13754,14834,15299,15305,15791]) (.leaf [16229,16859,17714,17891,18884,19019,21824,22256,23399,23855,24194,24281]))) (.node 35114 (.node 30821 (.leaf [24539,26099,26639,27044,27614,28079,28085,28814,29315,29411,29470,29819]) (.leaf [30821,31004,31289,31415,32624,32744,32771,32870,33029,34724,34949,35036])) (.node 40304 (.leaf [35114,35780,36779,37739,37805,37934,38548,38834,39089,39224,39569,39839]) (.leaf [40304,40529]))))

set_option maxRecDepth 100000 in
private def t136 : Tree :=
  (.node 18920 (.node 13424 (.leaf [2449,3769,3943,6656,8224,8233,8563,9388,9476,9883,11203,11698]) (.leaf [13424,14494,15484,16235,16813,17375,17470,17564,17675,17765,18619,18793])) (.node 27785 (.leaf [18920,21928,21974,22019,22249,22414,23404,24035,24155,25054,25934,26539]) (.node 37691 (.leaf [27785,29159,30013,30314,30343,31333,32983,33139,34294,34624,35045,36439]) (.leaf [37691,38098,38254,38345,39244,39583,40160]))))

set_option maxRecDepth 100000 in
private def t137 : Tree :=
  (.node 29894 (.leaf [5726,8195,10415,14750,16406,16685,16880,18425,19199,23150,27086,29810]) (.leaf [29894,31330,33551,36374,38428,38564,40325]))

set_option maxRecDepth 100000 in
private def t138 : Tree :=
  (.leaf [5095,11365,14665,24895,27205,31660,34633])

set_option maxRecDepth 100000 in
private def t139 : Tree :=
  (.node 27545 (.leaf [2465,2630,4940,8075,9395,10055,12041,14840,15665,16490,23915,24410]) (.leaf [27545,31670,31835,33485,35306,36950,39920]))

set_option maxRecDepth 100000 in
private def t140 : Tree :=
  (.leaf [17819,23429,28214,31019,34814,37784])

set_option maxRecDepth 100000 in
private def t141 : Tree :=
  (.node 22339 (.node 11549 (.node 5969 (.leaf [2339,2519,2954,3584,4064,4256,4565,4574,4841,4889,4934,5774]) (.leaf [5969,6764,6989,7169,7619,8129,9206,9359,9449,10940,11291,11294])) (.node 14819 (.leaf [11549,12014,12104,12404,12530,13076,13139,13199,13490,13754,13859,14669]) (.node 17729 (.leaf [14819,15305,15335,15404,15536,15605,15674,15880,16289,16790,17344,17474]) (.leaf [17729,17801,17924,18479,18524,18869,18884,18974,21635,21689,21749,22016])))) (.node 34850 (.node 26714 (.leaf [22339,23264,23309,23900,24029,24206,24374,24974,25076,26051,26099,26234]) (.node 29864 (.leaf [26714,27629,28115,28169,28424,28544,29141,29299,29339,29639,29729,29819]) (.leaf [29864,30305,30749,30959,32009,32579,32771,32831,33119,33371,33494,34784]))) (.node 37949 (.leaf [34850,35114,35144,35309,35669,36731,36959,37094,37390,37769,37904,37934]) (.node 40034 (.leaf [37949,38150,38870,38924,39059,39134,39146,39239,39314,39509,39824,40031]) (.leaf [40034,40385,40394,40574])))))

set_option maxRecDepth 100000 in
private def t142 : Tree :=
  (.leaf [9559,13259,14645,19049,22979,26924,27433,28829,29306,30794,35774,38264])

set_option maxRecDepth 100000 in
private def t143 : Tree :=
  (.node 32531 (.leaf [2516,3350,5585,6881,11186,11900,13271,21881,23981,26216,27005,31310]) (.leaf [32531,33395]))

set_option maxRecDepth 100000 in
private def t144 : Tree :=
  (.leaf [2915,6085,7991,13145,14500,29353,32809,38920])

set_option maxRecDepth 100000 in
private def t145 : Tree :=
  (.leaf [5591,7865,15746,22010])

set_option maxRecDepth 100000 in
private def t146 : Tree :=
  (.leaf [10550,13199,18479,28544])

set_option maxRecDepth 100000 in
private def t147 : Tree :=
  (.node 40694 (.leaf [6404,9775,19169,22045,23579,32084,36419,38504,40619,40634,40649,40664]) (.leaf [40694,40709,40724,40739]))

set_option maxRecDepth 100000 in
private def t148 : Tree :=
  (.leaf [2549,3776,7409])

set_option maxRecDepth 100000 in
private def t149 : Tree :=
  (.node 22715 (.leaf [3371,4264,4691,7729,10301,11495,11689,13259,13724,15455,18929,19049]) (.node 32479 (.leaf [22715,23083,25151,25520,26924,28829,29315,29759,29839,30266,30499,31535]) (.leaf [32479,33071,35051,37859,37895,40490])))

set_option maxRecDepth 100000 in
private def t150 : Tree :=
  (.leaf [2779,10048])

set_option maxRecDepth 100000 in
private def t151 : Tree :=
  (.leaf [4115])

set_option maxRecDepth 100000 in
private def t152 : Tree :=
  (.node 26354 (.node 14210 (.leaf [2921,2999,4079,4694,5069,8159,8309,10940,11450,13319,13436,14099]) (.leaf [14210,16445,16784,17519,17549,17729,17879,22724,22829,23578,24206,26015])) (.node 33569 (.leaf [26354,26954,28169,28601,28784,29069,29234,30584,31709,32399,32699,32906]) (.leaf [33569,34019,34514,36209,36254,37349,37409,38825,39221,39244])))

set_option maxRecDepth 100000 in
private def t153 : Tree :=
  (.leaf [3044,7825,8399,13790,16799,18145,21970,24298,29741,33599])

set_option maxRecDepth 100000 in
private def t154 : Tree :=
  (.leaf [27868])

set_option maxRecDepth 100000 in
private def t155 : Tree :=
  (.leaf [13604,16859,27179,30671,33884,34550])

set_option maxRecDepth 100000 in
private def t156 : Tree :=
  (.leaf [5275,17135,24025,27761,34250,34286,39130])

set_option maxRecDepth 100000 in
private def t157 : Tree :=
  (.leaf [3995,5225,7400,10271,11600,13730,15935,25505,31945,33065,35165,37415])

set_option maxRecDepth 100000 in
private def t158 : Tree :=
  (.leaf [3943,5849,16715,22229,31409,33611,33964,35999])

set_option maxRecDepth 100000 in
private def t159 : Tree :=
  (.leaf [2501,4676,9026,17561,22625,24800,29150])

set_option maxRecDepth 100000 in
private def t160 : Tree :=
  (.leaf [14714,18599,29594,35954,37199])

set_option maxRecDepth 100000 in
private def t161 : Tree :=
  (.leaf [3461])

set_option maxRecDepth 100000 in
private def t162 : Tree :=
  (.node 23240 (.leaf [4085,5741,6125,6659,8315,8353,9835,13829,14615,14705,15629,18845]) (.node 40355 (.leaf [23240,25505,25565,26219,27590,27598,29750,31910,33404,34130,36245,39971]) (.leaf [40355])))

set_option maxRecDepth 100000 in
private def t163 : Tree :=
  (.leaf [4600,12025,13675,16480,18124,25225,26380,31825,40738])

set_option maxRecDepth 100000 in
private def t164 : Tree :=
  (.leaf [6269,13691,17489,22439,27215,30524,35639,37124])

set_option maxRecDepth 100000 in
private def t165 : Tree :=
  (.leaf [16933,23135])

set_option maxRecDepth 100000 in
private def t166 : Tree :=
  (.node 40454 (.leaf [6085,6739,12190,14500,17140,17968,24235,26710,31330,38920,40049,40319]) (.leaf [40454]))

set_option maxRecDepth 100000 in
private def t167 : Tree :=
  (.leaf [4904,11954,21674,23834,32155])

set_option maxRecDepth 100000 in
private def t168 : Tree :=
  (.leaf [5774,11549,13199,18479,23264,26396,28544,32009,32495,35309,36959])

set_option maxRecDepth 100000 in
private def t169 : Tree :=
  (.leaf [9455,13715,14591,19040,24485,27665,27700])

set_option maxRecDepth 100000 in
private def t170 : Tree :=
  (.leaf [8945,13399,31453])

set_option maxRecDepth 100000 in
private def t171 : Tree :=
  (.leaf [38420])

set_option maxRecDepth 100000 in
private def t172 : Tree :=
  (.leaf [35074])

set_option maxRecDepth 100000 in
private def t173 : Tree :=
  (.leaf [4484,7655,8984,11279,24869])

set_option maxRecDepth 100000 in
private def t174 : Tree :=
  (.leaf [6005,10543])

set_option maxRecDepth 100000 in
private def t175 : Tree :=
  (.leaf [5584,13513])

set_option maxRecDepth 100000 in
private def t176 : Tree :=
  (.leaf [18140])

set_option maxRecDepth 100000 in
private def t177 : Tree :=
  (.leaf [8444,14999,17054,19244,27794,29999,34274,38489])

set_option maxRecDepth 100000 in
private def t178 : Tree :=
  (.leaf [11359,13265,27208])

set_option maxRecDepth 100000 in
private def t179 : Tree :=
  (.leaf [23420])

set_option maxRecDepth 100000 in
private def t180 : Tree :=
  (.leaf [30664])

set_option maxRecDepth 100000 in
private def t181 : Tree :=
  (.leaf [14659])

set_option maxRecDepth 100000 in
private def t182 : Tree :=
  (.leaf [23504,32129,36359,38474])

set_option maxRecDepth 100000 in
private def t183 : Tree :=
  (.leaf [38425])

set_option maxRecDepth 100000 in
private def t184 : Tree :=
  (.leaf [40754])

set_option maxRecDepth 100000 in
private def tree (r : ℕ) : Tree :=
  if r < 1709329425709598000378490847547043179 then
    if r < 1080018878026656027 then
      if r < 2703077672923 then
        if r < 344201441 then
          if r < 2765467 then
            if r < 4049 then
              if r < 683 then
                if r = 3 then t0 else .nil
              else
                if r = 683 then t1 else .nil
            else
              if r < 85009 then
                if r = 4049 then t2 else .nil
              else
                if r < 255027 then
                  if r = 85009 then t3 else .nil
                else
                  if r = 255027 then t4 else .nil
          else
            if r < 31797547 then
              if r < 2796203 then
                if r = 2765467 then t5 else .nil
              else
                if r < 8296401 then
                  if r = 2796203 then t6 else .nil
                else
                  if r = 8296401 then t7 else .nil
            else
              if r < 58061147 then
                if r = 31797547 then t8 else .nil
              else
                if r < 95392641 then
                  if r = 58061147 then t9 else .nil
                else
                  if r = 95392641 then t10 else .nil
        else
          if r < 81776791273 then
            if r < 11321825947 then
              if r < 1909806649 then
                if r = 344201441 then t11 else .nil
              else
                if r < 5729419947 then
                  if r = 1909806649 then t12 else .nil
                else
                  if r = 5729419947 then t13 else .nil
            else
              if r < 21717724601 then
                if r = 11321825947 then t14 else .nil
              else
                if r < 33965477841 then
                  if r = 21717724601 then t15 else .nil
                else
                  if r = 33965477841 then t16 else .nil
          else
            if r < 237702420827 then
              if r < 128748267803 then
                if r = 81776791273 then t17 else .nil
              else
                if r < 235089584203 then
                  if r = 128748267803 then t18 else .nil
                else
                  if r = 235089584203 then t19 else .nil
            else
              if r < 245330373819 then
                if r = 237702420827 then t20 else .nil
              else
                if r < 705268752609 then
                  if r = 245330373819 then t21 else .nil
                else
                  if r = 705268752609 then t22 else .nil
      else
        if r < 1846202050606409 then
          if r < 88912396314041 then
            if r < 8109233018769 then
              if r < 7732807121801 then
                if r = 2703077672923 then t23 else .nil
              else
                if r = 7732807121801 then t24 else .nil
            else
              if r < 55853548439459 then
                if r = 8109233018769 then t25 else .nil
              else
                if r < 87935066909449 then
                  if r = 55853548439459 then t26 else .nil
                else
                  if r = 87935066909449 then t27 else .nil
          else
            if r < 331114227864377 then
              if r < 162350753424841 then
                if r = 88912396314041 then t28 else .nil
              else
                if r < 263805200728347 then
                  if r = 162350753424841 then t29 else .nil
                else
                  if r = 263805200728347 then t30 else .nil
            else
              if r < 487052260274523 then
                if r = 331114227864377 then t31 else .nil
              else
                if r < 962457101928523 then
                  if r = 487052260274523 then t32 else .nil
                else
                  if r = 962457101928523 then t33 else .nil
        else
          if r < 182181500047470009 then
            if r < 10944761497665227 then
              if r < 2887371305785569 then
                if r = 1846202050606409 then t34 else .nil
              else
                if r < 6951763249326457 then
                  if r = 2887371305785569 then t35 else .nil
                else
                  if r = 6951763249326457 then t36 else .nil
            else
              if r < 20855289747979371 then
                if r = 10944761497665227 then t37 else .nil
              else
                if r < 60727166682490003 then
                  if r = 20855289747979371 then t38 else .nil
                else
                  if r = 60727166682490003 then t39 else .nil
          else
            if r < 360006292675552009 then
              if r < 226151017631369491 then
                if r = 182181500047470009 then t40 else .nil
              else
                if r < 228664509087936419 then
                  if r = 226151017631369491 then t41 else .nil
                else
                  if r = 228664509087936419 then t42 else .nil
            else
              if r < 657358200617181209 then
                if r = 360006292675552009 then t43 else .nil
              else
                if r < 678453052894108473 then
                  if r = 657358200617181209 then t44 else .nil
                else
                  if r = 678453052894108473 then t45 else .nil
    else
      if r < 663147055959992204402937 then
        if r < 925862597297054560531 then
          if r < 7800904092037221993 then
            if r < 4748054299289970131 then
              if r < 2600301364012407331 then
                if r = 1080018878026656027 then t46 else .nil
              else
                if r = 2600301364012407331 then t47 else .nil
            else
              if r < 7475272102905350041 then
                if r = 4748054299289970131 then t48 else .nil
              else
                if r < 7558353898260311369 then
                  if r = 7475272102905350041 then t49 else .nil
                else
                  if r = 7558353898260311369 then t50 else .nil
          else
            if r < 156177859707060574177 then
              if r < 22425816308716050123 then
                if r = 7800904092037221993 then t51 else .nil
              else
                if r < 28147689396522824393 then
                  if r = 22425816308716050123 then t52 else .nil
                else
                  if r = 28147689396522824393 then t53 else .nil
            else
              if r < 245884297897402022147 then
                if r = 156177859707060574177 then t54 else .nil
              else
                if r < 468533579121181722531 then
                  if r = 245884297897402022147 then t55 else .nil
                else
                  if r = 468533579121181722531 then t56 else .nil
        else
          if r < 19224871857825089060419 then
            if r < 5162355712511792665027 then
              if r < 1776005831620474207073 then
                if r = 925862597297054560531 then t57 else .nil
              else
                if r < 2777587791891163681593 then
                  if r = 1776005831620474207073 then t58 else .nil
                else
                  if r = 2777587791891163681593 then t59 else .nil
            else
              if r < 10528620222886237283219 then
                if r = 5162355712511792665027 then t60 else .nil
              else
                if r < 15487067137535377995081 then
                  if r = 10528620222886237283219 then t61 else .nil
                else
                  if r = 15487067137535377995081 then t62 else .nil
          else
            if r < 57674615573475267181257 then
              if r < 19438541253056387042771 then
                if r = 19224871857825089060419 then t63 else .nil
              else
                if r < 30603774934056000733081 then
                  if r = 19438541253056387042771 then t64 else .nil
                else
                  if r = 30603774934056000733081 then t65 else .nil
            else
              if r < 221049018653330734800979 then
                if r = 57674615573475267181257 then t66 else .nil
              else
                if r < 632364153953888264842673 then
                  if r = 221049018653330734800979 then t67 else .nil
                else
                  if r = 632364153953888264842673 then t68 else .nil
      else
        if r < 4966072834394664839240143819 then
          if r < 21573142836693900193315731 then
            if r < 7270970474955585416164193 then
              if r < 7191047612231300064438577 then
                if r = 663147055959992204402937 then t69 else .nil
              else
                if r = 7191047612231300064438577 then t70 else .nil
            else
              if r < 13276523675837512350212593 then
                if r = 7270970474955585416164193 then t71 else .nil
              else
                if r < 20902378279960248500694323 then
                  if r = 13276523675837512350212593 then t72 else .nil
                else
                  if r = 20902378279960248500694323 then t73 else .nil
          else
            if r < 150976479740224891869068657 then
              if r < 39829571027512537050637779 then
                if r = 21573142836693900193315731 then t74 else .nil
              else
                if r < 78706653533625311136179779 then
                  if r = 39829571027512537050637779 then t75 else .nil
                else
                  if r = 78706653533625311136179779 then t76 else .nil
            else
              if r < 236119960600875933408539337 then
                if r = 150976479740224891869068657 then t77 else .nil
              else
                if r < 895027476527336145209163971 then
                  if r = 236119960600875933408539337 then t78 else .nil
                else
                  if r = 895027476527336145209163971 then t79 else .nil
        else
          if r < 1833911299404511761533576976579 then
            if r < 88320478359285496050146452371 then
              if r < 29440159453095165350048817457 then
                if r = 4966072834394664839240143819 then t80 else .nil
              else
                if r < 53756644363466087506010789057 then
                  if r = 29440159453095165350048817457 then t81 else .nil
                else
                  if r = 53756644363466087506010789057 then t82 else .nil
            else
              if r < 611303766468170587177858992193 then
                if r = 88320478359285496050146452371 then t83 else .nil
              else
                if r < 618097929105499360642701882737 then
                  if r = 611303766468170587177858992193 then t84 else .nil
                else
                  if r = 618097929105499360642701882737 then t85 else .nil
          else
            if r < 1266482656737168189956896157728113 then
              if r < 20107628906463997934083342323131 then
                if r = 1833911299404511761533576976579 then t86 else .nil
              else
                if r < 422160885579056063318965385909371 then
                  if r = 20107628906463997934083342323131 then t87 else .nil
                else
                  if r = 422160885579056063318965385909371 then t88 else .nil
            else
              if r < 2502678514948166911242299923202113 then
                if r = 1266482656737168189956896157728113 then t89 else .nil
              else
                if r < 7508035544844500733726899769606339 then
                  if r = 2502678514948166911242299923202113 then t90 else .nil
                else
                  if r = 7508035544844500733726899769606339 then t91 else .nil
  else
    if r < 1855427394555315822802738147343554819588915581442225431001 then
      if r < 1090195860608177760097006548095138614291357229526801 then
        if r < 163880579267071100011385658810424637911006704283 then
          if r < 34285533428354638805848971560452088152943283 then
            if r < 1927802694621405968913711004839777410756587 then
              if r < 2822551529460330847604262086149015242689 then
                if r = 1709329425709598000378490847547043179 then t92 else .nil
              else
                if r = 2822551529460330847604262086149015242689 then t93 else .nil
            else
              if r < 5783408083864217906741133014519332232269761 then
                if r = 1927802694621405968913711004839777410756587 then t94 else .nil
              else
                if r < 11428511142784879601949657186817362717647761 then
                  if r = 5783408083864217906741133014519332232269761 then t95 else .nil
                else
                  if r = 11428511142784879601949657186817362717647761 then t96 else .nil
          else
            if r < 7892427054331565497063580458076134868652709867 then
              if r < 239942282967893265023990715681441636765749201 then
                if r = 34285533428354638805848971560452088152943283 then t97 else .nil
              else
                if r < 7805673110522072768131615858596258736153420763 then
                  if r = 239942282967893265023990715681441636765749201 then t98 else .nil
                else
                  if r = 7805673110522072768131615858596258736153420763 then t99 else .nil
            else
              if r < 23677281162994696491190741374228404605958129601 then
                if r = 7892427054331565497063580458076134868652709867 then t100 else .nil
              else
                if r < 89750214917936754762246361084641361183119883883 then
                  if r = 23677281162994696491190741374228404605958129601 then t101 else .nil
                else
                  if r = 89750214917936754762246361084641361183119883883 then t102 else .nil
        else
          if r < 61299396788950803502614264620810049688070880692089 then
            if r < 2914578911210999490246415223382471561793555544547 then
              if r < 491641737801213300034156976431273913733020112849 then
                if r = 163880579267071100011385658810424637911006704283 then t103 else .nil
              else
                if r < 971526303736999830082138407794157187264518514849 then
                  if r = 491641737801213300034156976431273913733020112849 then t104 else .nil
                else
                  if r = 971526303736999830082138407794157187264518514849 then t105 else .nil
            else
              if r < 5390527678108459234494425452866000115289800839161 then
                if r = 2914578911210999490246415223382471561793555544547 then t106 else .nil
              else
                if r < 31956437142988508697610437274750270083174822251483 then
                  if r = 5390527678108459234494425452866000115289800839161 then t107 else .nil
                else
                  if r = 31956437142988508697610437274750270083174822251483 then t108 else .nil
          else
            if r < 363398620202725920032335516031712871430452409842267 then
              if r < 183898190366852410507842793862430149064212642076267 then
                if r = 61299396788950803502614264620810049688070880692089 then t109 else .nil
              else
                if r < 230819207281964386058056912724195563875873792253097 then
                  if r = 183898190366852410507842793862430149064212642076267 then t110 else .nil
                else
                  if r = 230819207281964386058056912724195563875873792253097 then t111 else .nil
            else
              if r < 663552465452370883946100532523409358901666145641867 then
                if r = 363398620202725920032335516031712871430452409842267 then t112 else .nil
              else
                if r < 670927331461672051339877911160594149049298213083803 then
                  if r = 663552465452370883946100532523409358901666145641867 then t113 else .nil
                else
                  if r = 670927331461672051339877911160594149049298213083803 then t114 else .nil
      else
        if r < 934586970284673799149072439620267838133412984832789753 then
          if r < 157649518573581675677652871390625570127221800108865251 then
            if r < 7629576019958885585583800909444277472815838209009947 then
              if r < 2012781994385016154019633733481782447147894639251409 then
                if r = 1090195860608177760097006548095138614291357229526801 then t115 else .nil
              else
                if r = 2012781994385016154019633733481782447147894639251409 then t116 else .nil
            else
              if r < 21826246568661151440467928658654434466808403597762889 then
                if r = 7629576019958885585583800909444277472815838209009947 then t117 else .nil
              else
                if r < 65478739705983454321403785975963303400425210793288667 then
                  if r = 21826246568661151440467928658654434466808403597762889 then t118 else .nil
                else
                  if r = 65478739705983454321403785975963303400425210793288667 then t119 else .nil
          else
            if r < 458243367388322011065136613322685803800670679536237449 then
              if r < 248201257598461803382085157449659891186998995922268361 then
                if r = 157649518573581675677652871390625570127221800108865251 then t120 else .nil
              else
                if r < 250959820204179507476457561603957428064323368673296249 then
                  if r = 248201257598461803382085157449659891186998995922268361 then t121 else .nil
                else
                  if r = 250959820204179507476457561603957428064323368673296249 then t122 else .nil
            else
              if r < 472948555720745027032958614171876710381665400326595753 then
                if r = 458243367388322011065136613322685803800670679536237449 then t123 else .nil
              else
                if r < 752879460612538522429372684811872284192970106019888747 then
                  if r = 472948555720745027032958614171876710381665400326595753 then t124 else .nil
                else
                  if r = 752879460612538522429372684811872284192970106019888747 then t125 else .nil
        else
          if r < 30892153304813527736028809882339879487431328908281275403 then
            if r < 5211000421631918854953736021150441513933217496753793801 then
              if r < 2716584765088310135875165662289245709500608464776318347 then
                if r = 934586970284673799149072439620267838133412984832789753 then t126 else .nil
              else
                if r < 2803760910854021397447217318860803514400238954498369259 then
                  if r = 2716584765088310135875165662289245709500608464776318347 then t127 else .nil
                else
                  if r = 2803760910854021397447217318860803514400238954498369259 then t128 else .nil
            else
              if r < 15633001264895756564861208063451324541799652490261381403 then
                if r = 5211000421631918854953736021150441513933217496753793801 then t129 else .nil
              else
                if r < 19621709991832510494409360093771140689524155205643522873 then
                  if r = 15633001264895756564861208063451324541799652490261381403 then t130 else .nil
                else
                  if r = 19621709991832510494409360093771140689524155205643522873 then t131 else .nil
          else
            if r < 638322900704432204818816476260642933445121068640795401299 then
              if r < 92676459914440583208086429647019638462293986724843826209 then
                if r = 30892153304813527736028809882339879487431328908281275403 then t132 else .nil
              else
                if r < 171405557199454603606420514575502923367932860803861338067 then
                  if r = 92676459914440583208086429647019638462293986724843826209 then t133 else .nil
                else
                  if r = 171405557199454603606420514575502923367932860803861338067 then t134 else .nil
            else
              if r < 645417359859450662188696913530133808296409925519486590691 then
                if r = 638322900704432204818816476260642933445121068640795401299 then t135 else .nil
              else
                if r < 1016136312006722825772176666934423626232445319758176512201 then
                  if r = 645417359859450662188696913530133808296409925519486590691 then t136 else .nil
                else
                  if r = 1016136312006722825772176666934423626232445319758176512201 then t137 else .nil
    else
      if r < 164598853032876124025996807766849434728408534075458106764153657 then
        if r < 440820056784004802274879991941081391066447979129809341441953 then
          if r < 21099340707187639443707677149638137689915597644356111100249 then
            if r < 5566282183665947468408214442030664458766746744326676293003 then
              if r < 1936252079578351986566090740590401424889229776558459772073 then
                if r = 1855427394555315822802738147343554819588915581442225431001 then t138 else .nil
              else
                if r = 1936252079578351986566090740590401424889229776558459772073 then t139 else .nil
            else
              if r < 7339484592051004818007209411022506479534599075236087753059 then
                if r = 5566282183665947468408214442030664458766746744326676293003 then t140 else .nil
              else
                if r < 13401627924421604667681592944045689090944998005454526122259 then
                  if r = 7339484592051004818007209411022506479534599075236087753059 then t141 else .nil
                else
                  if r = 13401627924421604667681592944045689090944998005454526122259 then t142 else .nil
          else
            if r < 64001530067211287253198542563172451006960195742644722493723 then
              if r < 21333843355737095751066180854390817002320065247548240831241 then
                if r = 21099340707187639443707677149638137689915597644356111100249 then t143 else .nil
              else
                if r < 40204883773264814003044778832137067272834994016363578366777 then
                  if r = 21333843355737095751066180854390817002320065247548240831241 then t144 else .nil
                else
                  if r = 40204883773264814003044778832137067272834994016363578366777 then t145 else .nil
            else
              if r < 79448303756929834991863499019679348651883304427650624112777 then
                if r = 64001530067211287253198542563172451006960195742644722493723 then t146 else .nil
              else
                if r < 238344911270789504975590497059038045955649913282951872338331 then
                  if r = 79448303756929834991863499019679348651883304427650624112777 then t147 else .nil
                else
                  if r = 238344911270789504975590497059038045955649913282951872338331 then t148 else .nil
        else
          if r < 15038603929112508872096772083185115776566393505158743806017891 then
            if r < 2613294890070915731202033802883511789792163788428401205707859 then
              if r < 694021101100591690002396663516211336716760153394834557833283 then
                if r = 440820056784004802274879991941081391066447979129809341441953 then t149 else .nil
              else
                if r < 2082063303301775070007189990548634010150280460184503673499849 then
                  if r = 694021101100591690002396663516211336716760153394834557833283 then t150 else .nil
                else
                  if r = 2082063303301775070007189990548634010150280460184503673499849 then t151 else .nil
            else
              if r < 5012867976370836290698924027728371925522131168386247935339297 then
                if r = 2613294890070915731202033802883511789792163788428401205707859 then t152 else .nil
              else
                if r < 14571015011968436397978201523548928012584604564075448487737603 then
                  if r = 5012867976370836290698924027728371925522131168386247935339297 then t153 else .nil
                else
                  if r = 14571015011968436397978201523548928012584604564075448487737603 then t154 else .nil
          else
            if r < 54866284344292041341998935922283144909469511358486035588051219 then
              if r < 29717573113214518508111190905230128735635591655630919312135891 then
                if r = 15038603929112508872096772083185115776566393505158743806017891 then t155 else .nil
              else
                if r < 54263191465983077299442769830440995129236296924085376269026691 then
                  if r = 29717573113214518508111190905230128735635591655630919312135891 then t156 else .nil
                else
                  if r = 54263191465983077299442769830440995129236296924085376269026691 then t157 else .nil
            else
              if r < 86380731747379500696066966279428418042393944187322827125694809 then
                if r = 54866284344292041341998935922283144909469511358486035588051219 then t158 else .nil
              else
                if r < 89152719339643555524333572715690386206906774966892757936407673 then
                  if r = 86380731747379500696066966279428418042393944187322827125694809 then t159 else .nil
                else
                  if r = 89152719339643555524333572715690386206906774966892757936407673 then t160 else .nil
      else
        if r < 14016996474132061548561203463106156763260759739435131635539548289291 then
          if r < 37473672207151464236585273234919387973167676257845962306638982577 then
            if r < 5354641229755306333232967262108315657284143602489794070495403091 then
              if r < 623922245685663868573974864821612253318756732786744583799792531 then
                if r = 164598853032876124025996807766849434728408534075458106764153657 then t161 else .nil
              else
                if r < 1784880409918435444410989087369438552428047867496598023498467697 then
                  if r = 623922245685663868573974864821612253318756732786744583799792531 then t162 else .nil
                else
                  if r = 1784880409918435444410989087369438552428047867496598023498467697 then t163 else .nil
            else
              if r < 20297102436325516141039943388272177926439109100795917890188813553 then
                if r = 5354641229755306333232967262108315657284143602489794070495403091 then t164 else .nil
              else
                if r < 20522688834746795825126212976729365685594084537972374283366834977 then
                  if r = 20297102436325516141039943388272177926439109100795917890188813553 then t165 else .nil
                else
                  if r = 20522688834746795825126212976729365685594084537972374283366834977 then t166 else .nil
          else
            if r < 426138893803308422236024832673161169016710848493346550735258298673 then
              if r < 61568066504240387475378638930188097056782253613917122850100504931 then
                if r = 37473672207151464236585273234919387973167676257845962306638982577 then t167 else .nil
              else
                if r < 222153585310038475393753691549324453738442051490509958096019385731 then
                  if r = 61568066504240387475378638930188097056782253613917122850100504931 then t168 else .nil
                else
                  if r = 222153585310038475393753691549324453738442051490509958096019385731 then t169 else .nil
            else
              if r < 1278416681409925266708074498019483507050132545480039652205774896019 then
                if r = 426138893803308422236024832673161169016710848493346550735258298673 then t170 else .nil
              else
                if r < 2526261172781253003856024227662708013687646011053528819805359958019 then
                  if r = 1278416681409925266708074498019483507050132545480039652205774896019 then t171 else .nil
                else
                  if r = 2526261172781253003856024227662708013687646011053528819805359958019 then t172 else .nil
        else
          if r < 5233839765458971098894462716816359942700002597465480696364193823679379 then
            if r < 455192696300268836081801313984565805710067763504054904138743721362819 then
              if r < 83096367091889776295936036342777201660970448294250143473352314821873 then
                if r = 14016996474132061548561203463106156763260759739435131635539548289291 then t173 else .nil
              else
                if r < 151730898766756278693933771328188601903355921168018301379581240454273 then
                  if r = 83096367091889776295936036342777201660970448294250143473352314821873 then t174 else .nil
                else
                  if r = 151730898766756278693933771328188601903355921168018301379581240454273 then t175 else .nil
            else
              if r < 1725436381009595801633664547493629573348662225549560183927060851326977 then
                if r = 455192696300268836081801313984565805710067763504054904138743721362819 then t176 else .nil
              else
                if r < 1744613255152990366298154238938786647566667532488493565454731274559793 then
                  if r = 1725436381009595801633664547493629573348662225549560183927060851326977 then t177 else .nil
                else
                  if r = 1744613255152990366298154238938786647566667532488493565454731274559793 then t178 else .nil
          else
            if r < 7063939070114457993141226513463147135997436839045910446526206930692601857 then
              if r < 56754818723760717210124312822116828734442816184972847992299631023339259 then
                if r = 5233839765458971098894462716816359942700002597465480696364193823679379 then t179 else .nil
              else
                if r < 1191570853269492420181639345195191280288033924689641105205581460524338619 then
                  if r = 56754818723760717210124312822116828734442816184972847992299631023339259 then t180 else .nil
                else
                  if r = 1191570853269492420181639345195191280288033924689641105205581460524338619 then t181 else .nil
            else
              if r < 4824670384888174809315457708695329493886249361068356834977399333663047068331 then
                if r = 7063939070114457993141226513463147135997436839045910446526206930692601857 then t182 else .nil
              else
                if r < 14474011154664524427946373126085988481658748083205070504932198000989141204993 then
                  if r = 4824670384888174809315457708695329493886249361068356834977399333663047068331 then t183 else .nil
                else
                  if r = 14474011154664524427946373126085988481658748083205070504932198000989141204993 then t184 else .nil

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
private theorem s1 : checkT 683 t1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s2 : checkT 4049 t2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s3 : checkT 85009 t3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : checkT 255027 t4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s5 : checkT 2765467 t5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : checkT 2796203 t6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s7 : checkT 8296401 t7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : checkT 31797547 t8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s9 : checkT 58061147 t9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : checkT 95392641 t10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s11 : checkT 344201441 t11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : checkT 1909806649 t12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s13 : checkT 5729419947 t13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : checkT 11321825947 t14 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s15 : checkT 21717724601 t15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : checkT 33965477841 t16 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s17 : checkT 81776791273 t17 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : checkT 128748267803 t18 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s19 : checkT 235089584203 t19 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : checkT 237702420827 t20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s21 : checkT 245330373819 t21 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : checkT 705268752609 t22 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s23 : checkT 2703077672923 t23 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : checkT 7732807121801 t24 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s25 : checkT 8109233018769 t25 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : checkT 55853548439459 t26 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s27 : checkT 87935066909449 t27 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : checkT 88912396314041 t28 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s29 : checkT 162350753424841 t29 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : checkT 263805200728347 t30 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s31 : checkT 331114227864377 t31 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : checkT 487052260274523 t32 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s33 : checkT 962457101928523 t33 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s34 : checkT 1846202050606409 t34 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s35 : checkT 2887371305785569 t35 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : checkT 6951763249326457 t36 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s37 : checkT 10944761497665227 t37 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : checkT 20855289747979371 t38 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s39 : checkT 60727166682490003 t39 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : checkT 182181500047470009 t40 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s41 : checkT 226151017631369491 t41 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : checkT 228664509087936419 t42 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s43 : checkT 360006292675552009 t43 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : checkT 657358200617181209 t44 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s45 : checkT 678453052894108473 t45 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s46 : checkT 1080018878026656027 t46 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s47 : checkT 2600301364012407331 t47 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : checkT 4748054299289970131 t48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s49 : checkT 7475272102905350041 t49 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : checkT 7558353898260311369 t50 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s51 : checkT 7800904092037221993 t51 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s52 : checkT 22425816308716050123 t52 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s53 : checkT 28147689396522824393 t53 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s54 : checkT 156177859707060574177 t54 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s55 : checkT 245884297897402022147 t55 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : checkT 468533579121181722531 t56 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s57 : checkT 925862597297054560531 t57 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : checkT 1776005831620474207073 t58 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s59 : checkT 2777587791891163681593 t59 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : checkT 5162355712511792665027 t60 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s61 : checkT 10528620222886237283219 t61 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s62 : checkT 15487067137535377995081 t62 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : checkT 19224871857825089060419 t63 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s64 : checkT 19438541253056387042771 t64 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s65 : checkT 30603774934056000733081 t65 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s66 : checkT 57674615573475267181257 t66 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s67 : checkT 221049018653330734800979 t67 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s68 : checkT 632364153953888264842673 t68 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s69 : checkT 663147055959992204402937 t69 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s70 : checkT 7191047612231300064438577 t70 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s71 : checkT 7270970474955585416164193 t71 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s72 : checkT 13276523675837512350212593 t72 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s73 : checkT 20902378279960248500694323 t73 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s74 : checkT 21573142836693900193315731 t74 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s75 : checkT 39829571027512537050637779 t75 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s76 : checkT 78706653533625311136179779 t76 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s77 : checkT 150976479740224891869068657 t77 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s78 : checkT 236119960600875933408539337 t78 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s79 : checkT 895027476527336145209163971 t79 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s80 : checkT 4966072834394664839240143819 t80 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s81 : checkT 29440159453095165350048817457 t81 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s82 : checkT 53756644363466087506010789057 t82 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s83 : checkT 88320478359285496050146452371 t83 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s84 : checkT 611303766468170587177858992193 t84 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s85 : checkT 618097929105499360642701882737 t85 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s86 : checkT 1833911299404511761533576976579 t86 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s87 : checkT 20107628906463997934083342323131 t87 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s88 : checkT 422160885579056063318965385909371 t88 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s89 : checkT 1266482656737168189956896157728113 t89 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s90 : checkT 2502678514948166911242299923202113 t90 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s91 : checkT 7508035544844500733726899769606339 t91 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s92 : checkT 1709329425709598000378490847547043179 t92 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s93 : checkT 2822551529460330847604262086149015242689 t93 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s94 : checkT 1927802694621405968913711004839777410756587 t94 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s95 : checkT 5783408083864217906741133014519332232269761 t95 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s96 : checkT 11428511142784879601949657186817362717647761 t96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s97 : checkT 34285533428354638805848971560452088152943283 t97 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s98 : checkT 239942282967893265023990715681441636765749201 t98 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s99 : checkT 7805673110522072768131615858596258736153420763 t99 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s100 : checkT 7892427054331565497063580458076134868652709867 t100 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s101 : checkT 23677281162994696491190741374228404605958129601 t101 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s102 : checkT 89750214917936754762246361084641361183119883883 t102 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s103 : checkT 163880579267071100011385658810424637911006704283 t103 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s104 : checkT 491641737801213300034156976431273913733020112849 t104 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s105 : checkT 971526303736999830082138407794157187264518514849 t105 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s106 : checkT 2914578911210999490246415223382471561793555544547 t106 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s107 : checkT 5390527678108459234494425452866000115289800839161 t107 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s108 : checkT 31956437142988508697610437274750270083174822251483 t108 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s109 : checkT 61299396788950803502614264620810049688070880692089 t109 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s110 : checkT 183898190366852410507842793862430149064212642076267 t110 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s111 : checkT 230819207281964386058056912724195563875873792253097 t111 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s112 : checkT 363398620202725920032335516031712871430452409842267 t112 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s113 : checkT 663552465452370883946100532523409358901666145641867 t113 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s114 : checkT 670927331461672051339877911160594149049298213083803 t114 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s115 : checkT 1090195860608177760097006548095138614291357229526801 t115 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s116 : checkT 2012781994385016154019633733481782447147894639251409 t116 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s117 : checkT 7629576019958885585583800909444277472815838209009947 t117 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s118 : checkT 21826246568661151440467928658654434466808403597762889 t118 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s119 : checkT 65478739705983454321403785975963303400425210793288667 t119 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s120 : checkT 157649518573581675677652871390625570127221800108865251 t120 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s121 : checkT 248201257598461803382085157449659891186998995922268361 t121 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s122 : checkT 250959820204179507476457561603957428064323368673296249 t122 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s123 : checkT 458243367388322011065136613322685803800670679536237449 t123 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s124 : checkT 472948555720745027032958614171876710381665400326595753 t124 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s125 : checkT 752879460612538522429372684811872284192970106019888747 t125 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s126 : checkT 934586970284673799149072439620267838133412984832789753 t126 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s127 : checkT 2716584765088310135875165662289245709500608464776318347 t127 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s128 : checkT 2803760910854021397447217318860803514400238954498369259 t128 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s129 : checkT 5211000421631918854953736021150441513933217496753793801 t129 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s130 : checkT 15633001264895756564861208063451324541799652490261381403 t130 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s131 : checkT 19621709991832510494409360093771140689524155205643522873 t131 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s132 : checkT 30892153304813527736028809882339879487431328908281275403 t132 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s133 : checkT 92676459914440583208086429647019638462293986724843826209 t133 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s134 : checkT 171405557199454603606420514575502923367932860803861338067 t134 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s135 : checkT 638322900704432204818816476260642933445121068640795401299 t135 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s136 : checkT 645417359859450662188696913530133808296409925519486590691 t136 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s137 : checkT 1016136312006722825772176666934423626232445319758176512201 t137 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s138 : checkT 1855427394555315822802738147343554819588915581442225431001 t138 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s139 : checkT 1936252079578351986566090740590401424889229776558459772073 t139 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s140 : checkT 5566282183665947468408214442030664458766746744326676293003 t140 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s141 : checkT 7339484592051004818007209411022506479534599075236087753059 t141 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s142 : checkT 13401627924421604667681592944045689090944998005454526122259 t142 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s143 : checkT 21099340707187639443707677149638137689915597644356111100249 t143 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s144 : checkT 21333843355737095751066180854390817002320065247548240831241 t144 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s145 : checkT 40204883773264814003044778832137067272834994016363578366777 t145 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s146 : checkT 64001530067211287253198542563172451006960195742644722493723 t146 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s147 : checkT 79448303756929834991863499019679348651883304427650624112777 t147 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s148 : checkT 238344911270789504975590497059038045955649913282951872338331 t148 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s149 : checkT 440820056784004802274879991941081391066447979129809341441953 t149 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s150 : checkT 694021101100591690002396663516211336716760153394834557833283 t150 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s151 : checkT 2082063303301775070007189990548634010150280460184503673499849 t151 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s152 : checkT 2613294890070915731202033802883511789792163788428401205707859 t152 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s153 : checkT 5012867976370836290698924027728371925522131168386247935339297 t153 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s154 : checkT 14571015011968436397978201523548928012584604564075448487737603 t154 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s155 : checkT 15038603929112508872096772083185115776566393505158743806017891 t155 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s156 : checkT 29717573113214518508111190905230128735635591655630919312135891 t156 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s157 : checkT 54263191465983077299442769830440995129236296924085376269026691 t157 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s158 : checkT 54866284344292041341998935922283144909469511358486035588051219 t158 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s159 : checkT 86380731747379500696066966279428418042393944187322827125694809 t159 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s160 : checkT 89152719339643555524333572715690386206906774966892757936407673 t160 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s161 : checkT 164598853032876124025996807766849434728408534075458106764153657 t161 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s162 : checkT 623922245685663868573974864821612253318756732786744583799792531 t162 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s163 : checkT 1784880409918435444410989087369438552428047867496598023498467697 t163 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s164 : checkT 5354641229755306333232967262108315657284143602489794070495403091 t164 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s165 : checkT 20297102436325516141039943388272177926439109100795917890188813553 t165 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s166 : checkT 20522688834746795825126212976729365685594084537972374283366834977 t166 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s167 : checkT 37473672207151464236585273234919387973167676257845962306638982577 t167 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s168 : checkT 61568066504240387475378638930188097056782253613917122850100504931 t168 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s169 : checkT 222153585310038475393753691549324453738442051490509958096019385731 t169 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s170 : checkT 426138893803308422236024832673161169016710848493346550735258298673 t170 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s171 : checkT 1278416681409925266708074498019483507050132545480039652205774896019 t171 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s172 : checkT 2526261172781253003856024227662708013687646011053528819805359958019 t172 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s173 : checkT 14016996474132061548561203463106156763260759739435131635539548289291 t173 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s174 : checkT 83096367091889776295936036342777201660970448294250143473352314821873 t174 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s175 : checkT 151730898766756278693933771328188601903355921168018301379581240454273 t175 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s176 : checkT 455192696300268836081801313984565805710067763504054904138743721362819 t176 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s177 : checkT 1725436381009595801633664547493629573348662225549560183927060851326977 t177 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s178 : checkT 1744613255152990366298154238938786647566667532488493565454731274559793 t178 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s179 : checkT 5233839765458971098894462716816359942700002597465480696364193823679379 t179 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s180 : checkT 56754818723760717210124312822116828734442816184972847992299631023339259 t180 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s181 : checkT 1191570853269492420181639345195191280288033924689641105205581460524338619 t181 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s182 : checkT 7063939070114457993141226513463147135997436839045910446526206930692601857 t182 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s183 : checkT 4824670384888174809315457708695329493886249361068356834977399333663047068331 t183 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s184 : checkT 14474011154664524427946373126085988481658748083205070504932198000989141204993 t184 = true := by decide +kernel

private theorem closed (r : ℕ) : checkT r (tree r) = true := by
  rw [tree]
  by_cases h2 : r < 1709329425709598000378490847547043179
  · rw [if_pos h2]
    by_cases h4 : r < 1080018878026656027
    · rw [if_pos h4]
      by_cases h6 : r < 2703077672923
      · rw [if_pos h6]
        by_cases h8 : r < 344201441
        · rw [if_pos h8]
          by_cases h10 : r < 2765467
          · rw [if_pos h10]
            by_cases h12 : r < 4049
            · rw [if_pos h12]
              by_cases h14 : r < 683
              · rw [if_pos h14]
                by_cases hD : r = 3
                · rw [if_pos hD]; subst hD; exact s0
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 683
                · rw [if_pos hD]; subst hD; exact s1
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 85009
              · rw [if_pos h14]
                by_cases hD : r = 4049
                · rw [if_pos hD]; subst hD; exact s2
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 255027
                · rw [if_pos h16]
                  by_cases hD : r = 85009
                  · rw [if_pos hD]; subst hD; exact s3
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 255027
                  · rw [if_pos hD]; subst hD; exact s4
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 31797547
            · rw [if_pos h12]
              by_cases h14 : r < 2796203
              · rw [if_pos h14]
                by_cases hD : r = 2765467
                · rw [if_pos hD]; subst hD; exact s5
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 8296401
                · rw [if_pos h16]
                  by_cases hD : r = 2796203
                  · rw [if_pos hD]; subst hD; exact s6
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 8296401
                  · rw [if_pos hD]; subst hD; exact s7
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 58061147
              · rw [if_pos h14]
                by_cases hD : r = 31797547
                · rw [if_pos hD]; subst hD; exact s8
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 95392641
                · rw [if_pos h16]
                  by_cases hD : r = 58061147
                  · rw [if_pos hD]; subst hD; exact s9
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 95392641
                  · rw [if_pos hD]; subst hD; exact s10
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 81776791273
          · rw [if_pos h10]
            by_cases h12 : r < 11321825947
            · rw [if_pos h12]
              by_cases h14 : r < 1909806649
              · rw [if_pos h14]
                by_cases hD : r = 344201441
                · rw [if_pos hD]; subst hD; exact s11
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 5729419947
                · rw [if_pos h16]
                  by_cases hD : r = 1909806649
                  · rw [if_pos hD]; subst hD; exact s12
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 5729419947
                  · rw [if_pos hD]; subst hD; exact s13
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 21717724601
              · rw [if_pos h14]
                by_cases hD : r = 11321825947
                · rw [if_pos hD]; subst hD; exact s14
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 33965477841
                · rw [if_pos h16]
                  by_cases hD : r = 21717724601
                  · rw [if_pos hD]; subst hD; exact s15
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 33965477841
                  · rw [if_pos hD]; subst hD; exact s16
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 237702420827
            · rw [if_pos h12]
              by_cases h14 : r < 128748267803
              · rw [if_pos h14]
                by_cases hD : r = 81776791273
                · rw [if_pos hD]; subst hD; exact s17
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 235089584203
                · rw [if_pos h16]
                  by_cases hD : r = 128748267803
                  · rw [if_pos hD]; subst hD; exact s18
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 235089584203
                  · rw [if_pos hD]; subst hD; exact s19
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 245330373819
              · rw [if_pos h14]
                by_cases hD : r = 237702420827
                · rw [if_pos hD]; subst hD; exact s20
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 705268752609
                · rw [if_pos h16]
                  by_cases hD : r = 245330373819
                  · rw [if_pos hD]; subst hD; exact s21
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 705268752609
                  · rw [if_pos hD]; subst hD; exact s22
                  · rw [if_neg hD]; rfl
      · rw [if_neg h6]
        by_cases h8 : r < 1846202050606409
        · rw [if_pos h8]
          by_cases h10 : r < 88912396314041
          · rw [if_pos h10]
            by_cases h12 : r < 8109233018769
            · rw [if_pos h12]
              by_cases h14 : r < 7732807121801
              · rw [if_pos h14]
                by_cases hD : r = 2703077672923
                · rw [if_pos hD]; subst hD; exact s23
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 7732807121801
                · rw [if_pos hD]; subst hD; exact s24
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 55853548439459
              · rw [if_pos h14]
                by_cases hD : r = 8109233018769
                · rw [if_pos hD]; subst hD; exact s25
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 87935066909449
                · rw [if_pos h16]
                  by_cases hD : r = 55853548439459
                  · rw [if_pos hD]; subst hD; exact s26
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 87935066909449
                  · rw [if_pos hD]; subst hD; exact s27
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 331114227864377
            · rw [if_pos h12]
              by_cases h14 : r < 162350753424841
              · rw [if_pos h14]
                by_cases hD : r = 88912396314041
                · rw [if_pos hD]; subst hD; exact s28
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 263805200728347
                · rw [if_pos h16]
                  by_cases hD : r = 162350753424841
                  · rw [if_pos hD]; subst hD; exact s29
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 263805200728347
                  · rw [if_pos hD]; subst hD; exact s30
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 487052260274523
              · rw [if_pos h14]
                by_cases hD : r = 331114227864377
                · rw [if_pos hD]; subst hD; exact s31
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 962457101928523
                · rw [if_pos h16]
                  by_cases hD : r = 487052260274523
                  · rw [if_pos hD]; subst hD; exact s32
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 962457101928523
                  · rw [if_pos hD]; subst hD; exact s33
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 182181500047470009
          · rw [if_pos h10]
            by_cases h12 : r < 10944761497665227
            · rw [if_pos h12]
              by_cases h14 : r < 2887371305785569
              · rw [if_pos h14]
                by_cases hD : r = 1846202050606409
                · rw [if_pos hD]; subst hD; exact s34
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 6951763249326457
                · rw [if_pos h16]
                  by_cases hD : r = 2887371305785569
                  · rw [if_pos hD]; subst hD; exact s35
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 6951763249326457
                  · rw [if_pos hD]; subst hD; exact s36
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 20855289747979371
              · rw [if_pos h14]
                by_cases hD : r = 10944761497665227
                · rw [if_pos hD]; subst hD; exact s37
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 60727166682490003
                · rw [if_pos h16]
                  by_cases hD : r = 20855289747979371
                  · rw [if_pos hD]; subst hD; exact s38
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 60727166682490003
                  · rw [if_pos hD]; subst hD; exact s39
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 360006292675552009
            · rw [if_pos h12]
              by_cases h14 : r < 226151017631369491
              · rw [if_pos h14]
                by_cases hD : r = 182181500047470009
                · rw [if_pos hD]; subst hD; exact s40
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 228664509087936419
                · rw [if_pos h16]
                  by_cases hD : r = 226151017631369491
                  · rw [if_pos hD]; subst hD; exact s41
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 228664509087936419
                  · rw [if_pos hD]; subst hD; exact s42
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 657358200617181209
              · rw [if_pos h14]
                by_cases hD : r = 360006292675552009
                · rw [if_pos hD]; subst hD; exact s43
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 678453052894108473
                · rw [if_pos h16]
                  by_cases hD : r = 657358200617181209
                  · rw [if_pos hD]; subst hD; exact s44
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 678453052894108473
                  · rw [if_pos hD]; subst hD; exact s45
                  · rw [if_neg hD]; rfl
    · rw [if_neg h4]
      by_cases h6 : r < 663147055959992204402937
      · rw [if_pos h6]
        by_cases h8 : r < 925862597297054560531
        · rw [if_pos h8]
          by_cases h10 : r < 7800904092037221993
          · rw [if_pos h10]
            by_cases h12 : r < 4748054299289970131
            · rw [if_pos h12]
              by_cases h14 : r < 2600301364012407331
              · rw [if_pos h14]
                by_cases hD : r = 1080018878026656027
                · rw [if_pos hD]; subst hD; exact s46
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 2600301364012407331
                · rw [if_pos hD]; subst hD; exact s47
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 7475272102905350041
              · rw [if_pos h14]
                by_cases hD : r = 4748054299289970131
                · rw [if_pos hD]; subst hD; exact s48
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 7558353898260311369
                · rw [if_pos h16]
                  by_cases hD : r = 7475272102905350041
                  · rw [if_pos hD]; subst hD; exact s49
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 7558353898260311369
                  · rw [if_pos hD]; subst hD; exact s50
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 156177859707060574177
            · rw [if_pos h12]
              by_cases h14 : r < 22425816308716050123
              · rw [if_pos h14]
                by_cases hD : r = 7800904092037221993
                · rw [if_pos hD]; subst hD; exact s51
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 28147689396522824393
                · rw [if_pos h16]
                  by_cases hD : r = 22425816308716050123
                  · rw [if_pos hD]; subst hD; exact s52
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 28147689396522824393
                  · rw [if_pos hD]; subst hD; exact s53
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 245884297897402022147
              · rw [if_pos h14]
                by_cases hD : r = 156177859707060574177
                · rw [if_pos hD]; subst hD; exact s54
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 468533579121181722531
                · rw [if_pos h16]
                  by_cases hD : r = 245884297897402022147
                  · rw [if_pos hD]; subst hD; exact s55
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 468533579121181722531
                  · rw [if_pos hD]; subst hD; exact s56
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 19224871857825089060419
          · rw [if_pos h10]
            by_cases h12 : r < 5162355712511792665027
            · rw [if_pos h12]
              by_cases h14 : r < 1776005831620474207073
              · rw [if_pos h14]
                by_cases hD : r = 925862597297054560531
                · rw [if_pos hD]; subst hD; exact s57
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 2777587791891163681593
                · rw [if_pos h16]
                  by_cases hD : r = 1776005831620474207073
                  · rw [if_pos hD]; subst hD; exact s58
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 2777587791891163681593
                  · rw [if_pos hD]; subst hD; exact s59
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 10528620222886237283219
              · rw [if_pos h14]
                by_cases hD : r = 5162355712511792665027
                · rw [if_pos hD]; subst hD; exact s60
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 15487067137535377995081
                · rw [if_pos h16]
                  by_cases hD : r = 10528620222886237283219
                  · rw [if_pos hD]; subst hD; exact s61
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 15487067137535377995081
                  · rw [if_pos hD]; subst hD; exact s62
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 57674615573475267181257
            · rw [if_pos h12]
              by_cases h14 : r < 19438541253056387042771
              · rw [if_pos h14]
                by_cases hD : r = 19224871857825089060419
                · rw [if_pos hD]; subst hD; exact s63
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 30603774934056000733081
                · rw [if_pos h16]
                  by_cases hD : r = 19438541253056387042771
                  · rw [if_pos hD]; subst hD; exact s64
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 30603774934056000733081
                  · rw [if_pos hD]; subst hD; exact s65
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 221049018653330734800979
              · rw [if_pos h14]
                by_cases hD : r = 57674615573475267181257
                · rw [if_pos hD]; subst hD; exact s66
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 632364153953888264842673
                · rw [if_pos h16]
                  by_cases hD : r = 221049018653330734800979
                  · rw [if_pos hD]; subst hD; exact s67
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 632364153953888264842673
                  · rw [if_pos hD]; subst hD; exact s68
                  · rw [if_neg hD]; rfl
      · rw [if_neg h6]
        by_cases h8 : r < 4966072834394664839240143819
        · rw [if_pos h8]
          by_cases h10 : r < 21573142836693900193315731
          · rw [if_pos h10]
            by_cases h12 : r < 7270970474955585416164193
            · rw [if_pos h12]
              by_cases h14 : r < 7191047612231300064438577
              · rw [if_pos h14]
                by_cases hD : r = 663147055959992204402937
                · rw [if_pos hD]; subst hD; exact s69
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 7191047612231300064438577
                · rw [if_pos hD]; subst hD; exact s70
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 13276523675837512350212593
              · rw [if_pos h14]
                by_cases hD : r = 7270970474955585416164193
                · rw [if_pos hD]; subst hD; exact s71
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 20902378279960248500694323
                · rw [if_pos h16]
                  by_cases hD : r = 13276523675837512350212593
                  · rw [if_pos hD]; subst hD; exact s72
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 20902378279960248500694323
                  · rw [if_pos hD]; subst hD; exact s73
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 150976479740224891869068657
            · rw [if_pos h12]
              by_cases h14 : r < 39829571027512537050637779
              · rw [if_pos h14]
                by_cases hD : r = 21573142836693900193315731
                · rw [if_pos hD]; subst hD; exact s74
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 78706653533625311136179779
                · rw [if_pos h16]
                  by_cases hD : r = 39829571027512537050637779
                  · rw [if_pos hD]; subst hD; exact s75
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 78706653533625311136179779
                  · rw [if_pos hD]; subst hD; exact s76
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 236119960600875933408539337
              · rw [if_pos h14]
                by_cases hD : r = 150976479740224891869068657
                · rw [if_pos hD]; subst hD; exact s77
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 895027476527336145209163971
                · rw [if_pos h16]
                  by_cases hD : r = 236119960600875933408539337
                  · rw [if_pos hD]; subst hD; exact s78
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 895027476527336145209163971
                  · rw [if_pos hD]; subst hD; exact s79
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 1833911299404511761533576976579
          · rw [if_pos h10]
            by_cases h12 : r < 88320478359285496050146452371
            · rw [if_pos h12]
              by_cases h14 : r < 29440159453095165350048817457
              · rw [if_pos h14]
                by_cases hD : r = 4966072834394664839240143819
                · rw [if_pos hD]; subst hD; exact s80
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 53756644363466087506010789057
                · rw [if_pos h16]
                  by_cases hD : r = 29440159453095165350048817457
                  · rw [if_pos hD]; subst hD; exact s81
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 53756644363466087506010789057
                  · rw [if_pos hD]; subst hD; exact s82
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 611303766468170587177858992193
              · rw [if_pos h14]
                by_cases hD : r = 88320478359285496050146452371
                · rw [if_pos hD]; subst hD; exact s83
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 618097929105499360642701882737
                · rw [if_pos h16]
                  by_cases hD : r = 611303766468170587177858992193
                  · rw [if_pos hD]; subst hD; exact s84
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 618097929105499360642701882737
                  · rw [if_pos hD]; subst hD; exact s85
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 1266482656737168189956896157728113
            · rw [if_pos h12]
              by_cases h14 : r < 20107628906463997934083342323131
              · rw [if_pos h14]
                by_cases hD : r = 1833911299404511761533576976579
                · rw [if_pos hD]; subst hD; exact s86
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 422160885579056063318965385909371
                · rw [if_pos h16]
                  by_cases hD : r = 20107628906463997934083342323131
                  · rw [if_pos hD]; subst hD; exact s87
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 422160885579056063318965385909371
                  · rw [if_pos hD]; subst hD; exact s88
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 2502678514948166911242299923202113
              · rw [if_pos h14]
                by_cases hD : r = 1266482656737168189956896157728113
                · rw [if_pos hD]; subst hD; exact s89
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 7508035544844500733726899769606339
                · rw [if_pos h16]
                  by_cases hD : r = 2502678514948166911242299923202113
                  · rw [if_pos hD]; subst hD; exact s90
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 7508035544844500733726899769606339
                  · rw [if_pos hD]; subst hD; exact s91
                  · rw [if_neg hD]; rfl
  · rw [if_neg h2]
    by_cases h4 : r < 1855427394555315822802738147343554819588915581442225431001
    · rw [if_pos h4]
      by_cases h6 : r < 1090195860608177760097006548095138614291357229526801
      · rw [if_pos h6]
        by_cases h8 : r < 163880579267071100011385658810424637911006704283
        · rw [if_pos h8]
          by_cases h10 : r < 34285533428354638805848971560452088152943283
          · rw [if_pos h10]
            by_cases h12 : r < 1927802694621405968913711004839777410756587
            · rw [if_pos h12]
              by_cases h14 : r < 2822551529460330847604262086149015242689
              · rw [if_pos h14]
                by_cases hD : r = 1709329425709598000378490847547043179
                · rw [if_pos hD]; subst hD; exact s92
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 2822551529460330847604262086149015242689
                · rw [if_pos hD]; subst hD; exact s93
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 5783408083864217906741133014519332232269761
              · rw [if_pos h14]
                by_cases hD : r = 1927802694621405968913711004839777410756587
                · rw [if_pos hD]; subst hD; exact s94
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 11428511142784879601949657186817362717647761
                · rw [if_pos h16]
                  by_cases hD : r = 5783408083864217906741133014519332232269761
                  · rw [if_pos hD]; subst hD; exact s95
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 11428511142784879601949657186817362717647761
                  · rw [if_pos hD]; subst hD; exact s96
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 7892427054331565497063580458076134868652709867
            · rw [if_pos h12]
              by_cases h14 : r < 239942282967893265023990715681441636765749201
              · rw [if_pos h14]
                by_cases hD : r = 34285533428354638805848971560452088152943283
                · rw [if_pos hD]; subst hD; exact s97
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 7805673110522072768131615858596258736153420763
                · rw [if_pos h16]
                  by_cases hD : r = 239942282967893265023990715681441636765749201
                  · rw [if_pos hD]; subst hD; exact s98
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 7805673110522072768131615858596258736153420763
                  · rw [if_pos hD]; subst hD; exact s99
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 23677281162994696491190741374228404605958129601
              · rw [if_pos h14]
                by_cases hD : r = 7892427054331565497063580458076134868652709867
                · rw [if_pos hD]; subst hD; exact s100
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 89750214917936754762246361084641361183119883883
                · rw [if_pos h16]
                  by_cases hD : r = 23677281162994696491190741374228404605958129601
                  · rw [if_pos hD]; subst hD; exact s101
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 89750214917936754762246361084641361183119883883
                  · rw [if_pos hD]; subst hD; exact s102
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 61299396788950803502614264620810049688070880692089
          · rw [if_pos h10]
            by_cases h12 : r < 2914578911210999490246415223382471561793555544547
            · rw [if_pos h12]
              by_cases h14 : r < 491641737801213300034156976431273913733020112849
              · rw [if_pos h14]
                by_cases hD : r = 163880579267071100011385658810424637911006704283
                · rw [if_pos hD]; subst hD; exact s103
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 971526303736999830082138407794157187264518514849
                · rw [if_pos h16]
                  by_cases hD : r = 491641737801213300034156976431273913733020112849
                  · rw [if_pos hD]; subst hD; exact s104
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 971526303736999830082138407794157187264518514849
                  · rw [if_pos hD]; subst hD; exact s105
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 5390527678108459234494425452866000115289800839161
              · rw [if_pos h14]
                by_cases hD : r = 2914578911210999490246415223382471561793555544547
                · rw [if_pos hD]; subst hD; exact s106
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 31956437142988508697610437274750270083174822251483
                · rw [if_pos h16]
                  by_cases hD : r = 5390527678108459234494425452866000115289800839161
                  · rw [if_pos hD]; subst hD; exact s107
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 31956437142988508697610437274750270083174822251483
                  · rw [if_pos hD]; subst hD; exact s108
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 363398620202725920032335516031712871430452409842267
            · rw [if_pos h12]
              by_cases h14 : r < 183898190366852410507842793862430149064212642076267
              · rw [if_pos h14]
                by_cases hD : r = 61299396788950803502614264620810049688070880692089
                · rw [if_pos hD]; subst hD; exact s109
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 230819207281964386058056912724195563875873792253097
                · rw [if_pos h16]
                  by_cases hD : r = 183898190366852410507842793862430149064212642076267
                  · rw [if_pos hD]; subst hD; exact s110
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 230819207281964386058056912724195563875873792253097
                  · rw [if_pos hD]; subst hD; exact s111
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 663552465452370883946100532523409358901666145641867
              · rw [if_pos h14]
                by_cases hD : r = 363398620202725920032335516031712871430452409842267
                · rw [if_pos hD]; subst hD; exact s112
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 670927331461672051339877911160594149049298213083803
                · rw [if_pos h16]
                  by_cases hD : r = 663552465452370883946100532523409358901666145641867
                  · rw [if_pos hD]; subst hD; exact s113
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 670927331461672051339877911160594149049298213083803
                  · rw [if_pos hD]; subst hD; exact s114
                  · rw [if_neg hD]; rfl
      · rw [if_neg h6]
        by_cases h8 : r < 934586970284673799149072439620267838133412984832789753
        · rw [if_pos h8]
          by_cases h10 : r < 157649518573581675677652871390625570127221800108865251
          · rw [if_pos h10]
            by_cases h12 : r < 7629576019958885585583800909444277472815838209009947
            · rw [if_pos h12]
              by_cases h14 : r < 2012781994385016154019633733481782447147894639251409
              · rw [if_pos h14]
                by_cases hD : r = 1090195860608177760097006548095138614291357229526801
                · rw [if_pos hD]; subst hD; exact s115
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 2012781994385016154019633733481782447147894639251409
                · rw [if_pos hD]; subst hD; exact s116
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 21826246568661151440467928658654434466808403597762889
              · rw [if_pos h14]
                by_cases hD : r = 7629576019958885585583800909444277472815838209009947
                · rw [if_pos hD]; subst hD; exact s117
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 65478739705983454321403785975963303400425210793288667
                · rw [if_pos h16]
                  by_cases hD : r = 21826246568661151440467928658654434466808403597762889
                  · rw [if_pos hD]; subst hD; exact s118
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 65478739705983454321403785975963303400425210793288667
                  · rw [if_pos hD]; subst hD; exact s119
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 458243367388322011065136613322685803800670679536237449
            · rw [if_pos h12]
              by_cases h14 : r < 248201257598461803382085157449659891186998995922268361
              · rw [if_pos h14]
                by_cases hD : r = 157649518573581675677652871390625570127221800108865251
                · rw [if_pos hD]; subst hD; exact s120
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 250959820204179507476457561603957428064323368673296249
                · rw [if_pos h16]
                  by_cases hD : r = 248201257598461803382085157449659891186998995922268361
                  · rw [if_pos hD]; subst hD; exact s121
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 250959820204179507476457561603957428064323368673296249
                  · rw [if_pos hD]; subst hD; exact s122
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 472948555720745027032958614171876710381665400326595753
              · rw [if_pos h14]
                by_cases hD : r = 458243367388322011065136613322685803800670679536237449
                · rw [if_pos hD]; subst hD; exact s123
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 752879460612538522429372684811872284192970106019888747
                · rw [if_pos h16]
                  by_cases hD : r = 472948555720745027032958614171876710381665400326595753
                  · rw [if_pos hD]; subst hD; exact s124
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 752879460612538522429372684811872284192970106019888747
                  · rw [if_pos hD]; subst hD; exact s125
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 30892153304813527736028809882339879487431328908281275403
          · rw [if_pos h10]
            by_cases h12 : r < 5211000421631918854953736021150441513933217496753793801
            · rw [if_pos h12]
              by_cases h14 : r < 2716584765088310135875165662289245709500608464776318347
              · rw [if_pos h14]
                by_cases hD : r = 934586970284673799149072439620267838133412984832789753
                · rw [if_pos hD]; subst hD; exact s126
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 2803760910854021397447217318860803514400238954498369259
                · rw [if_pos h16]
                  by_cases hD : r = 2716584765088310135875165662289245709500608464776318347
                  · rw [if_pos hD]; subst hD; exact s127
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 2803760910854021397447217318860803514400238954498369259
                  · rw [if_pos hD]; subst hD; exact s128
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 15633001264895756564861208063451324541799652490261381403
              · rw [if_pos h14]
                by_cases hD : r = 5211000421631918854953736021150441513933217496753793801
                · rw [if_pos hD]; subst hD; exact s129
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 19621709991832510494409360093771140689524155205643522873
                · rw [if_pos h16]
                  by_cases hD : r = 15633001264895756564861208063451324541799652490261381403
                  · rw [if_pos hD]; subst hD; exact s130
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 19621709991832510494409360093771140689524155205643522873
                  · rw [if_pos hD]; subst hD; exact s131
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 638322900704432204818816476260642933445121068640795401299
            · rw [if_pos h12]
              by_cases h14 : r < 92676459914440583208086429647019638462293986724843826209
              · rw [if_pos h14]
                by_cases hD : r = 30892153304813527736028809882339879487431328908281275403
                · rw [if_pos hD]; subst hD; exact s132
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 171405557199454603606420514575502923367932860803861338067
                · rw [if_pos h16]
                  by_cases hD : r = 92676459914440583208086429647019638462293986724843826209
                  · rw [if_pos hD]; subst hD; exact s133
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 171405557199454603606420514575502923367932860803861338067
                  · rw [if_pos hD]; subst hD; exact s134
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 645417359859450662188696913530133808296409925519486590691
              · rw [if_pos h14]
                by_cases hD : r = 638322900704432204818816476260642933445121068640795401299
                · rw [if_pos hD]; subst hD; exact s135
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 1016136312006722825772176666934423626232445319758176512201
                · rw [if_pos h16]
                  by_cases hD : r = 645417359859450662188696913530133808296409925519486590691
                  · rw [if_pos hD]; subst hD; exact s136
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 1016136312006722825772176666934423626232445319758176512201
                  · rw [if_pos hD]; subst hD; exact s137
                  · rw [if_neg hD]; rfl
    · rw [if_neg h4]
      by_cases h6 : r < 164598853032876124025996807766849434728408534075458106764153657
      · rw [if_pos h6]
        by_cases h8 : r < 440820056784004802274879991941081391066447979129809341441953
        · rw [if_pos h8]
          by_cases h10 : r < 21099340707187639443707677149638137689915597644356111100249
          · rw [if_pos h10]
            by_cases h12 : r < 5566282183665947468408214442030664458766746744326676293003
            · rw [if_pos h12]
              by_cases h14 : r < 1936252079578351986566090740590401424889229776558459772073
              · rw [if_pos h14]
                by_cases hD : r = 1855427394555315822802738147343554819588915581442225431001
                · rw [if_pos hD]; subst hD; exact s138
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases hD : r = 1936252079578351986566090740590401424889229776558459772073
                · rw [if_pos hD]; subst hD; exact s139
                · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 7339484592051004818007209411022506479534599075236087753059
              · rw [if_pos h14]
                by_cases hD : r = 5566282183665947468408214442030664458766746744326676293003
                · rw [if_pos hD]; subst hD; exact s140
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 13401627924421604667681592944045689090944998005454526122259
                · rw [if_pos h16]
                  by_cases hD : r = 7339484592051004818007209411022506479534599075236087753059
                  · rw [if_pos hD]; subst hD; exact s141
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 13401627924421604667681592944045689090944998005454526122259
                  · rw [if_pos hD]; subst hD; exact s142
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 64001530067211287253198542563172451006960195742644722493723
            · rw [if_pos h12]
              by_cases h14 : r < 21333843355737095751066180854390817002320065247548240831241
              · rw [if_pos h14]
                by_cases hD : r = 21099340707187639443707677149638137689915597644356111100249
                · rw [if_pos hD]; subst hD; exact s143
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 40204883773264814003044778832137067272834994016363578366777
                · rw [if_pos h16]
                  by_cases hD : r = 21333843355737095751066180854390817002320065247548240831241
                  · rw [if_pos hD]; subst hD; exact s144
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 40204883773264814003044778832137067272834994016363578366777
                  · rw [if_pos hD]; subst hD; exact s145
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 79448303756929834991863499019679348651883304427650624112777
              · rw [if_pos h14]
                by_cases hD : r = 64001530067211287253198542563172451006960195742644722493723
                · rw [if_pos hD]; subst hD; exact s146
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 238344911270789504975590497059038045955649913282951872338331
                · rw [if_pos h16]
                  by_cases hD : r = 79448303756929834991863499019679348651883304427650624112777
                  · rw [if_pos hD]; subst hD; exact s147
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 238344911270789504975590497059038045955649913282951872338331
                  · rw [if_pos hD]; subst hD; exact s148
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 15038603929112508872096772083185115776566393505158743806017891
          · rw [if_pos h10]
            by_cases h12 : r < 2613294890070915731202033802883511789792163788428401205707859
            · rw [if_pos h12]
              by_cases h14 : r < 694021101100591690002396663516211336716760153394834557833283
              · rw [if_pos h14]
                by_cases hD : r = 440820056784004802274879991941081391066447979129809341441953
                · rw [if_pos hD]; subst hD; exact s149
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 2082063303301775070007189990548634010150280460184503673499849
                · rw [if_pos h16]
                  by_cases hD : r = 694021101100591690002396663516211336716760153394834557833283
                  · rw [if_pos hD]; subst hD; exact s150
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 2082063303301775070007189990548634010150280460184503673499849
                  · rw [if_pos hD]; subst hD; exact s151
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 5012867976370836290698924027728371925522131168386247935339297
              · rw [if_pos h14]
                by_cases hD : r = 2613294890070915731202033802883511789792163788428401205707859
                · rw [if_pos hD]; subst hD; exact s152
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 14571015011968436397978201523548928012584604564075448487737603
                · rw [if_pos h16]
                  by_cases hD : r = 5012867976370836290698924027728371925522131168386247935339297
                  · rw [if_pos hD]; subst hD; exact s153
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 14571015011968436397978201523548928012584604564075448487737603
                  · rw [if_pos hD]; subst hD; exact s154
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 54866284344292041341998935922283144909469511358486035588051219
            · rw [if_pos h12]
              by_cases h14 : r < 29717573113214518508111190905230128735635591655630919312135891
              · rw [if_pos h14]
                by_cases hD : r = 15038603929112508872096772083185115776566393505158743806017891
                · rw [if_pos hD]; subst hD; exact s155
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 54263191465983077299442769830440995129236296924085376269026691
                · rw [if_pos h16]
                  by_cases hD : r = 29717573113214518508111190905230128735635591655630919312135891
                  · rw [if_pos hD]; subst hD; exact s156
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 54263191465983077299442769830440995129236296924085376269026691
                  · rw [if_pos hD]; subst hD; exact s157
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 86380731747379500696066966279428418042393944187322827125694809
              · rw [if_pos h14]
                by_cases hD : r = 54866284344292041341998935922283144909469511358486035588051219
                · rw [if_pos hD]; subst hD; exact s158
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 89152719339643555524333572715690386206906774966892757936407673
                · rw [if_pos h16]
                  by_cases hD : r = 86380731747379500696066966279428418042393944187322827125694809
                  · rw [if_pos hD]; subst hD; exact s159
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 89152719339643555524333572715690386206906774966892757936407673
                  · rw [if_pos hD]; subst hD; exact s160
                  · rw [if_neg hD]; rfl
      · rw [if_neg h6]
        by_cases h8 : r < 14016996474132061548561203463106156763260759739435131635539548289291
        · rw [if_pos h8]
          by_cases h10 : r < 37473672207151464236585273234919387973167676257845962306638982577
          · rw [if_pos h10]
            by_cases h12 : r < 5354641229755306333232967262108315657284143602489794070495403091
            · rw [if_pos h12]
              by_cases h14 : r < 623922245685663868573974864821612253318756732786744583799792531
              · rw [if_pos h14]
                by_cases hD : r = 164598853032876124025996807766849434728408534075458106764153657
                · rw [if_pos hD]; subst hD; exact s161
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 1784880409918435444410989087369438552428047867496598023498467697
                · rw [if_pos h16]
                  by_cases hD : r = 623922245685663868573974864821612253318756732786744583799792531
                  · rw [if_pos hD]; subst hD; exact s162
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 1784880409918435444410989087369438552428047867496598023498467697
                  · rw [if_pos hD]; subst hD; exact s163
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 20297102436325516141039943388272177926439109100795917890188813553
              · rw [if_pos h14]
                by_cases hD : r = 5354641229755306333232967262108315657284143602489794070495403091
                · rw [if_pos hD]; subst hD; exact s164
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 20522688834746795825126212976729365685594084537972374283366834977
                · rw [if_pos h16]
                  by_cases hD : r = 20297102436325516141039943388272177926439109100795917890188813553
                  · rw [if_pos hD]; subst hD; exact s165
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 20522688834746795825126212976729365685594084537972374283366834977
                  · rw [if_pos hD]; subst hD; exact s166
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 426138893803308422236024832673161169016710848493346550735258298673
            · rw [if_pos h12]
              by_cases h14 : r < 61568066504240387475378638930188097056782253613917122850100504931
              · rw [if_pos h14]
                by_cases hD : r = 37473672207151464236585273234919387973167676257845962306638982577
                · rw [if_pos hD]; subst hD; exact s167
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 222153585310038475393753691549324453738442051490509958096019385731
                · rw [if_pos h16]
                  by_cases hD : r = 61568066504240387475378638930188097056782253613917122850100504931
                  · rw [if_pos hD]; subst hD; exact s168
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 222153585310038475393753691549324453738442051490509958096019385731
                  · rw [if_pos hD]; subst hD; exact s169
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 1278416681409925266708074498019483507050132545480039652205774896019
              · rw [if_pos h14]
                by_cases hD : r = 426138893803308422236024832673161169016710848493346550735258298673
                · rw [if_pos hD]; subst hD; exact s170
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 2526261172781253003856024227662708013687646011053528819805359958019
                · rw [if_pos h16]
                  by_cases hD : r = 1278416681409925266708074498019483507050132545480039652205774896019
                  · rw [if_pos hD]; subst hD; exact s171
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 2526261172781253003856024227662708013687646011053528819805359958019
                  · rw [if_pos hD]; subst hD; exact s172
                  · rw [if_neg hD]; rfl
        · rw [if_neg h8]
          by_cases h10 : r < 5233839765458971098894462716816359942700002597465480696364193823679379
          · rw [if_pos h10]
            by_cases h12 : r < 455192696300268836081801313984565805710067763504054904138743721362819
            · rw [if_pos h12]
              by_cases h14 : r < 83096367091889776295936036342777201660970448294250143473352314821873
              · rw [if_pos h14]
                by_cases hD : r = 14016996474132061548561203463106156763260759739435131635539548289291
                · rw [if_pos hD]; subst hD; exact s173
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 151730898766756278693933771328188601903355921168018301379581240454273
                · rw [if_pos h16]
                  by_cases hD : r = 83096367091889776295936036342777201660970448294250143473352314821873
                  · rw [if_pos hD]; subst hD; exact s174
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 151730898766756278693933771328188601903355921168018301379581240454273
                  · rw [if_pos hD]; subst hD; exact s175
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 1725436381009595801633664547493629573348662225549560183927060851326977
              · rw [if_pos h14]
                by_cases hD : r = 455192696300268836081801313984565805710067763504054904138743721362819
                · rw [if_pos hD]; subst hD; exact s176
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 1744613255152990366298154238938786647566667532488493565454731274559793
                · rw [if_pos h16]
                  by_cases hD : r = 1725436381009595801633664547493629573348662225549560183927060851326977
                  · rw [if_pos hD]; subst hD; exact s177
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 1744613255152990366298154238938786647566667532488493565454731274559793
                  · rw [if_pos hD]; subst hD; exact s178
                  · rw [if_neg hD]; rfl
          · rw [if_neg h10]
            by_cases h12 : r < 7063939070114457993141226513463147135997436839045910446526206930692601857
            · rw [if_pos h12]
              by_cases h14 : r < 56754818723760717210124312822116828734442816184972847992299631023339259
              · rw [if_pos h14]
                by_cases hD : r = 5233839765458971098894462716816359942700002597465480696364193823679379
                · rw [if_pos hD]; subst hD; exact s179
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 1191570853269492420181639345195191280288033924689641105205581460524338619
                · rw [if_pos h16]
                  by_cases hD : r = 56754818723760717210124312822116828734442816184972847992299631023339259
                  · rw [if_pos hD]; subst hD; exact s180
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 1191570853269492420181639345195191280288033924689641105205581460524338619
                  · rw [if_pos hD]; subst hD; exact s181
                  · rw [if_neg hD]; rfl
            · rw [if_neg h12]
              by_cases h14 : r < 4824670384888174809315457708695329493886249361068356834977399333663047068331
              · rw [if_pos h14]
                by_cases hD : r = 7063939070114457993141226513463147135997436839045910446526206930692601857
                · rw [if_pos hD]; subst hD; exact s182
                · rw [if_neg hD]; rfl
              · rw [if_neg h14]
                by_cases h16 : r < 14474011154664524427946373126085988481658748083205070504932198000989141204993
                · rw [if_pos h16]
                  by_cases hD : r = 4824670384888174809315457708695329493886249361068356834977399333663047068331
                  · rw [if_pos hD]; subst hD; exact s183
                  · rw [if_neg hD]; rfl
                · rw [if_neg h16]
                  by_cases hD : r = 14474011154664524427946373126085988481658748083205070504932198000989141204993
                  · rw [if_pos hD]; subst hD; exact s184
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

private theorem quietBlock (pos : Fin primes.length → Fin 253) :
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

theorem obstruction (primes_prime : ∀ p ∈ primes, Nat.Prime p) (d : Fin 253 → ℕ) (hprod : (∏ i, d i) = total)
    (xs : ∀ q ∈ ({3,5,11,13,19} : Finset ℕ), ∃ x : Fin 253 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i+1) + 1 = (d i : ZMod q) * x i)) : False := by
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes primes_prime d (hprod.trans (by decide +kernel))
  obtain ⟨t, ht, hquiet⟩ := quietBlock pos
  let s : Fin 253 := ⟨17*t, by omega⟩
  let idx (j : ℕ) : Fin 253 := ⟨(17*t+j)%253, Nat.mod_lt _ (by decide)⟩
  have quiet (j : ℕ) (hj : j < 17) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 17*t+j := by
        change ((17*t+j)%253) = _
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
      change (17*t+(i+1))%253 = ((17*t+i)%253+1)%253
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
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k 253, d (idx j)
  have rzero : rem 0 = total := by
    change (∏ j ∈ Finset.Ico 0 253, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin 253, d (s+j) := by rfl
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  have trace (k : ℕ) (hk : k ≤ 253) : allowed (rem k) (X k) := by
    induction k with
    | zero => simpa [rzero,seed] using initial
    | succ k ih =>
      have hk' : k < 253 := by omega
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
  have last := trace 253 (by omega)
  have endx : X 253 = X 0 := by simp [X,idx]
  have endr : rem 253 = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact final_bad last

end Case253

end CountsH2


theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 :=
  CountsH2.join (CountsH2.Case253.obstruction (CountsH2.certified (by decide)))
