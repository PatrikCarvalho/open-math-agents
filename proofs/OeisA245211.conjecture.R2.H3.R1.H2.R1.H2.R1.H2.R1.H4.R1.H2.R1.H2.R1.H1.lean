import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Squarefree fixed points with 265, 299, 305, 335, 355 prime factors

For these counts `2^r + 1` has the following prime factors, counted with
multiplicity:

* 265: 3, 11, 107, 28059810762433, 593783678966863030035641, 1007715965875748226745472989687556259131
* 299: 3, 2393, 2731, 2796203, 834490119087067, 22263485343435683412693923533443917032613157943146077977190561
* 305: 3, 11, 331841, 768614336404564651, 31347559232075126851, 247054336699552168887961800292921715571154497761
* 335: 3, 11, 93131, 7327657, 6713103182899, 462968972850605487726216422914611666280373111850525667327093865346827818121
* 355: 3, 11, 56409643, 13952598148481, 15524635883992211, 182013944029916253984850599290949064721089587458906809918552581277361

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

theorem join (h265 : MultiplierTest 265) (h299 : MultiplierTest 299) (h305 : MultiplierTest 305) (h335 : MultiplierTest 335) (h355 : MultiplierTest 355) :
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro n hs hcard
  rcases hcard with hcard | hcard | hcard | hcard | hcard
  · exact fixed_point_impossible (by decide) h265 hs hcard
  · exact fixed_point_impossible (by decide) h299 hs hcard
  · exact fixed_point_impossible (by decide) h305 hs hcard
  · exact fixed_point_impossible (by decide) h335 hs hcard
  · exact fixed_point_impossible (by decide) h355 hs hcard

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
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨2393, 3, [2, 2, 2, 13, 23]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨2731, 3, [2, 3, 5, 7, 13]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨93131, 6, [2, 5, 67, 139]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨331841, 6, [2, 2, 2, 2, 2, 2, 5, 17, 61]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨2796203, 5, [2, 23, 89, 683]⟩,
  ⟨7327657, 19, [2, 2, 2, 3, 3, 7, 7, 31, 67]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨613, 2, [2, 2, 3, 3, 17]⟩,
  ⟨14713, 5, [2, 2, 2, 3, 613]⟩,
  ⟨56409643, 3, [2, 3, 3, 3, 71, 14713]⟩,
  ⟨991, 6, [2, 3, 3, 5, 11]⟩,
  ⟨1058389, 2, [2, 2, 3, 89, 991]⟩,
  ⟨2385608807, 5, [2, 7, 7, 23, 1058389]⟩,
  ⟨6713103182899, 19, [2, 3, 7, 67, 2385608807]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨797, 2, [2, 2, 199]⟩,
  ⟨38381927, 5, [2, 11, 11, 199, 797]⟩,
  ⟨307055417, 3, [2, 2, 2, 38381927]⟩,
  ⟨13952598148481, 3, [2, 2, 2, 2, 2, 2, 2, 5, 71, 307055417]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨1097, 3, [2, 2, 2, 137]⟩,
  ⟨67254877, 2, [2, 2, 3, 3, 13, 131, 1097]⟩,
  ⟨28059810762433, 5, [2, 2, 2, 2, 2, 2, 3, 41, 53, 67254877]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨4447, 3, [2, 3, 3, 13, 19]⟩,
  ⟨1049, 3, [2, 2, 2, 131]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨593, 3, [2, 2, 2, 2, 37]⟩,
  ⟨1187, 2, [2, 593]⟩,
  ⟨16619, 2, [2, 7, 1187]⟩,
  ⟨104599987, 2, [2, 3, 1049, 16619]⟩,
  ⟨834490119087067, 5, [2, 3, 13, 23, 4447, 104599987]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨653, 2, [2, 2, 163]⟩,
  ⟨281, 3, [2, 2, 2, 5, 7]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨240899053, 2, [2, 2, 3, 199, 281, 359]⟩,
  ⟨15524635883992211, 6, [2, 5, 71, 139, 653, 240899053]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨331, 3, [2, 3, 5, 11]⟩,
  ⟨1321, 13, [2, 2, 2, 3, 5, 11]⟩,
  ⟨768614336404564651, 3, [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]⟩,
  ⟨18773, 2, [2, 2, 13, 19, 19]⟩,
  ⟨2441, 6, [2, 2, 2, 5, 61]⟩,
  ⟨63467, 2, [2, 13, 2441]⟩,
  ⟨4932274439, 7, [2, 7, 7, 13, 61, 63467]⟩,
  ⟨31347559232075126851, 3, [2, 3, 5, 5, 37, 61, 18773, 4932274439]⟩,
  ⟨2557, 2, [2, 2, 3, 3, 71]⟩,
  ⟨3457, 7, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨1583, 5, [2, 7, 113]⟩,
  ⟨151969, 7, [2, 2, 2, 2, 2, 3, 1583]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨2621, 2, [2, 2, 5, 131]⟩,
  ⟨5635151, 7, [2, 5, 5, 43, 2621]⟩,
  ⟨593783678966863030035641, 3, [2, 2, 2, 5, 37, 53, 2557, 3457, 151969, 5635151]⟩,
  ⟨661, 2, [2, 2, 3, 5, 11]⟩,
  ⟨7329169, 19, [2, 2, 2, 2, 3, 3, 7, 11, 661]⟩,
  ⟨131925043, 2, [2, 3, 3, 7329169]⟩,
  ⟨25561, 11, [2, 2, 2, 3, 3, 5, 71]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨635917, 5, [2, 2, 3, 197, 269]⟩,
  ⟨4933, 2, [2, 2, 3, 3, 137]⟩,
  ⟨29599, 13, [2, 3, 4933]⟩,
  ⟨2898666121583, 5, [2, 7, 11, 29599, 635917]⟩,
  ⟨102978012635357659, 2, [2, 3, 31, 191, 2898666121583]⟩,
  ⟨62816587707568171991, 13, [2, 5, 61, 102978012635357659]⟩,
  ⟨211946433387895805842577533, 5, [2, 2, 3, 11, 25561, 62816587707568171991]⟩,
  ⟨7206178735188457398647636123, 2, [2, 17, 211946433387895805842577533]⟩,
  ⟨14412357470376914797295272247, 5, [2, 7206178735188457398647636123]⟩,
  ⟨1007715965875748226745472989687556259131, 10, [2, 5, 53, 131925043, 14412357470376914797295272247]⟩,
  ⟨1667, 2, [2, 7, 7, 17]⟩,
  ⟨5281057, 7, [2, 2, 2, 2, 2, 3, 3, 11, 1667]⟩,
  ⟨727, 5, [2, 3, 11, 11]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨607, 3, [2, 3, 101]⟩,
  ⟨20639, 11, [2, 17, 607]⟩,
  ⟨30009107, 2, [2, 727, 20639]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨317, 2, [2, 2, 79]⟩,
  ⟨3497779, 2, [2, 3, 3, 317, 613]⟩,
  ⟨2238578561, 6, [2, 2, 2, 2, 2, 2, 2, 5, 3497779]⟩,
  ⟨67157356831, 13, [2, 3, 5, 2238578561]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨659, 2, [2, 7, 47]⟩,
  ⟨1319, 13, [2, 659]⟩,
  ⟨92251, 2, [2, 3, 3, 5, 5, 5, 41]⟩,
  ⟨36900401, 3, [2, 2, 2, 2, 5, 5, 92251]⟩,
  ⟨73800803, 2, [2, 36900401]⟩,
  ⟨442804819, 3, [2, 3, 73800803]⟩,
  ⟨32707335150617, 3, [2, 2, 2, 7, 1319, 442804819]⟩,
  ⟨339763797544609397, 2, [2, 2, 7, 7, 53, 32707335150617]⟩,
  ⟨247054336699552168887961800292921715571154497761, 3, [2, 2, 2, 2, 2, 5, 7, 61, 5281057, 30009107, 67157356831, 339763797544609397]⟩,
  ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨2273, 3, [2, 2, 2, 2, 2, 71]⟩,
  ⟨17321, 3, [2, 2, 2, 5, 433]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨10093, 2, [2, 2, 3, 29, 29]⟩,
  ⟨6091, 7, [2, 3, 5, 7, 29]⟩,
  ⟨9635963, 2, [2, 7, 113, 6091]⟩,
  ⟨208903749939098359960627, 2, [2, 3, 3, 7, 433, 2273, 10093, 17321, 9635963]⟩,
  ⟨677, 2, [2, 2, 13, 13]⟩,
  ⟨719, 11, [2, 359]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩,
  ⟨1229, 2, [2, 2, 307]⟩,
  ⟨2459, 2, [2, 1229]⟩,
  ⟨1297, 10, [2, 2, 2, 2, 3, 3, 3, 3]⟩,
  ⟨5189, 2, [2, 2, 1297]⟩,
  ⟨6481953509, 2, [2, 2, 127, 2459, 5189]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨1399, 13, [2, 3, 233]⟩,
  ⟨4282183, 3, [2, 3, 3, 19, 19, 659]⟩,
  ⟨1893084589373, 2, [2, 2, 79, 1399, 4282183]⟩,
  ⟨40862051368744071061323811, 3, [2, 3, 3, 5, 37, 6481953509, 1893084589373]⟩,
  ⟨2227695087565244669346594167944817, 3, [2, 2, 2, 2, 7, 677, 719, 40862051368744071061323811]⟩,
  ⟨22263485343435683412693923533443917032613157943146077977190561, 15, [2, 2, 2, 2, 2, 5, 13, 23, 208903749939098359960627, 2227695087565244669346594167944817]⟩,
  ⟨133633, 7, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 29]⟩,
  ⟨919, 7, [2, 3, 3, 3, 17]⟩,
  ⟨3677, 2, [2, 2, 919]⟩,
  ⟨22063, 5, [2, 3, 3677]⟩,
  ⟨25621, 10, [2, 2, 3, 5, 7, 61]⟩,
  ⟨1987, 2, [2, 3, 331]⟩,
  ⟨7949, 2, [2, 2, 1987]⟩,
  ⟨10183066451, 2, [2, 5, 5, 7949, 25621]⟩,
  ⟨997940512199, 7, [2, 7, 7, 10183066451]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨2417, 3, [2, 2, 2, 2, 151]⟩,
  ⟨3061, 6, [2, 2, 3, 3, 5, 17]⟩,
  ⟨3821, 3, [2, 2, 5, 191]⟩,
  ⟨7643, 2, [2, 3821]⟩,
  ⟨15287, 5, [2, 7643]⟩,
  ⟨458611, 3, [2, 3, 5, 15287]⟩,
  ⟨22460932337, 3, [2, 2, 2, 2, 3061, 458611]⟩,
  ⟨449218646741, 3, [2, 2, 5, 22460932337]⟩,
  ⟨14038895796406851211, 2, [2, 3, 5, 431, 2417, 449218646741]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨6709, 2, [2, 2, 3, 13, 43]⟩,
  ⟨1585605061, 2, [2, 2, 3, 3, 5, 13, 101, 6709]⟩,
  ⟨4376269968361, 17, [2, 2, 2, 3, 5, 23, 1585605061]⟩,
  ⟨494759770188148741931, 6, [2, 5, 19, 67, 83, 107, 4376269968361]⟩,
  ⟨222268187453619875640733914738520122510113, 3, [2, 2, 2, 2, 2, 14038895796406851211, 494759770188148741931]⟩,
  ⟨182013944029916253984850599290949064721089587458906809918552581277361, 3, [2, 2, 2, 2, 5, 7, 7, 71, 22063, 133633, 997940512199, 222268187453619875640733914738520122510113]⟩,
  ⟨853, 2, [2, 2, 3, 71]⟩,
  ⟨10273, 10, [2, 2, 2, 2, 2, 3, 107]⟩,
  ⟨2969, 3, [2, 2, 2, 7, 53]⟩,
  ⟨961957, 2, [2, 2, 3, 3, 3, 3, 2969]⟩,
  ⟨1466733552386143, 6, [2, 3, 29, 853, 10273, 961957]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨3511, 7, [2, 3, 3, 3, 5, 13]⟩,
  ⟨7029023, 5, [2, 7, 11, 13, 3511]⟩,
  ⟨98406323, 5, [2, 7, 7029023]⟩,
  ⟨56659, 2, [2, 3, 7, 19, 71]⟩,
  ⟨1524481218751, 6, [2, 3, 5, 5, 5, 5, 5, 5, 7, 41, 56659]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨293, 2, [2, 2, 73]⟩,
  ⟨857, 3, [2, 2, 2, 107]⟩,
  ⟨499, 7, [2, 3, 83]⟩,
  ⟨6101, 2, [2, 2, 5, 5, 61]⟩,
  ⟨365327881, 17, [2, 2, 2, 3, 5, 499, 6101]⟩,
  ⟨1621, 2, [2, 2, 3, 3, 3, 3, 5]⟩,
  ⟨463, 3, [2, 3, 7, 11]⟩,
  ⟨373, 2, [2, 2, 3, 31]⟩,
  ⟨1493, 2, [2, 2, 373]⟩,
  ⟨1382519, 13, [2, 463, 1493]⟩,
  ⟨33180457, 5, [2, 2, 2, 3, 1382519]⟩,
  ⟨132721829, 2, [2, 2, 33180457]⟩,
  ⟨11617672579687, 5, [2, 3, 3, 3, 1621, 132721829]⟩,
  ⟨1161767257968701, 2, [2, 2, 5, 5, 11617672579687]⟩,
  ⟨3410361140346170193272439733793, 3, [2, 2, 2, 2, 2, 293, 857, 365327881, 1161767257968701]⟩,
  ⟨117778458435251795375960085654195025977584016903194382913, 5, [2, 2, 2, 2, 2, 2, 3, 11, 109, 98406323, 1524481218751, 3410361140346170193272439733793]⟩,
  ⟨462968972850605487726216422914611666280373111850525667327093865346827818121, 3, [2, 2, 2, 5, 67, 1466733552386143, 117778458435251795375960085654195025977584016903194382913]⟩]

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

/-- Binary search trees of states ordered by `key`. -/
inductive Tree where
  | nil
  | leaf (s : State)
  | node (pivot : ℕ) (l r : Tree)

def Tree.mem : Tree → State → Bool
  | .nil, _ => false
  | .leaf c, s => decide (s = c)
  | .node p l r, s => if key s < p then l.mem s else r.mem s

def Tree.toList : Tree → List State
  | .nil => []
  | .leaf c => [c]
  | .node _ l r => l.toList ++ r.toList

theorem Tree.mem_toList : ∀ (t : Tree) (s : State), t.mem s = true → s ∈ t.toList
  | .nil, _, h => by simp [Tree.mem] at h
  | .leaf c, s, h => by
      simp only [Tree.mem, decide_eq_true_eq] at h
      simp [Tree.toList, h]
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

namespace Case265

private abbrev primes : List ℕ := [3, 11, 107, 28059810762433, 593783678966863030035641, 1007715965875748226745472989687556259131]
private abbrev total : ℕ := 2^265+1

private def divisors : List ℕ := [1, 3, 11, 33, 107, 321, 1177, 3531, 28059810762433, 84179432287299, 308657918386763, 925973755160289, 3002399751580331, 9007199254740993, 33026397267383641, 99079191802150923, 593783678966863030035641, 1781351036900589090106923, 6531620468635493330392051, 19594861405906479991176153, 63534853649454344213813587, 190604560948363032641440761, 698883390143997786351949457, 2096650170431993359055848371, 16661457665631444624566660267373874553, 49984372996894333873699980802121623659, 183276034321945890870233262941112620083, 549828102965837672610699788823337860249, 1007715965875748226745472989687556259131, 1782775970222564574828632648609004577171, 3023147897627244680236418969062668777393, 5348327910667693724485897945827013731513, 11084875624633230494200202886563118850441, 19610535672448210323114959134699050348881, 33254626873899691482600608659689356551323, 58831607017344630969344877404097151046643, 107825608348705060261765609896568519727017, 323476825046115180785296829689705559181051, 1186081691835755662879421708862253716997187, 3558245075507266988638265126586761150991561, 28276319304755885860859238212995995941979206428025723, 84828957914267657582577714638987987825937619284077169, 311039512352314744469451620342955955361771270708282953, 933118537056944233408354861028867866085313812124848859, 3025566165608879787111938488790571565791775087798752361, 9076698496826639361335815466371714697375325263396257083, 33281227821697677658231323376696287223709525965786275971, 99843683465093032974693970130088861671128577897358827913, 598365293571347585260823460434365822520631064642318019561687971, 1795095880714042755782470381303097467561893193926954058685063913, 6582018229284823437869058064778024047726941711065498215178567681, 19746054687854470313607174194334072143180825133196494645535703043, 64025086412134191622908110266477143009707523916728028093100612897, 192075259236402574868724330799431429029122571750184084279301838691, 704275950533476107851989212931248573106782763084008309024106741867, 2112827851600428323555967638793745719320348289252024927072320225601, 16790016904419680559860760216496235859777465915833466096913702354021954793443, 50370050713259041679582280649488707579332397747500398290741107062065864380329, 184690185948616486158468362381458594457552125074168127066050725894241502727873, 554070557845849458475405087144375783372656375222504381198152177682724508183619, 1796531808772905819905101343165097236996188852994180872369766151880349162898401, 5389595426318717459715304029495291710988566558982542617109298455641047488695203, 19761849896501964018956114774816069606958077382935989596067427670683840791882411, 59285549689505892056868344324448208820874232148807968788202283012051522375647233]

set_option maxRecDepth 100000 in
private def t0 : Tree :=
  (.node 23474 (.node 13409 (.node 6929 (.node 4724 (.node 3464 (.node 2744 (.leaf (2,4,4,2,1)) (.leaf (2,4,6,3,1))) (.node 3734 (.leaf (2,4,10,7,1)) (.node 3989 (.leaf (2,4,6,9,1)) (.leaf (2,4,1,11,1))))) (.node 4934 (.node 4859 (.leaf (2,4,6,2,2)) (.leaf (2,4,4,3,2))) (.node 5240 (.leaf (2,4,9,3,2)) (.node 6359 (.leaf (2,1,8,5,2)) (.leaf (2,4,5,12,2)))))) (.node 11594 (.node 7634 (.node 7409 (.leaf (2,4,10,2,3)) (.leaf (2,4,9,5,3))) (.node 8816 (.leaf (2,4,2,7,3)) (.node 10646 (.leaf (2,3,4,1,4)) (.leaf (2,3,5,12,4))))) (.node 12029 (.node 12014 (.leaf (2,4,2,5,5)) (.leaf (2,4,8,7,5))) (.node 13304 (.leaf (2,4,9,7,5)) (.node 13349 (.leaf (2,4,6,2,6)) (.leaf (2,4,9,2,6))))))) (.node 16964 (.node 14909 (.node 13619 (.node 13469 (.leaf (2,4,2,3,6)) (.leaf (2,4,6,3,6))) (.node 14189 (.leaf (2,4,5,4,6)) (.node 14840 (.leaf (2,4,10,7,6)) (.leaf (2,1,10,11,6))))) (.node 15254 (.node 15239 (.leaf (2,4,3,12,6)) (.leaf (2,4,3,1,7))) (.node 15434 (.leaf (2,4,4,1,7)) (.node 16364 (.leaf (2,4,5,2,7)) (.leaf (2,4,1,8,7)))))) (.node 21689 (.node 18149 (.node 18014 (.leaf (2,4,8,11,7)) (.leaf (2,4,1,5,8))) (.node 19079 (.leaf (2,4,10,5,8)) (.node 19214 (.leaf (2,4,6,11,8)) (.leaf (2,4,4,12,8))))) (.node 22739 (.node 21734 (.leaf (2,4,4,1,10)) (.node 22274 (.leaf (2,4,7,1,10)) (.leaf (2,4,10,4,10)))) (.node 23285 (.leaf (2,4,8,7,10)) (.node 23294 (.leaf (2,1,1,11,10)) (.leaf (2,4,1,11,10)))))))) (.node 31424 (.node 27749 (.node 26129 (.node 25610 (.node 25499 (.leaf (2,4,2,12,10)) (.leaf (2,4,5,11,11))) (.node 26009 (.leaf (2,1,2,12,11)) (.node 26039 (.leaf (2,4,6,1,12)) (.leaf (2,4,8,1,12))))) (.node 26969 (.node 26399 (.leaf (2,4,3,2,12)) (.leaf (2,4,10,3,12))) (.node 27029 (.leaf (2,4,4,7,12)) (.node 27104 (.leaf (2,4,8,7,12)) (.leaf (2,4,2,8,12)))))) (.node 29129 (.node 28754 (.node 28379 (.leaf (2,4,1,12,12)) (.leaf (2,4,10,2,13))) (.node 28844 (.leaf (2,4,2,5,13)) (.node 29084 (.leaf (2,4,8,5,13)) (.leaf (2,4,2,7,13))))) (.node 30296 (.node 29984 (.leaf (2,4,5,7,13)) (.leaf (2,4,7,12,13))) (.node 30674 (.leaf (2,3,6,1,14)) (.node 31310 (.leaf (2,4,9,3,14)) (.leaf (2,1,8,7,14))))))) (.node 35729 (.node 32819 (.node 32114 (.node 31514 (.leaf (2,4,4,8,14)) (.leaf (2,4,10,8,14))) (.node 32504 (.leaf (2,4,6,12,14)) (.node 32789 (.leaf (2,4,10,1,15)) (.leaf (2,4,7,3,15))))) (.node 33359 (.node 32894 (.leaf (2,4,9,3,15)) (.leaf (2,4,3,4,15))) (.node 33929 (.leaf (2,4,1,7,15)) (.node 34559 (.leaf (2,4,6,10,15)) (.leaf (2,4,4,1,16)))))) (.node 37316 (.node 36134 (.node 36089 (.leaf (2,4,5,8,16)) (.leaf (2,4,7,10,16))) (.node 36371 (.leaf (2,4,10,10,16)) (.node 36434 (.leaf (2,3,4,12,16)) (.leaf (2,4,8,12,16))))) (.node 38444 (.node 38159 (.leaf (2,3,1,5,17)) (.node 38339 (.leaf (2,4,2,10,17)) (.leaf (2,4,3,11,17)))) (.node 38555 (.leaf (2,4,10,11,17)) (.node 38594 (.leaf (2,1,7,12,17)) (.leaf (2,4,9,12,17)))))))))

set_option maxRecDepth 100000 in
private def t1 : Tree :=
  (.node 21965 (.node 9190 (.node 6215 (.node 5501 (.node 4550 (.leaf (2,3,7,4,1)) (.leaf (2,1,6,1,2))) (.node 6134 (.leaf (2,3,3,7,2)) (.leaf (2,4,1,11,2)))) (.node 8855 (.node 8050 (.leaf (2,1,7,11,2)) (.leaf (1,3,8,9,3))) (.node 8906 (.leaf (2,1,7,1,4)) (.leaf (2,3,10,1,4))))) (.node 12404 (.node 11261 (.node 9530 (.leaf (1,3,7,3,4)) (.leaf (2,1,8,5,4))) (.node 11645 (.leaf (2,3,2,3,5)) (.leaf (2,1,6,5,5)))) (.node 12434 (.node 12425 (.leaf (2,4,1,10,5)) (.leaf (2,1,3,10,5))) (.node 12835 (.leaf (2,4,3,10,5)) (.node 14381 (.leaf (1,3,8,12,5)) (.leaf (2,3,1,9,6))))))) (.node 31961 (.node 27266 (.node 25034 (.node 25031 (.leaf (2,1,1,3,10)) (.leaf (2,3,7,8,11))) (.node 27005 (.leaf (2,4,7,8,11)) (.leaf (2,1,7,7,12)))) (.node 28840 (.node 27319 (.leaf (2,3,2,9,12)) (.leaf (1,1,6,9,12))) (.node 31810 (.leaf (1,3,8,5,13)) (.leaf (1,3,8,10,14))))) (.node 36401 (.node 32930 (.node 32396 (.leaf (2,3,7,11,14)) (.leaf (2,3,3,1,15))) (.node 35195 (.leaf (2,1,6,4,15)) (.leaf (2,1,3,5,16)))) (.node 38255 (.node 37895 (.leaf (2,3,6,12,16)) (.leaf (2,1,7,8,17))) (.node 38410 (.leaf (2,1,9,10,17)) (.node 38570 (.leaf (1,3,8,11,17)) (.leaf (2,1,8,12,17))))))))

set_option maxRecDepth 100000 in
private def t2 : Tree :=
  (.node 23429 (.node 11654 (.node 6899 (.node 4754 (.node 3074 (.node 2429 (.leaf (2,4,4,1,1)) (.node 2714 (.leaf (2,4,7,1,1)) (.leaf (2,4,4,3,1)))) (.node 3449 (.node 3104 (.leaf (2,4,6,5,1)) (.leaf (2,4,8,5,1))) (.node 3899 (.leaf (2,4,9,7,1)) (.leaf (2,4,6,10,1))))) (.node 6179 (.node 5219 (.node 4769 (.leaf (2,4,8,2,2)) (.leaf (2,4,9,2,2))) (.node 6104 (.leaf (2,4,6,5,2)) (.leaf (2,4,10,10,2)))) (.node 6694 (.node 6344 (.leaf (2,4,4,11,2)) (.leaf (2,4,4,12,2))) (.node 6764 (.leaf (1,1,6,1,3)) (.leaf (2,4,10,1,3)))))) (.node 8998 (.node 7799 (.node 7079 (.node 7004 (.leaf (2,4,8,2,3)) (.leaf (2,4,4,3,3))) (.node 7739 (.leaf (2,4,9,3,3)) (.leaf (2,4,9,7,3)))) (.node 8494 (.node 8294 (.leaf (2,4,2,8,3)) (.leaf (2,4,2,11,3))) (.node 8795 (.leaf (1,1,5,12,3)) (.leaf (2,1,3,1,4))))) (.node 10319 (.node 10274 (.node 9344 (.leaf (1,4,5,2,4)) (.leaf (2,4,6,4,4))) (.node 10295 (.leaf (2,4,2,10,4)) (.leaf (2,1,4,10,4)))) (.node 11570 (.node 10664 (.leaf (2,4,5,10,4)) (.leaf (2,4,6,12,4))) (.node 11630 (.leaf (2,1,1,5,5)) (.leaf (2,1,5,5,5))))))) (.node 15944 (.node 14609 (.node 12524 (.node 11684 (.leaf (2,4,6,5,5)) (.node 12209 (.leaf (2,4,8,5,5)) (.leaf (2,4,10,8,5)))) (.node 12854 (.node 12584 (.leaf (2,4,9,10,5)) (.leaf (2,4,2,11,5))) (.node 13394 (.leaf (2,4,9,12,5)) (.leaf (2,4,1,3,6))))) (.node 14969 (.node 14774 (.node 14729 (.leaf (2,4,5,10,6)) (.leaf (2,4,2,11,6))) (.node 14944 (.leaf (2,4,5,11,6)) (.leaf (1,1,6,12,6)))) (.node 15658 (.node 15479 (.leaf (2,4,7,12,6)) (.leaf (2,4,8,2,7))) (.node 15763 (.leaf (1,4,9,3,7)) (.leaf (1,4,5,4,7)))))) (.node 19289 (.node 17609 (.node 16319 (.node 16304 (.leaf (2,4,6,5,7)) (.leaf (2,4,8,7,7))) (.node 16754 (.leaf (2,4,9,7,7)) (.leaf (2,4,5,10,7)))) (.node 18839 (.node 17819 (.leaf (2,4,7,2,8)) (.leaf (2,4,10,3,8))) (.node 19183 (.leaf (2,4,1,10,8)) (.leaf (1,4,2,12,8))))) (.node 22679 (.node 22394 (.node 21914 (.leaf (2,4,9,12,8)) (.leaf (2,4,8,2,10))) (.node 22634 (.leaf (2,4,7,5,10)) (.leaf (2,4,1,7,10)))) (.node 22754 (.node 22739 (.leaf (2,4,4,7,10)) (.leaf (2,4,8,7,10))) (.node 23263 (.leaf (2,4,9,7,10)) (.leaf (1,4,10,10,10)))))))) (.node 32609 (.node 28288 (.node 25514 (.node 24559 (.node 23519 (.leaf (2,4,10,11,10)) (.node 23549 (.leaf (2,4,5,12,10)) (.leaf (2,4,7,12,10)))) (.node 25334 (.node 25049 (.leaf (1,1,9,5,11)) (.leaf (2,4,8,8,11))) (.node 25454 (.leaf (2,4,5,10,11)) (.leaf (2,4,2,11,11))))) (.node 27479 (.node 26609 (.node 25709 (.leaf (2,4,6,11,11)) (.leaf (2,4,8,12,11))) (.node 26669 (.leaf (2,4,2,5,12)) (.leaf (2,4,6,5,12)))) (.node 27779 (.node 27599 (.leaf (2,4,5,10,12)) (.leaf (2,4,2,11,12))) (.node 28214 (.leaf (2,4,3,12,12)) (.leaf (2,4,10,1,13)))))) (.node 30674 (.node 29939 (.node 29624 (.node 29099 (.leaf (1,4,4,2,13)) (.leaf (2,4,3,7,13))) (.node 29780 (.leaf (2,4,5,10,13)) (.leaf (2,1,5,11,13)))) (.node 30599 (.node 30419 (.leaf (2,4,4,12,13)) (.leaf (2,4,3,2,14))) (.node 30644 (.leaf (2,4,4,3,14)) (.leaf (2,4,7,3,14))))) (.node 31814 (.node 31334 (.node 31019 (.leaf (2,4,9,3,14)) (.leaf (2,4,10,5,14))) (.node 31589 (.leaf (2,4,9,7,14)) (.leaf (2,4,4,9,14)))) (.node 32069 (.node 32054 (.leaf (2,4,8,10,14)) (.leaf (2,4,2,12,14))) (.node 32404 (.leaf (2,4,3,12,14)) (.leaf (1,1,4,1,15))))))) (.node 36749 (.node 34604 (.node 34034 (.node 32720 (.node 32639 (.leaf (2,4,6,2,15)) (.leaf (2,4,8,2,15))) (.node 33104 (.leaf (2,1,3,3,15)) (.leaf (2,4,6,5,15)))) (.node 34544 (.node 34184 (.leaf (2,4,2,11,15)) (.leaf (2,4,1,12,15))) (.node 34559 (.leaf (2,4,3,1,16)) (.leaf (2,4,4,1,16))))) (.node 35504 (.node 34889 (.node 34814 (.leaf (2,4,7,1,16)) (.leaf (2,4,10,2,16))) (.node 35099 (.leaf (2,4,4,3,16)) (.leaf (2,4,7,4,16)))) (.node 36329 (.node 36284 (.leaf (2,4,1,7,16)) (.leaf (2,4,9,11,16))) (.node 36404 (.leaf (2,4,1,12,16)) (.leaf (2,4,6,12,16)))))) (.node 39254 (.node 38579 (.node 37784 (.node 37364 (.leaf (2,4,7,1,17)) (.leaf (2,4,4,5,17))) (.node 37844 (.leaf (2,4,10,7,17)) (.leaf (2,4,3,8,17)))) (.node 38849 (.node 38818 (.leaf (2,4,8,12,17)) (.leaf (1,4,2,1,18))) (.node 39044 (.leaf (2,4,4,1,18)) (.leaf (2,4,6,2,18))))) (.node 40520 (.node 39899 (.node 39479 (.leaf (2,4,9,3,18)) (.leaf (2,4,2,5,18))) (.node 40514 (.leaf (2,4,8,7,18)) (.leaf (2,4,5,11,18)))) (.node 40649 (.node 40619 (.leaf (2,1,6,11,18)) (.leaf (2,4,1,12,18))) (.node 40709 (.leaf (2,4,3,12,18)) (.leaf (2,4,7,12,18)))))))))

set_option maxRecDepth 100000 in
private def t3 : Tree :=
  (.node 27118 (.node 26309 (.leaf (1,1,6,3,5)) (.leaf (2,4,4,3,12))) (.node 31213 (.leaf (1,4,3,8,12)) (.node 32459 (.leaf (1,4,1,7,14)) (.leaf (2,4,7,1,15)))))

set_option maxRecDepth 100000 in
private def t4 : Tree :=
  (.node 23390 (.leaf (2,3,6,10,2)) (.node 35171 (.leaf (2,1,8,11,10)) (.leaf (2,3,1,5,16))))

set_option maxRecDepth 100000 in
private def t5 : Tree :=
  (.node 29834 (.node 17399 (.node 11444 (.node 7033 (.node 5639 (.leaf (1,1,1,3,2)) (.node 6629 (.leaf (2,4,1,8,2)) (.leaf (2,4,1,1,3)))) (.node 11083 (.leaf (1,4,6,3,3)) (.node 11314 (.leaf (1,4,1,2,5)) (.leaf (1,1,6,3,5))))) (.node 14263 (.node 13844 (.leaf (2,4,3,4,5)) (.node 14144 (.leaf (2,4,9,5,6)) (.leaf (2,4,7,7,6)))) (.node 15569 (.node 14975 (.leaf (1,4,4,8,6)) (.leaf (2,1,8,12,6))) (.node 16984 (.leaf (2,4,3,3,7)) (.leaf (1,1,10,11,7)))))) (.node 25199 (.node 18134 (.node 17759 (.leaf (2,4,4,1,8)) (.node 17885 (.leaf (2,4,6,3,8)) (.leaf (2,1,4,4,8)))) (.node 18914 (.node 18589 (.leaf (2,4,9,5,8)) (.leaf (1,1,7,8,8))) (.node 22639 (.leaf (2,4,6,10,8)) (.leaf (1,1,2,7,10))))) (.node 27118 (.node 26144 (.leaf (2,4,7,9,11)) (.node 26294 (.leaf (2,4,4,2,12)) (.leaf (2,4,3,3,12)))) (.node 28184 (.node 28109 (.leaf (1,4,3,8,12)) (.leaf (2,4,3,1,13))) (.node 28289 (.leaf (2,4,8,1,13)) (.leaf (2,4,4,2,13))))))) (.node 37829 (.node 35561 (.node 33449 (.node 29966 (.leaf (2,4,8,11,13)) (.node 32369 (.leaf (2,3,6,12,13)) (.leaf (2,4,1,1,15)))) (.node 34904 (.node 34739 (.leaf (2,4,7,7,15)) (.leaf (2,4,5,2,16))) (.node 35069 (.leaf (2,4,5,3,16)) (.leaf (2,4,5,4,16))))) (.node 36674 (.node 35699 (.leaf (2,3,5,7,16)) (.node 36074 (.leaf (2,4,3,8,16)) (.leaf (2,4,6,10,16)))) (.node 37109 (.node 36995 (.leaf (2,4,2,1,17)) (.leaf (2,1,2,3,17))) (.node 37664 (.leaf (2,4,9,3,17)) (.leaf (2,4,2,7,17)))))) (.node 39149 (.node 38414 (.node 38096 (.leaf (2,4,2,8,17)) (.node 38144 (.leaf (2,3,9,9,17)) (.leaf (2,4,1,10,17)))) (.node 38879 (.node 38834 (.leaf (2,4,8,11,17)) (.leaf (2,4,3,1,18))) (.node 39089 (.leaf (2,4,6,1,18)) (.leaf (2,4,9,2,18))))) (.node 39523 (.node 39224 (.leaf (2,4,2,3,18)) (.node 39379 (.leaf (2,4,7,3,18)) (.leaf (1,1,7,4,18)))) (.node 39839 (.node 39569 (.leaf (1,4,5,5,18)) (.leaf (2,4,8,5,18))) (.node 39854 (.leaf (2,4,4,7,18)) (.leaf (2,4,5,7,18))))))))

set_option maxRecDepth 100000 in
private def t6 : Tree :=
  (.node 18995 (.node 13445 (.leaf (2,1,7,12,5)) (.node 15980 (.leaf (2,1,5,3,6)) (.leaf (2,1,9,5,7)))) (.node 23390 (.leaf (2,1,1,11,8)) (.node 27470 (.leaf (2,1,8,11,10)) (.leaf (2,1,5,10,12)))))

set_option maxRecDepth 100000 in
private def t7 : Tree :=
  (.node 15374 (.node 6839 (.node 3419 (.leaf (2,3,7,7,1)) (.leaf (2,4,7,7,1))) (.node 7153 (.leaf (2,4,4,2,3)) (.node 14594 (.leaf (1,4,3,4,3)) (.leaf (2,4,4,10,6))))) (.node 29354 (.node 17954 (.leaf (2,4,1,2,7)) (.node 27674 (.leaf (2,4,8,4,8)) (.leaf (2,4,7,11,12)))) (.node 33059 (.leaf (2,4,9,8,13)) (.node 36761 (.leaf (2,4,3,5,15)) (.leaf (2,3,8,1,17))))))

set_option maxRecDepth 100000 in
private def t8 : Tree :=
  (.node 28790 (.node 15215 (.node 10540 (.leaf (2,1,4,9,3)) (.node 12460 (.leaf (1,3,9,11,4)) (.leaf (1,3,5,10,5)))) (.node 19195 (.leaf (2,1,2,1,7)) (.node 28465 (.leaf (1,3,3,12,8)) (.leaf (1,3,5,3,13))))) (.node 33820 (.node 31885 (.leaf (2,1,5,5,13)) (.node 31985 (.leaf (1,3,2,11,14)) (.leaf (2,1,9,11,14)))) (.node 37085 (.leaf (1,3,10,9,15)) (.node 39460 (.leaf (2,1,8,3,17)) (.leaf (1,3,1,5,18))))))

set_option maxRecDepth 100000 in
private def t9 : Tree :=
  (.node 38815 (.leaf (2,1,6,4,5)) (.leaf (1,3,2,1,18)))

set_option maxRecDepth 100000 in
private def t10 : Tree :=
  (.leaf (2,4,9,1,6))

set_option maxRecDepth 100000 in
private def t11 : Tree :=
  (.node 19280 (.node 9214 (.node 6191 (.node 5260 (.node 3725 (.node 3710 (.leaf (2,1,3,2,1)) (.leaf (2,1,5,9,1))) (.node 5255 (.leaf (2,1,6,9,1)) (.leaf (2,1,9,5,2)))) (.node 6101 (.node 5855 (.leaf (1,3,9,5,2)) (.leaf (2,1,5,9,2))) (.node 6170 (.leaf (2,3,10,10,2)) (.leaf (2,1,4,11,2))))) (.node 7376 (.node 6835 (.node 6350 (.leaf (2,3,5,11,2)) (.leaf (2,1,5,12,2))) (.node 7340 (.leaf (1,3,4,2,3)) (.leaf (2,1,5,5,3)))) (.node 8150 (.node 8029 (.leaf (2,3,7,5,3)) (.leaf (1,1,7,9,3))) (.node 8170 (.leaf (2,1,4,10,3)) (.node 8240 (.leaf (1,3,5,10,3)) (.leaf (2,1,10,10,3))))))) (.node 13564 (.node 10480 (.node 10025 (.node 9764 (.leaf (1,1,9,3,4)) (.leaf (2,4,1,7,4))) (.node 10145 (.leaf (2,1,8,8,4)) (.leaf (2,1,5,9,4)))) (.node 11576 (.node 10946 (.leaf (1,3,5,11,4)) (.leaf (2,3,3,1,5))) (.node 12521 (.leaf (2,3,1,5,5)) (.leaf (2,3,9,10,5))))) (.node 17105 (.node 14720 (.node 14306 (.leaf (1,1,2,4,6)) (.leaf (2,3,7,8,6))) (.node 16375 (.leaf (2,1,2,11,6)) (.leaf (1,3,2,8,7)))) (.node 18725 (.node 17570 (.leaf (2,1,7,12,7)) (.leaf (2,1,5,2,8))) (.node 18731 (.leaf (2,1,5,9,8)) (.node 18800 (.leaf (2,3,5,9,8)) (.leaf (2,1,10,9,8)))))))) (.node 30655 (.node 24980 (.node 22835 (.node 22195 (.node 21716 (.leaf (2,1,9,12,8)) (.leaf (2,3,6,1,10))) (.node 22310 (.leaf (1,3,5,4,10)) (.leaf (2,1,2,5,10)))) (.node 23420 (.node 23015 (.leaf (2,1,4,8,10)) (.leaf (2,1,5,9,10))) (.node 23785 (.leaf (2,1,10,11,10)) (.leaf (1,3,1,1,11))))) (.node 27440 (.node 26525 (.node 26320 (.leaf (2,1,4,8,11)) (.leaf (1,3,5,3,12))) (.node 26966 (.leaf (2,1,8,4,12)) (.leaf (2,3,4,7,12)))) (.node 28580 (.node 27814 (.leaf (2,1,3,10,12)) (.leaf (1,1,6,12,12))) (.node 29155 (.leaf (2,1,2,4,13)) (.node 30305 (.leaf (1,3,7,7,13)) (.leaf (2,1,7,1,14))))))) (.node 35885 (.node 33925 (.node 32474 (.node 32036 (.leaf (1,3,8,3,14)) (.leaf (2,3,1,12,14))) (.node 32780 (.leaf (2,4,8,1,15)) (.leaf (2,1,7,3,15)))) (.node 34085 (.node 33985 (.leaf (1,3,6,10,15)) (.leaf (1,3,10,10,15))) (.node 35291 (.leaf (2,1,6,11,15)) (.leaf (2,3,9,5,16))))) (.node 38576 (.node 37430 (.node 36860 (.leaf (2,1,5,9,16)) (.leaf (2,1,4,2,17))) (.node 38335 (.leaf (2,1,9,5,17)) (.leaf (1,3,3,11,17)))) (.node 39986 (.node 39160 (.leaf (2,3,8,12,17)) (.leaf (1,3,3,3,18))) (.node 40175 (.leaf (2,3,3,8,18)) (.node 40280 (.leaf (2,1,5,9,18)) (.leaf (2,1,1,10,18)))))))))

set_option maxRecDepth 100000 in
private def t12 : Tree :=
  (.node 23905 (.node 16645 (.node 11530 (.leaf (2,3,2,10,2)) (.node 14321 (.leaf (1,3,9,4,5)) (.leaf (2,3,8,8,6)))) (.node 22745 (.leaf (1,3,9,9,7)) (.node 23360 (.leaf (2,1,9,7,10)) (.leaf (2,1,6,11,10))))) (.node 35216 (.node 27530 (.leaf (1,3,9,1,11)) (.node 27535 (.leaf (2,1,9,10,12)) (.leaf (1,3,9,10,12)))) (.node 36905 (.node 35620 (.leaf (2,3,4,5,16)) (.leaf (1,3,9,7,16))) (.node 38870 (.leaf (2,1,7,2,17)) (.leaf (2,1,6,1,18))))))

set_option maxRecDepth 100000 in
private def t13 : Tree :=
  (.node 22109 (.node 11219 (.leaf (2,4,10,7,2)) (.leaf (2,4,10,2,5))) (.node 30359 (.leaf (2,4,10,3,10)) (.leaf (2,4,10,1,14))))

set_option maxRecDepth 100000 in
private def t14 : Tree :=
  (.node 27214 (.node 13154 (.node 5990 (.leaf (2,4,5,1,2)) (.node 8848 (.leaf (2,1,3,10,2)) (.leaf (1,4,6,1,4)))) (.node 18464 (.leaf (2,4,7,1,6)) (.node 18694 (.leaf (2,4,9,7,8)) (.leaf (1,1,3,9,8))))) (.node 31475 (.node 28454 (.leaf (1,1,10,8,12)) (.node 31378 (.leaf (2,4,4,3,13)) (.leaf (1,4,1,8,14)))) (.node 36929 (.node 35249 (.leaf (2,1,8,8,14)) (.leaf (2,4,6,5,16))) (.node 39898 (.leaf (2,4,8,2,17)) (.leaf (1,4,8,7,18))))))

set_option maxRecDepth 100000 in
private def t15 : Tree :=
  (.node 13736 (.node 6731 (.leaf (2,1,7,10,2)) (.node 12116 (.leaf (2,3,8,1,3)) (.leaf (2,3,4,8,5)))) (.node 26165 (.leaf (2,3,2,5,6)) (.node 35996 (.leaf (2,1,6,2,12)) (.leaf (2,3,1,10,16)))))

set_option maxRecDepth 100000 in
private def t16 : Tree :=
  (.node 32129 (.node 23504 (.leaf (2,4,9,12,2)) (.node 31340 (.leaf (2,4,4,12,10)) (.leaf (2,1,10,7,14)))) (.node 36359 (.leaf (2,4,7,12,14)) (.node 38474 (.leaf (2,4,3,12,16)) (.leaf (2,4,1,12,17)))))

set_option maxRecDepth 100000 in
private def t17 : Tree :=
  (.node 24538 (.node 12644 (.node 6851 (.node 5249 (.leaf (2,1,2,7,1)) (.leaf (2,4,8,5,2))) (.node 8390 (.leaf (2,3,5,2,3)) (.node 9989 (.leaf (2,1,9,11,3)) (.leaf (2,4,5,8,4))))) (.node 16796 (.node 13064 (.leaf (2,4,6,11,5)) (.leaf (2,4,1,1,6))) (.node 18434 (.leaf (2,3,8,10,7)) (.node 21929 (.leaf (2,4,7,7,8)) (.leaf (2,4,9,2,10)))))) (.node 31603 (.node 26233 (.node 25289 (.leaf (1,4,7,5,11)) (.leaf (2,4,2,10,11))) (.node 28439 (.leaf (1,4,10,2,12)) (.node 31259 (.leaf (2,4,3,3,13)) (.leaf (2,4,4,7,14))))) (.node 34934 (.node 32878 (.leaf (1,4,5,9,14)) (.leaf (1,4,2,4,15))) (.node 36689 (.leaf (2,4,7,3,16)) (.node 36869 (.leaf (2,4,3,1,17)) (.leaf (2,4,4,2,17)))))))

set_option maxRecDepth 100000 in
private def t18 : Tree :=
  (.node 14713 (.leaf (2,4,6,1,6)) (.node 28424 (.leaf (1,4,1,11,6)) (.leaf (2,4,2,3,13))))

set_option maxRecDepth 100000 in
private def t19 : Tree :=
  (.node 25055 (.node 10715 (.node 6745 (.node 4910 (.node 2720 (.leaf (2,1,2,1,1)) (.leaf (2,1,5,3,1))) (.node 6425 (.leaf (2,1,8,3,2)) (.leaf (2,1,10,12,2)))) (.node 7805 (.node 7016 (.leaf (1,3,9,1,3)) (.leaf (2,3,5,3,3))) (.node 10510 (.leaf (2,1,3,8,3)) (.leaf (1,3,7,11,4))))) (.node 14945 (.node 11585 (.node 10970 (.leaf (2,1,10,12,4)) (.leaf (2,1,5,1,5))) (.node 12866 (.leaf (2,1,2,5,5)) (.leaf (2,3,10,12,5)))) (.node 19180 (.node 15200 (.leaf (2,1,6,12,6)) (.leaf (2,1,1,1,7))) (.node 21725 (.leaf (1,3,2,12,8)) (.node 22880 (.leaf (2,1,7,1,10)) (.leaf (2,1,7,8,10))))))) (.node 32450 (.node 28375 (.node 26306 (.node 25496 (.leaf (2,1,9,8,11)) (.leaf (2,3,5,11,11))) (.node 26540 (.leaf (2,3,4,3,12)) (.leaf (2,1,9,4,12)))) (.node 29906 (.node 29359 (.leaf (1,3,10,2,13)) (.leaf (1,1,10,8,13))) (.node 30715 (.leaf (2,3,2,12,13)) (.node 32000 (.leaf (1,3,1,4,14)) (.leaf (2,1,10,11,14)))))) (.node 37324 (.node 35725 (.node 33760 (.leaf (2,1,7,1,15)) (.leaf (1,3,6,9,15))) (.node 35840 (.leaf (1,3,5,8,16)) (.leaf (2,1,2,9,16)))) (.node 37675 (.node 37670 (.leaf (1,1,2,5,17)) (.leaf (2,1,3,7,17))) (.node 38879 (.leaf (1,3,3,7,17)) (.node 39505 (.leaf (2,4,6,1,18)) (.leaf (1,3,4,5,18))))))))

set_option maxRecDepth 100000 in
private def t20 : Tree :=
  (.node 24835 (.node 13100 (.leaf (1,3,3,4,2)) (.node 14650 (.leaf (2,1,4,1,6)) (.leaf (1,3,8,10,6)))) (.node 26975 (.leaf (1,3,5,7,11)) (.node 31630 (.leaf (2,1,5,7,12)) (.leaf (1,3,7,9,14)))))

set_option maxRecDepth 100000 in
private def t21 : Tree :=
  (.node 34739 (.node 28184 (.leaf (2,4,6,3,8)) (.leaf (2,4,8,1,13))) (.node 37664 (.leaf (2,4,5,2,16)) (.leaf (2,4,2,7,17))))

set_option maxRecDepth 100000 in
private def t22 : Tree :=
  (.node 15671 (.node 6755 (.leaf (1,3,3,5,1)) (.node 7820 (.leaf (2,1,10,1,3)) (.leaf (2,1,4,8,3)))) (.node 15821 (.leaf (2,3,10,3,7)) (.node 34145 (.leaf (2,3,9,4,7)) (.leaf (2,1,10,11,15)))))

set_option maxRecDepth 100000 in
private def t23 : Tree :=
  (.node 27410 (.leaf (1,3,10,12,4)) (.leaf (2,1,1,10,12)))

set_option maxRecDepth 100000 in
private def t24 : Tree :=
  (.node 15709 (.node 8368 (.leaf (2,4,10,7,1)) (.leaf (1,4,7,11,3))) (.node 23389 (.leaf (1,1,2,4,7)) (.node 36073 (.leaf (1,1,8,11,10)) (.leaf (1,4,6,10,16)))))

set_option maxRecDepth 100000 in
private def t25 : Tree :=
  (.node 24881 (.node 17030 (.leaf (2,1,9,3,5)) (.leaf (2,1,2,12,7))) (.node 34241 (.leaf (2,3,8,7,11)) (.leaf (2,3,5,12,15))))

set_option maxRecDepth 100000 in
private def t26 : Tree :=
  (.leaf (2,1,7,1,12))

set_option maxRecDepth 100000 in
private def t27 : Tree :=
  (.node 30506 (.node 19303 (.leaf (1,4,5,3,6)) (.leaf (1,4,10,12,8))) (.node 35540 (.leaf (2,3,9,2,14)) (.leaf (2,1,4,7,16))))

set_option maxRecDepth 100000 in
private def t28 : Tree :=
  (.node 40124 (.leaf (1,4,7,1,7)) (.leaf (2,4,1,9,18)))

set_option maxRecDepth 100000 in
private def t29 : Tree :=
  (.node 9490 (.leaf (1,3,7,8,1)) (.leaf (1,3,5,5,4)))

set_option maxRecDepth 100000 in
private def t30 : Tree :=
  (.leaf (2,4,5,10,1))

set_option maxRecDepth 100000 in
private def t31 : Tree :=
  (.leaf (2,1,7,2,11))

set_option maxRecDepth 100000 in
private def t32 : Tree :=
  (.node 23801 (.node 11320 (.node 5020 (.leaf (2,3,5,7,1)) (.node 10526 (.leaf (1,3,4,4,2)) (.leaf (2,3,8,11,4)))) (.node 14680 (.leaf (1,3,6,3,5)) (.node 15970 (.leaf (1,3,10,10,6)) (.leaf (1,3,8,5,7))))) (.node 27115 (.node 24560 (.leaf (2,3,2,1,11)) (.node 24790 (.leaf (2,1,9,5,11)) (.leaf (1,3,2,7,11)))) (.node 31760 (.leaf (1,3,3,8,12)) (.node 36415 (.leaf (2,1,5,10,14)) (.leaf (1,3,7,12,16))))))

set_option maxRecDepth 100000 in
private def t33 : Tree :=
  (.node 24344 (.node 17714 (.node 12089 (.leaf (2,4,6,10,2)) (.leaf (2,4,2,8,5))) (.node 23399 (.leaf (2,4,3,3,8)) (.leaf (2,4,8,11,10)))) (.node 31004 (.node 28079 (.leaf (2,4,5,4,11)) (.leaf (2,4,1,1,13))) (.node 34724 (.leaf (2,4,9,5,14)) (.node 37739 (.leaf (2,4,4,2,16)) (.leaf (2,4,7,7,17))))))

set_option maxRecDepth 100000 in
private def t34 : Tree :=
  (.node 39965 (.leaf (1,3,6,9,13)) (.leaf (2,1,2,8,18)))

set_option maxRecDepth 100000 in
private def t35 : Tree :=
  (.node 8009 (.leaf (2,4,2,4,1)) (.node 12830 (.leaf (2,4,5,9,3)) (.leaf (2,1,8,12,5))))

set_option maxRecDepth 100000 in
private def t36 : Tree :=
  (.node 7304 (.node 2579 (.leaf (1,4,5,2,1)) (.leaf (2,4,6,2,1))) (.node 16919 (.leaf (2,4,2,5,3)) (.leaf (2,4,5,11,7))))

set_option maxRecDepth 100000 in
private def t37 : Tree :=
  (.leaf (1,4,4,8,10))

set_option maxRecDepth 100000 in
private def t38 : Tree :=
  (.node 37865 (.leaf (1,3,5,9,2)) (.leaf (2,1,5,8,17)))

set_option maxRecDepth 100000 in
private def t39 : Tree :=
  (.leaf (1,3,9,11,17))

set_option maxRecDepth 100000 in
private def t40 : Tree :=
  (.leaf (2,4,10,12,18))

set_option maxRecDepth 100000 in
private def tree (r : ℕ) : Tree :=
  if r < 11084875624633230494200202886563118850441 then
    if r < 593783678966863030035641 then
      if r < 28059810762433 then
        if r < 107 then
          if r < 11 then
            if r < 3 then
              .nil
            else
              t0
          else
            if r < 33 then
              t1
            else
              .nil
        else
          if r < 1177 then
            if r < 321 then
              t2
            else
              .nil
          else
            if r < 3531 then
              t3
            else
              t4
      else
        if r < 3002399751580331 then
          if r < 308657918386763 then
            if r < 84179432287299 then
              t5
            else
              t6
          else
            if r < 925973755160289 then
              t7
            else
              .nil
        else
          if r < 33026397267383641 then
            if r < 9007199254740993 then
              t8
            else
              .nil
          else
            if r < 99079191802150923 then
              t9
            else
              t10
    else
      if r < 16661457665631444624566660267373874553 then
        if r < 63534853649454344213813587 then
          if r < 6531620468635493330392051 then
            if r < 1781351036900589090106923 then
              t11
            else
              .nil
          else
            if r < 19594861405906479991176153 then
              t12
            else
              t13
        else
          if r < 698883390143997786351949457 then
            if r < 190604560948363032641440761 then
              t14
            else
              t15
          else
            if r < 2096650170431993359055848371 then
              t16
            else
              .nil
      else
        if r < 1007715965875748226745472989687556259131 then
          if r < 183276034321945890870233262941112620083 then
            if r < 49984372996894333873699980802121623659 then
              t17
            else
              .nil
          else
            if r < 549828102965837672610699788823337860249 then
              t18
            else
              .nil
        else
          if r < 3023147897627244680236418969062668777393 then
            if r < 1782775970222564574828632648609004577171 then
              t19
            else
              t20
          else
            if r < 5348327910667693724485897945827013731513 then
              .nil
            else
              t21
  else
    if r < 598365293571347585260823460434365822520631064642318019561687971 then
      if r < 28276319304755885860859238212995995941979206428025723 then
        if r < 107825608348705060261765609896568519727017 then
          if r < 33254626873899691482600608659689356551323 then
            if r < 19610535672448210323114959134699050348881 then
              t22
            else
              t23
          else
            if r < 58831607017344630969344877404097151046643 then
              .nil
            else
              .nil
        else
          if r < 1186081691835755662879421708862253716997187 then
            if r < 323476825046115180785296829689705559181051 then
              t24
            else
              t25
          else
            if r < 3558245075507266988638265126586761150991561 then
              t26
            else
              .nil
      else
        if r < 3025566165608879787111938488790571565791775087798752361 then
          if r < 311039512352314744469451620342955955361771270708282953 then
            if r < 84828957914267657582577714638987987825937619284077169 then
              t27
            else
              .nil
          else
            if r < 933118537056944233408354861028867866085313812124848859 then
              t28
            else
              .nil
        else
          if r < 33281227821697677658231323376696287223709525965786275971 then
            if r < 9076698496826639361335815466371714697375325263396257083 then
              t29
            else
              t30
          else
            if r < 99843683465093032974693970130088861671128577897358827913 then
              t31
            else
              .nil
    else
      if r < 16790016904419680559860760216496235859777465915833466096913702354021954793443 then
        if r < 64025086412134191622908110266477143009707523916728028093100612897 then
          if r < 6582018229284823437869058064778024047726941711065498215178567681 then
            if r < 1795095880714042755782470381303097467561893193926954058685063913 then
              t32
            else
              t33
          else
            if r < 19746054687854470313607174194334072143180825133196494645535703043 then
              t34
            else
              .nil
        else
          if r < 704275950533476107851989212931248573106782763084008309024106741867 then
            if r < 192075259236402574868724330799431429029122571750184084279301838691 then
              t35
            else
              .nil
          else
            if r < 2112827851600428323555967638793745719320348289252024927072320225601 then
              .nil
            else
              .nil
      else
        if r < 1796531808772905819905101343165097236996188852994180872369766151880349162898401 then
          if r < 184690185948616486158468362381458594457552125074168127066050725894241502727873 then
            if r < 50370050713259041679582280649488707579332397747500398290741107062065864380329 then
              t36
            else
              .nil
          else
            if r < 554070557845849458475405087144375783372656375222504381198152177682724508183619 then
              t37
            else
              .nil
        else
          if r < 19761849896501964018956114774816069606958077382935989596067427670683840791882411 then
            if r < 5389595426318717459715304029495291710988566558982542617109298455641047488695203 then
              t38
            else
              .nil
          else
            if r < 59285549689505892056868344324448208820874232148807968788202283012051522375647233 then
              t39
            else
              t40

private theorem mem_divisors {ι : Type*} [DecidableEq ι] (pos : Fin primes.length → ι) (i : ι) :
    tokenMultiplier primes pos i ∈ divisors := by
  let flags : Fin 6 → Bool := fun j => decide (pos j = i)
  have enumerated : ∀ b : Fin 6 → Bool,
      (∏ j : Fin 6, if b j then primes[j] else 1) ∈ divisors := by decide +kernel
  simpa [tokenMultiplier, flags] using enumerated flags

set_option maxRecDepth 8192 in
private theorem divisors_quot : ∀ r ∈ divisors, ∀ d ∈ divisors, d ∣ r → r / d ∈ divisors := by
  decide +kernel

/-- A reachable pair: the unused product and the residues.  Once the product is one,
every state other than `base` is allowed. -/
private def allowed (r : ℕ) (s : State) : Prop :=
  r ∈ divisors ∧ (if r = 1 then s ≠ base else s ∈ (tree r).toList)

private def closedRow (r : ℕ) (s : State) : Bool :=
  divisors.all fun d =>
    !(decide (d ∣ r) && live (advance d s)) ||
      (if r / d = 1 then decide (advance d s ≠ base) else (tree (r / d)).mem (advance d s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s1 : ((tree 3).toList).all (closedRow 3) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s2 : ((tree 11).toList).all (closedRow 11) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : ((tree 107).toList).all (closedRow 107) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : ((tree 1177).toList).all (closedRow 1177) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s7 : ((tree 3531).toList).all (closedRow 3531) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : ((tree 28059810762433).toList).all (closedRow 28059810762433) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s9 : ((tree 84179432287299).toList).all (closedRow 84179432287299) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : ((tree 308657918386763).toList).all (closedRow 308657918386763) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : ((tree 3002399751580331).toList).all (closedRow 3002399751580331) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : ((tree 33026397267383641).toList).all (closedRow 33026397267383641) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s15 : ((tree 99079191802150923).toList).all (closedRow 99079191802150923) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : ((tree 593783678966863030035641).toList).all (closedRow 593783678966863030035641) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : ((tree 6531620468635493330392051).toList).all (closedRow 6531620468635493330392051) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s19 : ((tree 19594861405906479991176153).toList).all (closedRow 19594861405906479991176153) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : ((tree 63534853649454344213813587).toList).all (closedRow 63534853649454344213813587) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s21 : ((tree 190604560948363032641440761).toList).all (closedRow 190604560948363032641440761) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : ((tree 698883390143997786351949457).toList).all (closedRow 698883390143997786351949457) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : ((tree 16661457665631444624566660267373874553).toList).all (closedRow 16661457665631444624566660267373874553) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : ((tree 183276034321945890870233262941112620083).toList).all (closedRow 183276034321945890870233262941112620083) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : ((tree 1007715965875748226745472989687556259131).toList).all (closedRow 1007715965875748226745472989687556259131) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s29 : ((tree 1782775970222564574828632648609004577171).toList).all (closedRow 1782775970222564574828632648609004577171) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s31 : ((tree 5348327910667693724485897945827013731513).toList).all (closedRow 5348327910667693724485897945827013731513) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : ((tree 11084875624633230494200202886563118850441).toList).all (closedRow 11084875624633230494200202886563118850441) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s33 : ((tree 19610535672448210323114959134699050348881).toList).all (closedRow 19610535672448210323114959134699050348881) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : ((tree 107825608348705060261765609896568519727017).toList).all (closedRow 107825608348705060261765609896568519727017) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s37 : ((tree 323476825046115180785296829689705559181051).toList).all (closedRow 323476825046115180785296829689705559181051) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : ((tree 1186081691835755662879421708862253716997187).toList).all (closedRow 1186081691835755662879421708862253716997187) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : ((tree 28276319304755885860859238212995995941979206428025723).toList).all (closedRow 28276319304755885860859238212995995941979206428025723) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : ((tree 311039512352314744469451620342955955361771270708282953).toList).all (closedRow 311039512352314744469451620342955955361771270708282953) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : ((tree 3025566165608879787111938488790571565791775087798752361).toList).all (closedRow 3025566165608879787111938488790571565791775087798752361) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s45 : ((tree 9076698496826639361335815466371714697375325263396257083).toList).all (closedRow 9076698496826639361335815466371714697375325263396257083) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s46 : ((tree 33281227821697677658231323376696287223709525965786275971).toList).all (closedRow 33281227821697677658231323376696287223709525965786275971) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : ((tree 598365293571347585260823460434365822520631064642318019561687971).toList).all (closedRow 598365293571347585260823460434365822520631064642318019561687971) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s49 : ((tree 1795095880714042755782470381303097467561893193926954058685063913).toList).all (closedRow 1795095880714042755782470381303097467561893193926954058685063913) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : ((tree 6582018229284823437869058064778024047726941711065498215178567681).toList).all (closedRow 6582018229284823437869058064778024047726941711065498215178567681) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s52 : ((tree 64025086412134191622908110266477143009707523916728028093100612897).toList).all (closedRow 64025086412134191622908110266477143009707523916728028093100612897) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : ((tree 16790016904419680559860760216496235859777465915833466096913702354021954793443).toList).all (closedRow 16790016904419680559860760216496235859777465915833466096913702354021954793443) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : ((tree 184690185948616486158468362381458594457552125074168127066050725894241502727873).toList).all (closedRow 184690185948616486158468362381458594457552125074168127066050725894241502727873) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : ((tree 1796531808772905819905101343165097236996188852994180872369766151880349162898401).toList).all (closedRow 1796531808772905819905101343165097236996188852994180872369766151880349162898401) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s62 : ((tree 19761849896501964018956114774816069606958077382935989596067427670683840791882411).toList).all (closedRow 19761849896501964018956114774816069606958077382935989596067427670683840791882411) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : ((tree 59285549689505892056868344324448208820874232148807968788202283012051522375647233).toList).all (closedRow 59285549689505892056868344324448208820874232148807968788202283012051522375647233) = true := by decide +kernel

private theorem closed {r : ℕ} (hr : r ∈ divisors) (h1 : r ≠ 1) :
    ((tree r).toList).all (closedRow r) = true := by
  simp only [divisors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · exact s1
  · exact s2
  · rfl
  · exact s4
  · rfl
  · exact s6
  · exact s7
  · exact s8
  · exact s9
  · exact s10
  · rfl
  · exact s12
  · rfl
  · exact s14
  · exact s15
  · exact s16
  · rfl
  · exact s18
  · exact s19
  · exact s20
  · exact s21
  · exact s22
  · rfl
  · exact s24
  · rfl
  · exact s26
  · rfl
  · exact s28
  · exact s29
  · rfl
  · exact s31
  · exact s32
  · exact s33
  · rfl
  · rfl
  · exact s36
  · exact s37
  · exact s38
  · rfl
  · exact s40
  · rfl
  · exact s42
  · rfl
  · exact s44
  · exact s45
  · exact s46
  · rfl
  · exact s48
  · exact s49
  · exact s50
  · rfl
  · exact s52
  · rfl
  · rfl
  · rfl
  · exact s56
  · rfl
  · exact s58
  · rfl
  · exact s60
  · rfl
  · exact s62
  · exact s63

private theorem next_mem {r d : ℕ} {s : State} (h : allowed r s)
    (hd : d ∈ divisors) (hdiv : d ∣ r) (hl : live (advance d s) = true) :
    allowed (r / d) (advance d s) := by
  obtain ⟨hr, hs⟩ := h
  refine ⟨divisors_quot r hr d hd hdiv, ?_⟩
  by_cases h1 : r = 1
  · subst h1
    have hd1 : d = 1 := Nat.dvd_one.mp hdiv
    subst hd1
    simp only [if_true] at hs
    simpa using unit_ne s hs
  · simp only [h1, if_false] at hs
    have H := List.all_eq_true.mp (List.all_eq_true.mp (closed hr h1) s hs) d hd
    simp only [hdiv, hl, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at H
    by_cases hq : r / d = 1
    · simp only [hq, if_true, decide_eq_true_eq] at H ⊢
      exact H
    · simp only [hq, if_false] at H ⊢
      exact Tree.mem_toList _ _ H

set_option maxRecDepth 8192 in
private theorem initial : allowed total base := by
  unfold allowed
  decide +kernel

private theorem final_bad : ¬ allowed 1 base := by
  simp [allowed]

private theorem quietBlock (pos : Fin primes.length → Fin 265) :
    ∃ t : ℕ, t < 7 ∧ ∀ j : Fin primes.length, (pos j).val / 17 ≠ t := by
  let used := Finset.univ.image (fun i : Fin primes.length => (pos i).val / 17)
  have size : used.card ≤ 6 := (Finset.card_image_le.trans (by decide))
  by_contra! h
  have sub : Finset.range 7 ⊆ used := by
    intro t ht
    obtain ⟨j,hj⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have := Finset.card_le_card sub
  simp at this
  omega

theorem obstruction (primes_prime : ∀ p ∈ primes, Nat.Prime p) (d : Fin 265 → ℕ) (hprod : (∏ i, d i) = total)
    (xs : ∀ q ∈ ({3,5,11,13,19} : Finset ℕ), ∃ x : Fin 265 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i+1) + 1 = (d i : ZMod q) * x i)) : False := by
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes primes_prime d (hprod.trans (by decide +kernel))
  obtain ⟨t, ht, hquiet⟩ := quietBlock pos
  let s : Fin 265 := ⟨17*t, by omega⟩
  let idx (j : ℕ) : Fin 265 := ⟨(17*t+j)%265, Nat.mod_lt _ (by decide)⟩
  have quiet (j : ℕ) (hj : j < 17) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 17*t+j := by
        change ((17*t+j)%265) = _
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
      change (17*t+(i+1))%265 = ((17*t+i)%265+1)%265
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
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k 265, d (idx j)
  have rzero : rem 0 = total := by
    change (∏ j ∈ Finset.Ico 0 265, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin 265, d (s+j) := by rfl
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  have trace (k : ℕ) (hk : k ≤ 265) : allowed (rem k) (X k) := by
    induction k with
    | zero => simpa [rzero,seed] using initial
    | succ k ih =>
      have hk' : k < 265 := by omega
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
  have last := trace 265 (by omega)
  have endx : X 265 = X 0 := by simp [X,idx]
  have endr : rem 265 = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact final_bad last

end Case265

namespace Case299

private abbrev primes : List ℕ := [3, 2393, 2731, 2796203, 834490119087067, 22263485343435683412693923533443917032613157943146077977190561]
private abbrev total : ℕ := 2^299+1

private def divisors : List ℕ := [1, 3, 2393, 2731, 7179, 8193, 2796203, 6535283, 8388609, 19605849, 6691313779, 7636430393, 20073941337, 22909291179, 18273977930449, 54821933791347, 834490119087067, 2503470357261201, 1996934854975351331, 2278992515226779977, 5990804564926053993, 6836977545680339931, 2333403774461614006601, 5453629088937684484961, 7000211323384842019803, 16360887266813053454883, 5583835232286642317796193, 6372525708054667852027331, 16751505696859926953388579, 19117577124164003556081993, 15249454019374820169901403083, 45748362058124460509704209249, 22263485343435683412693923533443917032613157943146077977190561, 66790456030307050238081770600331751097839473829438233931571683, 53276520426841590406576559015531293459043286957948564599417012473, 60801578472922851400067105169835337416066534342731938955707422091, 159829561280524771219729677046593880377129860873845693798251037419, 182404735418768554200201315509506012248199603028195816867122266273, 62253224507770888265624987065986481138344010080098892678054178239883, 145498177285704383400360582671415962436647216682157529921007861063763, 186759673523312664796874961197959443415032030240296678034162534719649, 436494531857113150201081748014247887309941650046472589763023583191289, 148971966247095735619640594048905649364057216121676650178583648528040019, 170013556130722295853421839677209079988817491528750075903765960773120473, 446915898741287206858921782146716948092171648365029950535750945584120057, 510040668392166887560265519031627239966452474586250227711297882319361419, 406842439820818453977238462347561328413240257228298931637711944130077291889, 1220527319462455361931715387042683985239720771684896794913135832390231875667, 18578658535536814198302193007693536644657842577220295668204930105806809574587, 55735975606610442594906579023080609933973527731660887004614790317420428723761, 44458729875539596376537147867410633190666217287288167534014397743195695311986691, 50738316460551039575563289104011048576560568078388627469867664118958396948197097, 133376189626618789129611443602231899571998651861864502602043193229587085935960073, 152214949381653118726689867312033145729681704235165882409602992356875190844591291, 51949700733043646471735186994691690246402193387951122408321630176647318352888893161, 121416791290098637704322950825898439243709439411583985535393320236667443897035653121, 155849102199130939415205560984075070739206580163853367224964890529941955058666679483, 364250373870295913112968852477695317731128318234751956606179960710002331691106959363, 124315633854173446006862302478297214759640448777367035923113661012717032818463121334273, 141874632701942198514308795682503006062924390142494515297126372012423826421739567222691, 372946901562520338020586907434891644278921346332101107769340983038151098455389364002819, 425623898105826595542926387047509018188773170427483545891379116037271479265218701668073, 339505996055747681044740948068229693508578065610989375106023408225730216627222784363899563, 1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698689]

set_option maxRecDepth 100000 in
private def t0 : Tree :=
  (.node 24580 (.node 12731 (.node 7318 (.node 4768 (.node 3484 (.node 2774 (.leaf (1,3,3,2,1)) (.node 3464 (.leaf (2,4,8,3,1)) (.leaf (2,4,10,7,1)))) (.node 3820 (.leaf (1,1,1,8,1)) (.node 4220 (.leaf (1,3,1,10,1)) (.leaf (2,1,6,12,1))))) (.node 5465 (.node 4919 (.leaf (1,4,9,2,2)) (.node 5278 (.leaf (2,4,8,3,2)) (.leaf (1,4,10,5,2)))) (.node 5764 (.node 5749 (.leaf (2,1,1,7,2)) (.leaf (1,1,9,8,2))) (.node 6305 (.leaf (1,1,10,8,2)) (.leaf (2,1,2,12,2)))))) (.node 8540 (.node 8450 (.node 7694 (.leaf (1,4,3,5,3)) (.node 7730 (.leaf (2,4,6,7,3)) (.leaf (2,1,9,7,3)))) (.node 8456 (.leaf (2,1,2,12,3)) (.node 8510 (.leaf (2,3,2,12,3)) (.leaf (2,1,6,12,3))))) (.node 10135 (.node 8968 (.leaf (2,1,8,12,3)) (.node 9478 (.leaf (1,4,3,2,4)) (.leaf (1,4,4,5,4)))) (.node 11578 (.node 10685 (.leaf (1,3,4,9,4)) (.leaf (2,1,8,12,4))) (.node 11984 (.leaf (1,4,1,5,5)) (.leaf (2,4,6,7,5))))))) (.node 17515 (.node 14870 (.node 13390 (.node 12755 (.leaf (2,3,1,12,5)) (.node 13315 (.leaf (2,1,3,12,5)) (.leaf (1,3,7,2,6)))) (.node 13843 (.leaf (1,3,1,3,6)) (.node 14054 (.leaf (1,4,9,5,6)) (.leaf (2,4,1,7,6))))) (.node 17015 (.node 15005 (.leaf (2,1,1,12,6)) (.node 16429 (.leaf (2,1,10,12,6)) (.leaf (1,1,6,8,7)))) (.node 17060 (.node 17030 (.leaf (2,1,1,12,7)) (.leaf (2,1,2,12,7))) (.node 17096 (.leaf (2,1,4,12,7)) (.leaf (2,3,6,12,7)))))) (.node 19295 (.node 18520 (.node 17774 (.leaf (1,3,1,2,8)) (.node 18010 (.leaf (2,4,7,3,8)) (.leaf (1,3,1,5,8)))) (.node 19265 (.node 19175 (.leaf (1,3,2,8,8)) (.leaf (2,1,2,12,8))) (.node 19280 (.leaf (2,1,8,12,8)) (.leaf (2,1,9,12,8))))) (.node 22864 (.node 21764 (.leaf (2,1,10,12,8)) (.node 22765 (.leaf (2,4,9,1,10)) (.leaf (1,3,10,7,10)))) (.node 23480 (.node 23450 (.leaf (1,1,6,8,10)) (.leaf (2,1,1,12,10))) (.node 23570 (.leaf (2,1,3,12,10)) (.leaf (2,1,9,12,10)))))))) (.node 36440 (.node 32060 (.node 27875 (.node 26279 (.node 25595 (.leaf (1,3,10,5,11)) (.node 26173 (.leaf (2,1,1,12,11)) (.leaf (1,4,6,2,12)))) (.node 26945 (.leaf (2,4,2,3,12)) (.node 27860 (.leaf (2,1,3,7,12)) (.leaf (2,1,9,12,12))))) (.node 29930 (.node 28109 (.leaf (2,1,10,12,12)) (.node 29885 (.leaf (2,4,3,1,13)) (.leaf (2,1,1,12,13)))) (.node 31420 (.node 30478 (.leaf (2,1,4,12,13)) (.leaf (1,4,7,2,14))) (.node 31504 (.leaf (1,3,4,8,14)) (.leaf (1,1,10,8,14)))))) (.node 34265 (.node 32444 (.node 32075 (.leaf (2,1,3,12,14)) (.node 32150 (.leaf (2,1,4,12,14)) (.leaf (2,1,9,12,14)))) (.node 33073 (.leaf (2,4,6,1,15)) (.node 34250 (.leaf (1,4,4,5,15)) (.leaf (2,1,6,12,15))))) (.node 34720 (.node 34295 (.leaf (2,1,7,12,15)) (.node 34301 (.leaf (2,1,9,12,15)) (.leaf (2,3,9,12,15)))) (.node 35659 (.node 35203 (.leaf (1,3,4,2,16)) (.leaf (1,4,3,5,16))) (.node 36365 (.leaf (1,1,1,8,16)) (.leaf (2,1,4,12,16))))))) (.node 38465 (.node 37435 (.node 36940 (.node 36775 (.leaf (2,1,9,12,16)) (.node 36838 (.leaf (1,3,9,1,17)) (.leaf (1,4,2,2,17)))) (.node 37105 (.leaf (1,3,9,2,17)) (.node 37270 (.leaf (1,3,9,3,17)) (.leaf (1,3,9,4,17))))) (.node 37765 (.node 37655 (.leaf (1,3,9,5,17)) (.node 37694 (.leaf (2,1,2,7,17)) (.leaf (2,4,4,7,17)))) (.node 38095 (.node 37930 (.leaf (1,3,9,7,17)) (.leaf (1,3,9,8,17))) (.node 38260 (.leaf (1,3,9,9,17)) (.leaf (1,3,9,10,17)))))) (.node 39460 (.node 38590 (.node 38540 (.leaf (2,1,1,12,17)) (.node 38585 (.leaf (2,1,6,12,17)) (.leaf (2,1,9,12,17)))) (.node 38606 (.node 38600 (.leaf (1,3,9,12,17)) (.leaf (2,1,10,12,17))) (.node 39013 (.leaf (2,3,10,12,17)) (.leaf (1,4,4,2,18))))) (.node 40660 (.node 39535 (.leaf (1,3,1,5,18)) (.node 40610 (.leaf (1,3,6,5,18)) (.leaf (2,1,1,12,18)))) (.node 40730 (.node 40685 (.leaf (1,3,4,12,18)) (.leaf (2,1,6,12,18))) (.node 40745 (.leaf (2,1,9,12,18)) (.leaf (2,1,10,12,18)))))))))

set_option maxRecDepth 100000 in
private def t1 : Tree :=
  (.node 23531 (.node 13505 (.node 8474 (.node 4589 (.node 4199 (.node 4154 (.leaf (2,4,2,4,1)) (.node 4160 (.leaf (2,4,1,12,1)) (.leaf (2,1,2,12,1)))) (.node 4244 (.leaf (2,4,4,12,1)) (.node 4289 (.leaf (2,4,7,12,1)) (.leaf (2,4,10,12,1))))) (.node 6311 (.node 4715 (.leaf (2,4,8,1,2)) (.node 6299 (.leaf (2,1,6,2,2)) (.leaf (2,4,1,12,2)))) (.node 6314 (.leaf (2,3,2,12,2)) (.node 8444 (.leaf (2,4,2,12,2)) (.leaf (2,4,1,12,3)))))) (.node 10280 (.node 8579 (.node 8489 (.leaf (2,4,3,12,3)) (.node 8525 (.leaf (2,4,4,12,3)) (.leaf (2,1,7,12,3)))) (.node 9446 (.leaf (2,4,10,12,3)) (.node 10250 (.leaf (2,3,2,5,4)) (.leaf (2,1,1,10,4))))) (.node 10706 (.node 10625 (.leaf (2,1,3,10,4)) (.node 10700 (.leaf (2,1,4,12,4)) (.leaf (2,1,9,12,4)))) (.node 11324 (.node 10955 (.leaf (2,3,9,12,4)) (.leaf (2,1,4,1,5))) (.node 12764 (.leaf (2,4,6,3,5)) (.leaf (2,4,3,12,5))))))) (.node 17144 (.node 15014 (.node 14879 (.node 13795 (.leaf (2,1,9,3,6)) (.node 14714 (.leaf (1,3,6,5,6)) (.leaf (2,4,1,11,6)))) (.node 14924 (.leaf (2,4,1,12,6)) (.node 14969 (.leaf (2,4,4,12,6)) (.leaf (2,4,7,12,6))))) (.node 16460 (.node 15400 (.leaf (2,4,10,12,6)) (.node 15869 (.leaf (1,3,3,2,7)) (.leaf (2,4,1,5,7)))) (.node 17024 (.node 17021 (.leaf (2,1,8,8,7)) (.leaf (2,3,1,12,7))) (.node 17114 (.leaf (2,4,1,12,7)) (.leaf (2,4,7,12,7)))))) (.node 19211 (.node 17879 (.node 17150 (.leaf (2,4,9,12,7)) (.node 17159 (.leaf (2,1,10,12,7)) (.leaf (2,4,10,12,7)))) (.node 19070 (.leaf (2,4,3,4,8)) (.node 19169 (.leaf (2,1,6,11,8)) (.leaf (2,4,1,12,8))))) (.node 22010 (.node 19259 (.leaf (2,3,4,12,8)) (.node 19289 (.leaf (2,4,7,12,8)) (.leaf (2,4,9,12,8)))) (.node 23450 (.node 22885 (.leaf (2,1,4,3,10)) (.leaf (1,3,7,8,10))) (.node 23525 (.leaf (2,1,1,12,10)) (.leaf (2,1,6,12,10)))))))) (.node 30523 (.node 27779 (.node 25640 (.node 24020 (.node 23534 (.leaf (2,3,6,12,10)) (.node 23579 (.leaf (2,4,6,12,10)) (.leaf (2,4,9,12,10)))) (.node 24794 (.leaf (2,1,6,2,11)) (.node 25595 (.leaf (2,4,2,7,11)) (.leaf (2,1,1,12,11))))) (.node 27050 (.node 26275 (.leaf (2,1,4,12,11)) (.node 26294 (.leaf (1,3,2,3,12)) (.leaf (2,4,3,3,12)))) (.node 27650 (.leaf (2,1,10,7,12)) (.node 27776 (.leaf (2,1,6,11,12)) (.leaf (2,3,3,12,12)))))) (.node 29234 (.node 27884 (.node 27824 (.leaf (2,4,3,12,12)) (.node 27839 (.leaf (2,4,6,12,12)) (.leaf (2,4,7,12,12)))) (.node 28655 (.leaf (2,4,10,12,12)) (.node 29171 (.leaf (2,1,7,4,13)) (.leaf (2,3,8,7,13))))) (.node 29939 (.node 29594 (.leaf (2,4,1,8,13)) (.node 29924 (.leaf (2,4,3,10,13)) (.leaf (2,4,3,12,13)))) (.node 30014 (.node 29975 (.leaf (2,4,4,12,13)) (.leaf (2,1,7,12,13))) (.node 30401 (.leaf (2,4,9,12,13)) (.leaf (2,3,2,2,14))))))) (.node 34319 (.node 34049 (.node 32144 (.node 32084 (.leaf (1,4,10,2,14)) (.node 32135 (.leaf (2,4,4,12,14)) (.leaf (2,1,8,12,14)))) (.node 32360 (.leaf (2,4,8,12,14)) (.node 32369 (.leaf (2,1,1,1,15)) (.leaf (2,4,1,1,15))))) (.node 34214 (.node 34175 (.leaf (2,4,3,11,15)) (.node 34184 (.leaf (2,1,1,12,15)) (.leaf (2,4,1,12,15)))) (.node 34310 (.node 34289 (.leaf (2,4,3,12,15)) (.leaf (2,4,8,12,15))) (.node 34316 (.leaf (2,1,10,12,15)) (.leaf (2,3,10,12,15)))))) (.node 36449 (.node 36350 (.node 35180 (.leaf (2,4,10,12,15)) (.node 35570 (.leaf (2,1,2,5,16)) (.leaf (2,1,6,7,16)))) (.node 36394 (.leaf (2,1,3,12,16)) (.node 36419 (.leaf (1,1,6,12,16)) (.leaf (2,4,7,12,16))))) (.node 38515 (.node 38156 (.leaf (2,4,9,12,16)) (.node 38504 (.leaf (2,3,2,10,17)) (.leaf (2,4,3,12,17)))) (.node 38579 (.node 38519 (.leaf (1,3,4,12,17)) (.leaf (2,4,4,12,17))) (.node 39460 (.leaf (2,4,8,12,17)) (.leaf (1,3,1,5,18)))))))))

set_option maxRecDepth 100000 in
private def t2 : Tree :=
  (.node 28649 (.node 15959 (.node 9956 (.node 3815 (.node 3755 (.leaf (2,4,1,7,1)) (.leaf (2,1,8,9,1))) (.node 6824 (.leaf (2,1,1,10,1)) (.node 7811 (.leaf (2,4,3,2,3)) (.leaf (2,3,3,8,3))))) (.node 13589 (.node 12239 (.leaf (2,3,3,8,4)) (.node 12500 (.leaf (2,4,1,9,5)) (.leaf (2,1,8,10,5)))) (.node 14219 (.leaf (2,4,3,4,6)) (.node 14324 (.leaf (2,4,1,8,6)) (.leaf (2,4,8,8,6)))))) (.node 22796 (.node 18689 (.node 16790 (.leaf (2,4,7,5,7)) (.node 18596 (.leaf (2,1,8,10,7)) (.leaf (2,3,7,8,8)))) (.node 18965 (.leaf (2,4,2,9,8)) (.node 22184 (.leaf (2,1,10,10,8)) (.leaf (2,4,4,4,10))))) (.node 27089 (.node 23075 (.leaf (2,3,1,8,10)) (.node 25265 (.leaf (2,1,9,9,10)) (.leaf (2,1,1,10,11)))) (.node 27245 (.leaf (2,4,1,8,12)) (.node 27539 (.leaf (2,1,1,9,12)) (.leaf (2,4,9,10,12))))))) (.node 38309 (.node 33596 (.node 29585 (.node 29489 (.leaf (2,4,6,4,13)) (.node 29525 (.leaf (2,4,7,9,13)) (.leaf (2,1,10,9,13)))) (.node 31421 (.leaf (2,1,3,10,13)) (.node 31469 (.leaf (2,3,4,8,14)) (.leaf (2,4,7,8,14))))) (.node 36080 (.node 34064 (.leaf (2,3,6,8,15)) (.node 36029 (.leaf (2,4,4,11,15)) (.leaf (2,4,3,10,16)))) (.node 37946 (.leaf (2,1,7,10,16)) (.node 37985 (.leaf (2,3,10,8,17)) (.leaf (2,1,2,9,17)))))) (.node 39929 (.node 39269 (.node 38939 (.leaf (2,4,1,11,17)) (.node 39104 (.leaf (2,4,10,1,18)) (.leaf (2,4,10,2,18)))) (.node 39434 (.leaf (2,4,10,3,18)) (.node 39599 (.leaf (2,4,10,4,18)) (.leaf (2,4,10,5,18))))) (.node 40259 (.node 40094 (.leaf (2,4,10,7,18)) (.node 40160 (.leaf (2,4,10,8,18)) (.leaf (2,1,4,9,18)))) (.node 40424 (.leaf (2,4,10,9,18)) (.node 40589 (.leaf (2,4,10,10,18)) (.leaf (2,4,10,11,18))))))))

set_option maxRecDepth 100000 in
private def t3 : Tree :=
  (.node 23305 (.node 11645 (.node 7370 (.node 4724 (.node 4114 (.node 4060 (.leaf (1,4,2,11,1)) (.node 4105 (.leaf (1,3,6,11,1)) (.leaf (1,3,9,11,1)))) (.node 4640 (.node 4120 (.leaf (1,1,10,11,1)) (.leaf (1,3,10,11,1))) (.node 4715 (.leaf (2,1,1,2,2)) (.leaf (2,1,6,2,2))))) (.node 5264 (.node 4904 (.leaf (2,4,6,2,2)) (.node 4925 (.leaf (2,4,7,3,2)) (.leaf (2,1,9,3,2)))) (.node 6250 (.node 6130 (.leaf (2,4,9,5,2)) (.leaf (1,3,1,11,2))) (.node 7325 (.leaf (1,3,9,11,2)) (.leaf (2,1,4,5,3)))))) (.node 9521 (.node 8293 (.node 7400 (.leaf (2,1,7,5,3)) (.node 7730 (.leaf (2,1,9,5,3)) (.leaf (2,1,9,7,3)))) (.node 8395 (.node 8308 (.leaf (1,4,2,11,3)) (.leaf (1,4,3,11,3))) (.node 9470 (.leaf (1,3,9,11,3)) (.leaf (2,1,4,5,4))))) (.node 10540 (.node 9560 (.node 9539 (.leaf (2,3,7,5,4)) (.leaf (2,4,8,5,4))) (.node 10459 (.leaf (2,1,10,5,4)) (.leaf (1,1,4,11,4)))) (.node 11591 (.node 11195 (.leaf (1,3,9,11,4)) (.leaf (2,1,9,2,5))) (.node 11594 (.leaf (2,3,2,5,5)) (.leaf (2,4,2,5,5))))))) (.node 16885 (.node 14189 (.node 12598 (.node 11954 (.leaf (2,1,6,5,5)) (.node 12580 (.leaf (2,4,4,7,5)) (.leaf (1,3,2,11,5)))) (.node 12694 (.node 12679 (.leaf (1,4,3,11,5)) (.leaf (1,1,9,11,5))) (.node 13355 (.leaf (1,1,10,11,5)) (.leaf (2,1,10,2,6))))) (.node 14824 (.node 14713 (.leaf (2,4,10,7,6)) (.node 14755 (.leaf (1,4,1,11,6)) (.leaf (1,3,4,11,6)))) (.node 15875 (.node 14830 (.leaf (1,1,9,11,6)) (.leaf (1,3,9,11,6))) (.node 15950 (.leaf (2,1,2,5,7)) (.leaf (2,1,7,5,7)))))) (.node 19120 (.node 17489 (.node 16894 (.leaf (1,3,3,11,7)) (.node 16948 (.leaf (1,1,4,11,7)) (.leaf (1,4,7,11,7)))) (.node 18350 (.node 17774 (.leaf (2,4,10,1,8)) (.leaf (2,4,7,3,8))) (.node 19000 (.leaf (2,1,2,7,8)) (.leaf (1,3,1,11,8))))) (.node 22310 (.node 21674 (.node 21635 (.leaf (1,3,9,11,8)) (.leaf (2,1,1,1,10))) (.node 21854 (.leaf (2,4,3,1,10)) (.leaf (2,4,4,2,10)))) (.node 22439 (.node 22346 (.leaf (2,1,2,5,10)) (.leaf (2,3,4,5,10))) (.node 22739 (.leaf (2,4,10,5,10)) (.leaf (2,4,8,7,10)))))))) (.node 31990 (.node 27050 (.node 24074 (.node 23410 (.node 23359 (.leaf (1,3,2,11,10)) (.node 23374 (.leaf (1,1,6,11,10)) (.leaf (1,1,7,11,10)))) (.node 23900 (.node 23428 (.leaf (1,3,9,11,10)) (.leaf (1,4,10,11,10))) (.node 23975 (.leaf (2,1,9,1,11)) (.leaf (2,1,3,2,11))))) (.node 25555 (.node 24545 (.leaf (2,4,9,2,11)) (.node 25504 (.leaf (2,1,8,5,11)) (.leaf (1,1,6,11,11)))) (.node 26399 (.node 26135 (.leaf (1,3,9,11,11)) (.leaf (2,1,4,2,12))) (.node 26594 (.leaf (2,4,10,3,12)) (.leaf (2,4,1,5,12)))))) (.node 28865 (.node 27679 (.node 27649 (.leaf (2,1,10,7,12)) (.node 27655 (.leaf (1,1,6,11,12)) (.leaf (1,3,6,11,12)))) (.node 28109 (.node 27703 (.leaf (1,1,8,11,12)) (.leaf (1,4,9,11,12))) (.node 28379 (.leaf (2,4,3,1,13)) (.leaf (2,4,10,2,13))))) (.node 30674 (.node 30470 (.node 28871 (.leaf (2,1,10,5,13)) (.leaf (2,3,10,5,13))) (.node 30524 (.leaf (2,1,7,2,14)) (.leaf (2,4,10,2,14)))) (.node 30980 (.node 30890 (.leaf (2,4,9,3,14)) (.leaf (2,1,2,5,14))) (.node 31304 (.leaf (2,1,8,5,14)) (.leaf (2,4,7,7,14))))))) (.node 37445 (.node 35495 (.node 32504 (.node 31999 (.leaf (1,3,9,11,14)) (.node 32005 (.leaf (1,1,10,11,14)) (.leaf (1,3,10,11,14)))) (.node 34874 (.node 34559 (.leaf (2,4,10,1,15)) (.leaf (2,4,4,1,16))) (.node 34880 (.leaf (2,4,3,3,16)) (.leaf (2,1,4,3,16))))) (.node 36785 (.node 36265 (.node 35639 (.leaf (2,1,1,7,16)) (.leaf (2,4,10,7,16))) (.node 36659 (.leaf (1,3,8,11,16)) (.leaf (2,4,1,1,17)))) (.node 36860 (.node 36845 (.leaf (2,1,10,1,17)) (.leaf (2,1,3,2,17))) (.node 37124 (.leaf (2,1,4,2,17)) (.leaf (2,4,10,3,17)))))) (.node 38380 (.node 38314 (.node 37694 (.leaf (2,1,10,5,17)) (.node 38305 (.leaf (2,4,4,7,17)) (.leaf (1,3,1,11,17)))) (.node 38335 (.node 38320 (.leaf (1,1,2,11,17)) (.leaf (1,3,2,11,17))) (.node 38350 (.leaf (1,3,3,11,17)) (.leaf (1,3,4,11,17))))) (.node 39455 (.node 38795 (.node 38440 (.leaf (1,3,6,11,17)) (.leaf (1,3,10,11,17))) (.node 39080 (.leaf (2,1,1,1,18)) (.leaf (2,1,9,2,18)))) (.node 40495 (.node 39566 (.leaf (2,1,1,5,18)) (.leaf (2,3,8,5,18))) (.node 40570 (.leaf (1,3,4,11,18)) (.leaf (1,3,9,11,18)))))))))

set_option maxRecDepth 100000 in
private def t4 : Tree :=
  (.node 32665 (.node 23953 (.node 17020 (.node 14975 (.leaf (2,1,2,12,4)) (.leaf (2,1,8,12,6))) (.node 17090 (.leaf (1,3,1,12,7)) (.leaf (2,1,6,12,7)))) (.node 31334 (.node 29915 (.leaf (1,4,1,2,11)) (.leaf (2,1,3,12,13))) (.node 32081 (.leaf (2,4,9,7,14)) (.leaf (2,3,4,12,14))))) (.node 36455 (.node 35600 (.node 34889 (.leaf (1,3,10,2,15)) (.leaf (2,4,4,3,16))) (.node 36410 (.leaf (2,1,8,7,16)) (.leaf (2,1,7,12,16)))) (.node 39979 (.node 36749 (.leaf (2,1,10,12,16)) (.leaf (2,4,7,1,17))) (.node 40655 (.leaf (1,1,3,8,18)) (.leaf (2,1,4,12,18))))))

set_option maxRecDepth 100000 in
private def t5 : Tree :=
  (.node 27884 (.node 17060 (.node 8465 (.node 6305 (.node 4289 (.leaf (2,4,7,12,1)) (.leaf (2,4,10,12,1))) (.node 6404 (.leaf (2,1,2,12,2)) (.leaf (2,4,8,12,2)))) (.node 8579 (.node 8489 (.leaf (2,1,3,12,3)) (.leaf (2,4,4,12,3))) (.node 12809 (.leaf (2,4,10,12,3)) (.node 15014 (.leaf (2,4,6,12,5)) (.leaf (2,4,10,12,6)))))) (.node 19304 (.node 17159 (.node 17120 (.leaf (2,1,4,12,7)) (.leaf (2,1,8,12,7))) (.node 19169 (.leaf (2,4,10,12,7)) (.leaf (2,4,1,12,8)))) (.node 23579 (.node 23531 (.leaf (2,4,10,12,8)) (.leaf (2,3,6,12,10))) (.node 23585 (.leaf (2,4,9,12,10)) (.node 27749 (.leaf (2,1,10,12,10)) (.leaf (2,4,1,12,12))))))) (.node 36464 (.node 32135 (.node 32081 (.node 30029 (.leaf (2,4,10,12,12)) (.leaf (2,4,10,12,13))) (.node 32084 (.leaf (2,3,4,12,14)) (.leaf (2,4,4,12,14)))) (.node 34319 (.node 34301 (.leaf (2,1,8,12,14)) (.leaf (2,3,9,12,15))) (.node 36410 (.leaf (2,4,10,12,15)) (.node 36419 (.leaf (2,1,7,12,16)) (.leaf (2,4,7,12,16)))))) (.node 40649 (.node 38609 (.node 38504 (.leaf (2,4,10,12,16)) (.leaf (2,4,3,12,17))) (.node 40619 (.leaf (2,4,10,12,17)) (.leaf (2,4,1,12,18)))) (.node 40709 (.node 40664 (.leaf (2,4,3,12,18)) (.leaf (2,4,4,12,18))) (.node 40724 (.leaf (2,4,7,12,18)) (.node 40739 (.leaf (2,4,8,12,18)) (.leaf (2,4,9,12,18))))))))

set_option maxRecDepth 100000 in
private def t6 : Tree :=
  (.node 25139 (.node 14615 (.leaf (2,4,1,4,5)) (.leaf (2,1,6,10,6))) (.node 29246 (.leaf (2,4,3,9,11)) (.leaf (2,3,2,8,13))))

set_option maxRecDepth 100000 in
private def t7 : Tree :=
  (.node 23984 (.node 11909 (.node 6959 (.node 3988 (.node 3449 (.leaf (2,4,9,2,1)) (.leaf (2,4,9,7,1))) (.node 4646 (.leaf (1,4,1,11,1)) (.leaf (2,3,1,2,2)))) (.node 8966 (.node 7394 (.leaf (2,4,1,3,3)) (.leaf (2,4,8,5,3))) (.node 9524 (.leaf (2,3,3,2,4)) (.node 10964 (.leaf (2,4,7,5,4)) (.leaf (2,4,4,1,5)))))) (.node 16873 (.node 14090 (.node 13424 (.leaf (2,4,1,7,5)) (.leaf (2,4,3,3,6))) (.node 14719 (.leaf (2,1,4,7,6)) (.node 16229 (.leaf (1,1,2,11,6)) (.leaf (2,4,3,7,7))))) (.node 19039 (.node 17564 (.leaf (1,4,2,11,7)) (.leaf (2,4,4,2,8))) (.node 19138 (.leaf (1,1,4,11,8)) (.node 23398 (.leaf (1,4,10,11,8)) (.leaf (1,4,8,11,10))))))) (.node 34009 (.node 26639 (.node 24770 (.node 24239 (.leaf (2,4,3,2,11)) (.leaf (2,4,9,3,11))) (.node 25549 (.leaf (2,1,1,7,11)) (.node 25934 (.leaf (1,1,9,11,11)) (.leaf (2,4,1,1,12))))) (.node 28361 (.node 27679 (.leaf (2,4,4,5,12)) (.leaf (1,1,8,11,12))) (.node 29159 (.leaf (2,3,9,2,13)) (.node 32624 (.leaf (2,4,7,7,13)) (.leaf (2,4,7,2,15)))))) (.node 37439 (.node 34721 (.node 34634 (.leaf (1,1,1,11,15)) (.leaf (2,4,9,1,16))) (.node 34796 (.leaf (2,3,4,2,16)) (.node 37319 (.leaf (2,3,9,2,16)) (.leaf (2,4,1,5,17))))) (.node 37730 (.node 37685 (.leaf (2,4,9,5,17)) (.leaf (2,1,4,7,17))) (.node 38398 (.leaf (2,1,7,7,17)) (.node 38434 (.leaf (1,4,7,11,17)) (.leaf (1,1,10,11,17))))))))

set_option maxRecDepth 100000 in
private def t8 : Tree :=
  (.node 26129 (.node 14734 (.node 13355 (.leaf (1,3,4,11,5)) (.node 13814 (.leaf (2,1,10,2,6)) (.leaf (2,4,7,5,6)))) (.node 15530 (.leaf (1,1,3,11,6)) (.node 25435 (.leaf (2,1,1,3,7)) (.leaf (1,3,1,11,11))))) (.node 31978 (.node 26621 (.leaf (2,4,3,2,12)) (.node 29105 (.leaf (2,3,3,5,12)) (.leaf (2,1,4,7,13)))) (.node 32525 (.leaf (1,4,8,11,14)) (.node 33359 (.leaf (2,1,1,2,15)) (.leaf (2,4,1,7,15))))))

set_option maxRecDepth 100000 in
private def t9 : Tree :=
  (.node 38540 (.leaf (2,4,1,12,14)) (.leaf (2,1,6,12,17)))

set_option maxRecDepth 100000 in
private def t10 : Tree :=
  (.node 15509 (.node 7754 (.leaf (2,4,10,3,1)) (.leaf (2,4,10,7,3))) (.node 29758 (.leaf (2,4,10,2,7)) (.node 33164 (.leaf (1,4,3,11,13)) (.leaf (2,4,10,5,15)))))

set_option maxRecDepth 100000 in
private def t11 : Tree :=
  (.node 23456 (.node 11000 (.node 6296 (.node 4166 (.node 3065 (.node 2711 (.node 2534 (.leaf (2,1,6,1,1)) (.node 2620 (.leaf (2,4,3,2,1)) (.leaf (1,3,9,2,1)))) (.node 2741 (.leaf (2,3,4,3,1)) (.node 2861 (.leaf (2,3,6,3,1)) (.leaf (2,3,3,4,1))))) (.node 3896 (.node 3524 (.leaf (2,1,6,5,1)) (.node 3629 (.leaf (2,4,3,8,1)) (.leaf (2,4,10,8,1)))) (.node 3980 (.leaf (2,3,6,10,1)) (.node 4151 (.leaf (2,1,1,11,1)) (.leaf (2,3,1,12,1)))))) (.node 4280 (.node 4226 (.node 4181 (.leaf (2,3,2,12,1)) (.node 4190 (.leaf (2,3,3,12,1)) (.leaf (2,1,4,12,1)))) (.node 4241 (.leaf (2,3,6,12,1)) (.node 4271 (.leaf (2,3,7,12,1)) (.leaf (2,3,9,12,1))))) (.node 5765 (.node 4286 (.leaf (2,1,10,12,1)) (.node 5759 (.leaf (2,3,10,12,1)) (.leaf (2,4,9,8,2)))) (.node 5969 (.leaf (2,1,10,8,2)) (.node 6290 (.leaf (2,4,1,10,2)) (.leaf (2,1,1,12,2))))))) (.node 8435 (.node 7214 (.node 6341 (.node 6320 (.leaf (2,3,1,12,2)) (.node 6335 (.leaf (2,1,3,12,2)) (.leaf (2,1,4,12,2)))) (.node 6431 (.leaf (2,3,4,12,2)) (.node 6971 (.leaf (2,3,10,12,2)) (.leaf (2,3,2,3,3))))) (.node 8141 (.node 7259 (.leaf (2,4,7,4,3)) (.node 7379 (.leaf (2,4,10,4,3)) (.leaf (2,4,7,5,3)))) (.node 8279 (.leaf (2,3,3,10,3)) (.node 8360 (.leaf (2,4,1,11,3)) (.leaf (2,1,7,11,3)))))) (.node 10346 (.node 8561 (.node 8480 (.leaf (2,1,1,12,3)) (.node 8488 (.leaf (2,1,4,12,3)) (.leaf (1,4,4,12,3)))) (.node 8576 (.leaf (2,3,9,12,3)) (.node 9386 (.leaf (2,3,10,12,3)) (.leaf (2,3,9,4,4))))) (.node 10661 (.node 10625 (.leaf (2,3,7,10,4)) (.node 10633 (.leaf (2,1,4,12,4)) (.leaf (1,4,4,12,4)))) (.node 10721 (.node 10676 (.leaf (2,3,6,12,4)) (.leaf (2,3,7,12,4))) (.node 10940 (.leaf (2,3,10,12,4)) (.leaf (2,1,3,1,5)))))))) (.node 17015 (.node 14210 (.node 12800 (.node 11519 (.node 11095 (.leaf (2,1,7,1,5)) (.node 11104 (.leaf (1,3,2,2,5)) (.leaf (1,1,3,2,5)))) (.node 11546 (.leaf (2,4,8,4,5)) (.node 12104 (.leaf (2,3,10,4,5)) (.leaf (2,4,3,8,5))))) (.node 13094 (.node 12830 (.leaf (2,1,6,12,5)) (.node 12851 (.leaf (2,1,8,12,5)) (.leaf (2,3,9,12,5)))) (.node 13529 (.leaf (2,4,3,1,6)) (.node 14159 (.leaf (2,4,10,3,6)) (.leaf (2,4,8,7,6)))))) (.node 14981 (.node 14945 (.node 14786 (.leaf (2,1,1,8,6)) (.node 14876 (.leaf (2,3,6,11,6)) (.leaf (2,3,1,12,6)))) (.node 14960 (.leaf (2,1,6,12,6)) (.node 14975 (.leaf (2,1,7,12,6)) (.leaf (2,1,8,12,6))))) (.node 16724 (.node 15011 (.leaf (2,3,8,12,6)) (.node 16364 (.leaf (2,3,10,12,6)) (.leaf (2,4,1,8,7)))) (.node 16736 (.leaf (2,4,3,10,7)) (.node 16904 (.leaf (2,3,4,10,7)) (.leaf (2,4,4,11,7))))))) (.node 18869 (.node 17420 (.node 17090 (.node 17021 (.leaf (2,1,1,12,7)) (.node 17051 (.leaf (2,3,1,12,7)) (.leaf (2,3,3,12,7)))) (.node 17120 (.leaf (2,1,6,12,7)) (.node 17141 (.leaf (2,1,8,12,7)) (.leaf (2,3,9,12,7))))) (.node 18005 (.node 17444 (.leaf (2,1,6,1,8)) (.node 17629 (.leaf (2,4,7,1,8)) (.leaf (1,1,9,2,8)))) (.node 18029 (.leaf (2,1,1,5,8)) (.node 18389 (.leaf (2,4,2,5,8)) (.leaf (2,4,4,7,8)))))) (.node 19205 (.node 19175 (.node 19160 (.leaf (2,4,3,10,8)) (.node 19166 (.leaf (2,1,1,12,8)) (.leaf (2,3,1,12,8)))) (.node 19190 (.leaf (2,1,2,12,8)) (.node 19196 (.leaf (2,1,3,12,8)) (.leaf (2,3,3,12,8))))) (.node 19295 (.node 19243 (.leaf (2,1,4,12,8)) (.node 19256 (.leaf (1,4,6,12,8)) (.leaf (2,3,7,12,8)))) (.node 21850 (.node 21808 (.leaf (2,1,10,12,8)) (.leaf (1,4,1,2,10))) (.node 23174 (.leaf (1,3,4,2,10)) (.leaf (2,4,4,10,10))))))))) (.node 32894 (.node 27866 (.node 25625 (.node 24206 (.node 23585 (.node 23488 (.leaf (2,3,1,12,10)) (.node 23540 (.leaf (1,4,3,12,10)) (.leaf (2,1,7,12,10)))) (.node 23968 (.leaf (2,1,10,12,10)) (.node 24161 (.leaf (1,4,2,2,11)) (.leaf (2,3,4,3,11))))) (.node 25010 (.node 24374 (.leaf (2,3,7,3,11)) (.node 24980 (.leaf (2,4,7,4,11)) (.leaf (2,1,4,8,11)))) (.node 25460 (.leaf (2,1,6,8,11)) (.node 25616 (.leaf (2,1,3,11,11)) (.leaf (2,3,2,12,11)))))) (.node 27194 (.node 26069 (.node 25700 (.leaf (2,1,3,12,11)) (.node 25730 (.leaf (2,1,8,12,11)) (.leaf (2,1,10,12,11)))) (.node 26384 (.leaf (2,4,10,1,12)) (.node 26690 (.leaf (2,4,9,3,12)) (.leaf (2,1,8,5,12))))) (.node 27776 (.node 27650 (.leaf (2,4,8,8,12)) (.node 27740 (.leaf (2,1,6,11,12)) (.leaf (2,1,1,12,12)))) (.node 27836 (.leaf (2,3,3,12,12)) (.node 27860 (.leaf (2,3,7,12,12)) (.leaf (2,1,9,12,12))))))) (.node 29915 (.node 28499 (.node 28309 (.node 27875 (.leaf (2,3,9,12,12)) (.node 28288 (.leaf (2,1,10,12,12)) (.leaf (1,4,4,2,13)))) (.node 28319 (.leaf (1,1,6,2,13)) (.node 28375 (.leaf (2,4,6,2,13)) (.leaf (1,3,10,2,13))))) (.node 29729 (.node 28601 (.leaf (2,4,7,3,13)) (.node 29204 (.leaf (2,3,3,4,13)) (.leaf (2,4,10,7,13)))) (.node 29885 (.leaf (2,4,1,11,13)) (.node 29906 (.leaf (2,1,1,12,13)) (.leaf (2,3,2,12,13)))))) (.node 31964 (.node 30581 (.node 29936 (.leaf (2,1,3,12,13)) (.node 29966 (.leaf (2,3,4,12,13)) (.leaf (2,3,6,12,13)))) (.node 30626 (.leaf (2,3,3,3,14)) (.node 31949 (.leaf (2,3,6,3,14)) (.leaf (2,4,6,11,14))))) (.node 32156 (.node 32111 (.leaf (2,4,7,11,14)) (.node 32126 (.leaf (2,3,6,12,14)) (.leaf (2,3,7,12,14)))) (.node 32414 (.node 32173 (.leaf (2,3,9,12,14)) (.leaf (1,4,10,12,14))) (.node 32629 (.leaf (2,4,4,1,15)) (.leaf (1,1,8,2,15)))))))) (.node 36944 (.node 35279 (.node 34220 (.node 34196 (.node 33974 (.leaf (2,4,3,4,15)) (.node 34175 (.leaf (2,4,9,10,15)) (.leaf (2,1,1,12,15)))) (.node 34205 (.leaf (2,3,2,12,15)) (.node 34211 (.leaf (2,1,3,12,15)) (.leaf (2,3,3,12,15))))) (.node 34610 (.node 34256 (.leaf (2,1,4,12,15)) (.node 34505 (.leaf (2,3,6,12,15)) (.leaf (2,1,1,1,16)))) (.node 35054 (.leaf (2,1,8,1,16)) (.node 35204 (.leaf (2,4,4,4,16)) (.leaf (2,4,3,5,16)))))) (.node 36425 (.node 36350 (.node 36206 (.leaf (2,4,8,5,16)) (.node 36335 (.leaf (2,3,4,11,16)) (.leaf (2,1,2,12,16)))) (.node 36365 (.leaf (2,1,3,12,16)) (.node 36416 (.leaf (2,1,4,12,16)) (.leaf (2,3,7,12,16))))) (.node 36461 (.node 36431 (.leaf (2,1,8,12,16)) (.node 36446 (.leaf (2,3,8,12,16)) (.leaf (2,3,9,12,16)))) (.node 36895 (.node 36824 (.leaf (2,3,10,12,16)) (.leaf (2,4,1,2,17))) (.node 36928 (.leaf (1,3,6,2,17)) (.leaf (1,4,8,2,17))))))) (.node 38591 (.node 38488 (.node 37904 (.node 37034 (.leaf (2,4,9,2,17)) (.node 37400 (.leaf (2,4,4,3,17)) (.leaf (2,1,7,5,17)))) (.node 38336 (.leaf (2,4,7,8,17)) (.node 38465 (.leaf (2,3,3,11,17)) (.leaf (2,1,1,12,17))))) (.node 38510 (.node 38495 (.leaf (1,4,2,12,17)) (.node 38501 (.leaf (2,1,3,12,17)) (.leaf (2,3,3,12,17)))) (.node 38561 (.leaf (2,1,4,12,17)) (.node 38585 (.leaf (2,3,7,12,17)) (.leaf (2,1,9,12,17)))))) (.node 40655 (.node 38974 (.node 38600 (.leaf (2,3,9,12,17)) (.node 38606 (.leaf (2,1,10,12,17)) (.leaf (2,3,10,12,17)))) (.node 39055 (.leaf (1,1,2,2,18)) (.node 40625 (.leaf (1,3,7,2,18)) (.leaf (2,1,2,12,18))))) (.node 40700 (.node 40661 (.leaf (2,1,4,12,18)) (.node 40685 (.leaf (2,3,4,12,18)) (.leaf (2,1,6,12,18)))) (.node 40745 (.node 40736 (.leaf (2,1,7,12,18)) (.leaf (2,3,9,12,18))) (.node 40751 (.leaf (2,1,10,12,18)) (.leaf (2,3,10,12,18))))))))))

set_option maxRecDepth 100000 in
private def t12 : Tree :=
  (.node 17159 (.node 8519 (.node 4289 (.node 4259 (.node 4244 (.leaf (2,4,1,12,1)) (.leaf (2,4,7,12,1))) (.node 4279 (.leaf (2,4,8,12,1)) (.leaf (1,1,10,12,1)))) (.node 8474 (.node 6389 (.leaf (2,4,10,12,1)) (.leaf (2,4,7,12,2))) (.node 8489 (.leaf (2,4,3,12,3)) (.node 8509 (.leaf (2,4,4,12,3)) (.leaf (1,1,6,12,3)))))) (.node 12779 (.node 10624 (.node 8579 (.leaf (2,4,6,12,3)) (.leaf (2,4,10,12,3))) (.node 10694 (.leaf (1,1,4,12,4)) (.leaf (2,4,8,12,4)))) (.node 15014 (.node 14909 (.leaf (2,4,4,12,5)) (.leaf (2,4,3,12,6))) (.node 17039 (.leaf (2,4,10,12,6)) (.node 17144 (.leaf (2,4,2,12,7)) (.leaf (2,4,9,12,7))))))) (.node 27884 (.node 23489 (.node 19199 (.node 19159 (.leaf (2,4,10,12,7)) (.leaf (1,1,1,12,8))) (.node 19304 (.leaf (2,4,3,12,8)) (.leaf (2,4,10,12,8)))) (.node 25724 (.node 23539 (.leaf (2,4,3,12,10)) (.leaf (1,1,7,12,10))) (.node 27749 (.leaf (2,4,9,12,11)) (.node 27824 (.leaf (2,4,1,12,12)) (.leaf (2,4,6,12,12)))))) (.node 34204 (.node 30029 (.node 29894 (.leaf (2,4,10,12,12)) (.leaf (2,4,1,12,13))) (.node 32039 (.leaf (2,4,10,12,13)) (.node 32059 (.leaf (2,4,1,12,14)) (.leaf (1,1,3,12,14))))) (.node 34319 (.node 34289 (.leaf (1,1,3,12,15)) (.leaf (2,4,8,12,15))) (.node 36374 (.leaf (2,4,10,12,15)) (.node 38564 (.leaf (2,4,4,12,16)) (.leaf (2,4,7,12,17))))))))

set_option maxRecDepth 100000 in
private def t13 : Tree :=
  (.node 28784 (.node 19124 (.node 13319 (.node 7400 (.node 7226 (.leaf (2,1,9,8,1)) (.leaf (2,3,8,4,3))) (.node 10691 (.leaf (2,1,9,5,3)) (.leaf (2,3,8,12,4)))) (.node 17045 (.node 16961 (.leaf (2,4,7,2,6)) (.leaf (2,3,8,11,7))) (.node 17786 (.leaf (2,1,3,12,7)) (.leaf (2,3,8,3,8))))) (.node 25715 (.node 23486 (.node 19286 (.leaf (2,4,9,11,8)) (.leaf (2,3,9,12,8))) (.node 23989 (.leaf (2,3,3,12,10)) (.leaf (1,1,4,2,11)))) (.node 27791 (.node 26954 (.leaf (2,1,9,12,11)) (.leaf (2,4,3,7,12))) (.node 28190 (.leaf (2,3,4,12,12)) (.leaf (2,1,9,1,13)))))) (.node 34265 (.node 31811 (.node 30013 (.node 29930 (.leaf (2,4,4,5,13)) (.leaf (2,1,4,12,13))) (.node 30734 (.leaf (1,4,9,12,13)) (.leaf (2,4,2,4,14)))) (.node 32171 (.node 32030 (.leaf (2,3,8,10,14)) (.leaf (2,1,1,12,14))) (.node 32699 (.leaf (2,3,10,12,14)) (.leaf (2,4,1,3,15))))) (.node 36341 (.node 35744 (.node 34271 (.leaf (2,1,7,12,15)) (.leaf (2,3,7,12,15))) (.node 36275 (.leaf (2,4,6,8,16)) (.leaf (2,1,9,11,16)))) (.node 38249 (.node 36455 (.leaf (2,3,2,12,16)) (.leaf (2,1,10,12,16))) (.node 38540 (.leaf (2,4,8,10,17)) (.node 40616 (.leaf (2,1,6,12,17)) (.leaf (2,3,1,12,18))))))))

set_option maxRecDepth 100000 in
private def t14 : Tree :=
  (.node 16616 (.node 7991 (.node 7145 (.leaf (2,1,7,4,1)) (.leaf (2,1,3,4,3))) (.node 9335 (.leaf (2,3,4,9,3)) (.node 14411 (.leaf (2,1,6,4,4)) (.leaf (2,3,3,9,6))))) (.node 31556 (.node 26420 (.leaf (2,3,7,9,7)) (.node 27326 (.leaf (2,1,1,4,12)) (.leaf (2,3,6,9,12)))) (.node 32960 (.leaf (2,3,2,9,14)) (.node 35075 (.leaf (2,1,8,4,15)) (.leaf (2,1,6,4,16))))))

set_option maxRecDepth 100000 in
private def t15 : Tree :=
  (.node 23428 (.node 10459 (.node 7664 (.node 3074 (.leaf (2,4,7,3,1)) (.node 4619 (.leaf (2,4,6,5,1)) (.leaf (2,4,10,1,2)))) (.node 8389 (.leaf (2,4,4,7,3)) (.node 9074 (.leaf (1,1,9,11,3)) (.leaf (2,4,10,2,4))))) (.node 18374 (.node 11384 (.leaf (1,1,4,11,4)) (.node 17519 (.leaf (2,4,10,3,5)) (.leaf (2,4,1,2,8)))) (.node 19069 (.leaf (2,4,3,7,8)) (.node 19123 (.leaf (1,1,6,11,8)) (.leaf (1,4,9,11,8)))))) (.node 35219 (.node 26264 (.node 24449 (.leaf (1,4,10,11,10)) (.node 24914 (.leaf (2,4,1,5,11)) (.leaf (2,4,10,7,11)))) (.node 28409 (.leaf (2,4,1,3,12)) (.node 34033 (.leaf (2,4,1,3,13)) (.leaf (1,4,2,11,15))))) (.node 37349 (.node 36163 (.leaf (2,4,4,5,16)) (.node 36914 (.leaf (1,4,1,11,16)) (.leaf (2,4,7,2,17)))) (.node 40444 (.leaf (2,4,3,5,17)) (.node 40483 (.leaf (1,1,1,11,18)) (.leaf (1,4,3,11,18)))))))

set_option maxRecDepth 100000 in
private def t16 : Tree :=
  (.node 29924 (.node 19259 (.node 14879 (.leaf (1,1,2,12,5)) (.leaf (2,4,1,12,6))) (.node 23534 (.leaf (2,4,7,12,8)) (.leaf (2,4,6,12,10)))) (.node 36449 (.node 32144 (.leaf (2,4,3,12,13)) (.leaf (2,4,8,12,14))) (.node 38519 (.leaf (2,4,9,12,16)) (.leaf (2,4,4,12,17)))))

set_option maxRecDepth 100000 in
private def t17 : Tree :=
  (.node 25601 (.node 14870 (.node 10706 (.leaf (2,1,3,12,3)) (.leaf (2,3,9,12,4))) (.node 14951 (.leaf (2,1,1,12,6)) (.node 17111 (.leaf (2,3,6,12,6)) (.leaf (2,3,7,12,7))))) (.node 27881 (.node 25640 (.leaf (2,3,1,12,11)) (.node 27845 (.leaf (2,1,4,12,11)) (.leaf (2,1,8,12,12)))) (.node 29921 (.leaf (2,3,10,12,12)) (.node 34310 (.leaf (2,3,3,12,13)) (.leaf (2,1,10,12,15))))))

set_option maxRecDepth 100000 in
private def t18 : Tree :=
  (.node 22250 (.leaf (2,3,8,9,2)) (.leaf (2,1,9,4,10)))

set_option maxRecDepth 100000 in
private def t19 : Tree :=
  (.node 24440 (.node 18035 (.node 12655 (.leaf (1,3,3,11,3)) (.leaf (1,3,7,11,5))) (.node 22430 (.leaf (2,1,3,5,8)) (.leaf (2,1,10,5,10)))) (.node 35240 (.node 34090 (.leaf (2,1,1,5,11)) (.leaf (1,3,6,11,15))) (.node 36205 (.leaf (2,1,6,5,16)) (.node 39500 (.leaf (1,3,4,11,16)) (.leaf (2,1,4,5,18))))))

set_option maxRecDepth 100000 in
private def t20 : Tree :=
  (.node 21839 (.leaf (2,4,7,5,2)) (.node 31214 (.leaf (2,4,3,2,10)) (.leaf (2,4,1,7,14))))

set_option maxRecDepth 100000 in
private def t21 : Tree :=
  (.node 31975 (.leaf (2,1,7,5,6)) (.leaf (1,3,8,11,14)))

set_option maxRecDepth 100000 in
private def t22 : Tree :=
  (.node 17150 (.node 8579 (.node 4930 (.node 4154 (.node 3490 (.node 3325 (.leaf (1,3,10,2,1)) (.leaf (1,3,1,7,1))) (.node 3505 (.leaf (1,3,1,8,1)) (.node 4144 (.leaf (1,3,2,8,1)) (.leaf (1,1,1,12,1))))) (.node 4514 (.node 4289 (.leaf (2,4,1,12,1)) (.leaf (2,4,10,12,1))) (.node 4619 (.leaf (2,4,3,1,2)) (.node 4919 (.leaf (2,4,10,1,2)) (.leaf (2,4,8,3,2)))))) (.node 7240 (.node 6295 (.node 6010 (.leaf (1,3,9,3,2)) (.leaf (1,3,4,10,2))) (.node 6344 (.leaf (1,3,1,12,2)) (.node 7090 (.leaf (2,4,4,12,2)) (.leaf (1,3,10,3,3))))) (.node 8474 (.node 8465 (.leaf (1,3,9,4,3)) (.leaf (2,1,3,12,3))) (.node 8479 (.leaf (2,4,3,12,3)) (.node 8525 (.leaf (1,1,4,12,3)) (.leaf (2,1,7,12,3))))))) (.node 12145 (.node 11125 (.node 9475 (.node 9145 (.leaf (2,4,10,12,3)) (.leaf (1,3,4,3,4))) (.node 9776 (.leaf (1,3,4,5,4)) (.node 10090 (.leaf (2,3,2,7,4)) (.leaf (1,3,1,9,4))))) (.node 11339 (.node 11315 (.leaf (1,3,4,2,5)) (.leaf (2,1,6,3,5))) (.node 11384 (.leaf (2,4,7,3,5)) (.node 11984 (.leaf (2,4,10,3,5)) (.leaf (2,4,6,7,5)))))) (.node 14984 (.node 14335 (.node 13330 (.leaf (1,3,6,8,5)) (.leaf (1,3,8,2,6))) (.node 14515 (.leaf (1,3,9,8,6)) (.node 14879 (.leaf (1,3,10,9,6)) (.leaf (2,4,1,12,6))))) (.node 17111 (.node 15014 (.leaf (2,4,8,12,6)) (.node 17066 (.leaf (2,4,10,12,6)) (.leaf (2,3,4,12,7)))) (.node 17114 (.leaf (2,3,7,12,7)) (.node 17125 (.leaf (2,4,7,12,7)) (.leaf (1,3,8,12,7)))))))) (.node 28124 (.node 22930 (.node 19184 (.node 17530 (.node 17159 (.leaf (2,1,10,12,7)) (.leaf (2,4,10,12,7))) (.node 18955 (.leaf (1,3,2,2,8)) (.node 19180 (.leaf (1,3,9,10,8)) (.leaf (1,3,2,12,8))))) (.node 21764 (.node 21760 (.leaf (2,4,2,12,8)) (.leaf (1,3,9,1,10))) (.node 22675 (.leaf (2,4,9,1,10)) (.node 22706 (.leaf (1,3,4,7,10)) (.leaf (2,3,6,7,10)))))) (.node 24791 (.node 23590 (.node 23549 (.leaf (1,3,10,8,10)) (.leaf (2,4,7,12,10))) (.node 24130 (.leaf (1,3,10,12,10)) (.node 24185 (.leaf (1,3,2,3,11)) (.leaf (2,1,6,3,11))))) (.node 26951 (.node 24824 (.leaf (2,3,2,7,11)) (.node 26620 (.leaf (2,4,4,7,11)) (.leaf (1,3,3,5,12)))) (.node 27869 (.leaf (2,3,3,7,12)) (.node 27884 (.leaf (2,4,9,12,12)) (.leaf (2,4,10,12,12))))))) (.node 34316 (.node 32069 (.node 29969 (.node 29924 (.leaf (2,4,4,1,13)) (.leaf (2,4,3,12,13))) (.node 30650 (.leaf (2,4,6,12,13)) (.node 31000 (.leaf (2,1,8,3,14)) (.leaf (1,3,9,5,14))))) (.node 32149 (.node 32135 (.leaf (2,4,3,12,14)) (.leaf (2,1,8,12,14))) (.node 32690 (.leaf (1,1,9,12,14)) (.node 34229 (.leaf (2,1,1,3,15)) (.leaf (2,4,4,12,15)))))) (.node 37315 (.node 36329 (.node 34319 (.leaf (2,3,10,12,15)) (.leaf (2,4,10,12,15))) (.node 36394 (.leaf (2,4,1,12,16)) (.node 36401 (.leaf (1,1,6,12,16)) (.leaf (2,3,6,12,16))))) (.node 39475 (.node 38515 (.leaf (1,3,1,5,17)) (.node 38570 (.leaf (1,3,4,12,17)) (.leaf (2,1,8,12,17)))) (.node 39791 (.leaf (1,3,2,5,18)) (.node 40240 (.leaf (2,3,1,7,18)) (.leaf (1,3,9,9,18)))))))))

set_option maxRecDepth 100000 in
private def t23 : Tree :=
  (.node 23234 (.node 13364 (.node 7160 (.node 3824 (.node 2999 (.leaf (2,1,1,4,1)) (.leaf (2,4,1,5,1))) (.node 5714 (.leaf (2,4,1,10,1)) (.node 6794 (.leaf (2,4,6,8,2)) (.leaf (2,4,1,2,3))))) (.node 8309 (.node 7814 (.leaf (2,1,4,4,3)) (.node 7976 (.leaf (2,4,3,8,3)) (.leaf (2,3,3,9,3)))) (.node 10166 (.leaf (2,4,3,11,3)) (.node 11429 (.leaf (2,3,6,9,4)) (.leaf (2,4,2,4,5)))))) (.node 15899 (.node 14489 (.node 14339 (.leaf (2,4,10,2,6)) (.node 14381 (.leaf (2,4,9,8,6)) (.leaf (2,3,1,9,6)))) (.node 15344 (.leaf (2,4,8,9,6)) (.node 15794 (.leaf (2,4,10,1,7)) (.leaf (2,4,7,4,7))))) (.node 18374 (.node 16646 (.leaf (2,4,3,5,7)) (.node 16784 (.leaf (2,3,9,9,7)) (.leaf (2,4,7,10,7)))) (.node 18749 (.leaf (2,4,3,7,8)) (.node 19139 (.leaf (2,4,6,9,8)) (.leaf (2,4,10,11,8))))))) (.node 32834 (.node 28409 (.node 27059 (.node 24380 (.leaf (2,4,8,10,10)) (.node 26549 (.leaf (2,1,8,4,11)) (.leaf (2,4,9,4,12)))) (.node 27341 (.leaf (2,4,10,7,12)) (.node 27464 (.leaf (2,3,7,9,12)) (.leaf (2,4,4,10,12))))) (.node 31544 (.node 28679 (.leaf (2,4,1,3,13)) (.node 28874 (.leaf (2,4,8,4,13)) (.leaf (2,4,10,5,13)))) (.node 31676 (.leaf (2,4,1,9,14)) (.node 31994 (.leaf (2,3,10,9,14)) (.leaf (2,4,9,11,14)))))) (.node 35219 (.node 33734 (.node 32885 (.leaf (2,4,10,3,15)) (.node 33569 (.leaf (2,1,3,4,15)) (.leaf (2,4,4,8,15)))) (.node 34109 (.leaf (2,4,4,9,15)) (.node 35135 (.leaf (2,4,7,11,15)) (.leaf (2,1,10,4,16))))) (.node 39329 (.node 36914 (.leaf (2,4,4,5,16)) (.node 38279 (.leaf (2,4,7,2,17)) (.leaf (2,4,10,10,17)))) (.node 39959 (.leaf (2,4,3,4,18)) (.node 40214 (.leaf (2,4,1,8,18)) (.leaf (2,4,7,9,18))))))))

set_option maxRecDepth 100000 in
private def t24 : Tree :=
  (.node 27845 (.node 10715 (.node 6290 (.node 4175 (.node 4151 (.node 4145 (.leaf (1,4,6,2,1)) (.leaf (2,1,1,12,1))) (.node 4160 (.leaf (2,3,1,12,1)) (.leaf (2,1,2,12,1)))) (.node 4220 (.node 4190 (.leaf (2,1,3,12,1)) (.leaf (2,1,4,12,1))) (.node 4280 (.leaf (2,1,6,12,1)) (.leaf (2,1,10,12,1))))) (.node 8480 (.node 6395 (.node 6335 (.leaf (2,1,1,12,2)) (.leaf (2,1,4,12,2))) (.node 8435 (.leaf (2,1,8,12,2)) (.leaf (2,1,1,12,3)))) (.node 10580 (.node 8570 (.leaf (2,1,4,12,3)) (.leaf (2,1,10,12,3))) (.node 10595 (.leaf (2,1,1,12,4)) (.leaf (2,1,2,12,4)))))) (.node 17560 (.node 14951 (.node 14870 (.node 12770 (.leaf (2,1,10,12,4)) (.leaf (2,1,4,12,5))) (.node 14945 (.leaf (2,1,1,12,6)) (.leaf (2,1,6,12,6)))) (.node 17030 (.node 15005 (.leaf (2,3,6,12,6)) (.leaf (2,1,10,12,6))) (.node 17090 (.leaf (2,1,2,12,7)) (.leaf (2,1,6,12,7))))) (.node 23480 (.node 19295 (.node 19235 (.leaf (1,3,4,2,8)) (.leaf (2,1,6,12,8))) (.node 21943 (.leaf (2,1,10,12,8)) (.leaf (1,4,10,2,10)))) (.node 25625 (.node 23525 (.leaf (2,1,3,12,10)) (.leaf (2,1,6,12,10))) (.node 27785 (.leaf (2,1,3,12,11)) (.leaf (2,1,4,12,12))))))) (.node 36341 (.node 32045 (.node 29900 (.node 28255 (.node 27875 (.leaf (2,1,8,12,12)) (.leaf (2,1,10,12,12))) (.node 28273 (.leaf (1,3,2,2,13)) (.leaf (1,4,3,2,13)))) (.node 29960 (.node 29915 (.leaf (2,1,2,12,13)) (.leaf (2,1,3,12,13))) (.node 30026 (.leaf (2,1,6,12,13)) (.leaf (2,3,10,12,13))))) (.node 32620 (.node 32141 (.node 32075 (.leaf (2,1,2,12,14)) (.leaf (2,1,4,12,14))) (.node 32165 (.leaf (2,3,8,12,14)) (.leaf (2,1,10,12,14)))) (.node 34190 (.node 34175 (.leaf (1,3,7,2,15)) (.leaf (2,1,1,12,15))) (.node 36320 (.leaf (2,1,2,12,15)) (.leaf (2,1,1,12,16)))))) (.node 38540 (.node 36455 (.node 36410 (.node 36365 (.leaf (2,3,2,12,16)) (.leaf (2,1,4,12,16))) (.node 36440 (.leaf (2,1,7,12,16)) (.leaf (2,1,9,12,16)))) (.node 38465 (.node 36868 (.leaf (2,1,10,12,16)) (.leaf (1,4,4,2,17))) (.node 38510 (.leaf (2,1,1,12,17)) (.leaf (2,1,4,12,17))))) (.node 38995 (.node 38600 (.node 38585 (.leaf (2,1,6,12,17)) (.leaf (2,1,9,12,17))) (.node 38968 (.leaf (2,1,10,12,17)) (.leaf (1,4,1,2,18)))) (.node 40655 (.node 40610 (.leaf (1,3,3,2,18)) (.leaf (2,1,1,12,18))) (.node 40715 (.leaf (2,1,4,12,18)) (.leaf (2,1,8,12,18))))))))

set_option maxRecDepth 100000 in
private def t25 : Tree :=
  (.node 19235 (.node 7825 (.node 4720 (.leaf (2,3,4,7,1)) (.leaf (1,3,6,2,2))) (.node 13424 (.leaf (1,3,4,8,3)) (.node 18145 (.leaf (2,4,3,3,6)) (.leaf (1,3,10,5,8))))) (.node 25934 (.node 21970 (.leaf (2,1,6,12,8)) (.leaf (1,3,1,3,10))) (.node 29159 (.leaf (2,4,1,1,12)) (.node 38486 (.leaf (2,4,7,7,13)) (.leaf (2,3,2,12,17))))))

set_option maxRecDepth 100000 in
private def t26 : Tree :=
  (.node 27179 (.node 16859 (.leaf (2,4,4,4,6)) (.leaf (2,4,1,11,7))) (.node 29519 (.leaf (2,4,7,8,12)) (.node 33884 (.leaf (2,4,9,9,13)) (.leaf (2,4,3,10,15)))))

set_option maxRecDepth 100000 in
private def t27 : Tree :=
  (.node 21980 (.node 12685 (.node 8275 (.node 5135 (.node 3020 (.leaf (2,1,1,2,1)) (.leaf (2,1,3,5,1))) (.node 6178 (.leaf (2,1,1,5,2)) (.node 6800 (.leaf (1,4,4,11,2)) (.leaf (2,1,2,2,3))))) (.node 11105 (.node 8383 (.leaf (1,3,1,11,3)) (.node 9560 (.leaf (1,4,8,11,3)) (.leaf (2,1,10,5,4)))) (.node 11645 (.leaf (2,1,3,2,5)) (.node 11675 (.leaf (2,1,6,5,5)) (.leaf (2,1,8,5,5)))))) (.node 17480 (.node 15545 (.node 13100 (.leaf (1,3,9,11,5)) (.node 13250 (.leaf (2,1,4,1,6)) (.leaf (2,1,3,2,6)))) (.node 16933 (.leaf (2,1,2,3,7)) (.node 17360 (.leaf (1,4,6,11,7)) (.leaf (2,1,2,1,8))))) (.node 18005 (.node 17585 (.leaf (2,1,10,1,8)) (.node 17645 (.leaf (2,1,6,2,8)) (.leaf (2,1,10,2,8)))) (.node 18116 (.leaf (2,1,1,5,8)) (.node 19093 (.leaf (2,3,8,5,8)) (.leaf (1,4,7,11,8))))))) (.node 29135 (.node 24245 (.node 22340 (.node 22040 (.leaf (2,1,2,3,10)) (.leaf (2,1,6,3,10))) (.node 22640 (.leaf (2,1,4,5,10)) (.node 23323 (.leaf (2,1,2,7,10)) (.leaf (1,4,3,11,10))))) (.node 28145 (.node 24536 (.leaf (2,1,10,3,11)) (.node 24545 (.leaf (2,3,7,5,11)) (.leaf (2,1,8,5,11)))) (.node 28355 (.leaf (2,1,6,1,13)) (.node 28775 (.leaf (2,1,9,2,13)) (.leaf (2,1,4,5,13)))))) (.node 35255 (.node 32525 (.node 31220 (.leaf (2,1,6,7,13)) (.node 32375 (.leaf (2,1,2,7,14)) (.leaf (2,1,2,1,15)))) (.node 32765 (.leaf (2,1,1,2,15)) (.node 34105 (.leaf (2,1,6,3,15)) (.leaf (1,3,7,11,15))))) (.node 39065 (.node 36190 (.leaf (2,1,7,5,16)) (.node 37451 (.leaf (1,3,3,11,16)) (.leaf (2,3,10,5,17)))) (.node 39485 (.leaf (2,1,8,2,18)) (.node 40525 (.leaf (2,1,3,5,18)) (.leaf (1,3,6,11,18))))))))

set_option maxRecDepth 100000 in
private def t28 : Tree :=
  (.node 32030 (.node 24055 (.node 12830 (.leaf (2,1,7,12,4)) (.node 19205 (.leaf (2,1,8,12,5)) (.leaf (2,1,4,12,8)))) (.node 27776 (.leaf (1,3,8,2,11)) (.node 27845 (.leaf (2,3,3,12,12)) (.leaf (2,1,8,12,12))))) (.node 34768 (.node 34175 (.leaf (2,1,1,12,14)) (.node 34310 (.leaf (2,1,1,12,15)) (.leaf (2,1,10,12,15)))) (.node 36350 (.leaf (1,4,7,2,16)) (.node 40685 (.leaf (2,1,3,12,16)) (.leaf (2,1,6,12,18))))))

set_option maxRecDepth 100000 in
private def t29 : Tree :=
  (.node 29743 (.node 18994 (.node 8398 (.leaf (1,4,1,11,2)) (.leaf (1,4,9,11,3))) (.node 23404 (.leaf (1,1,1,11,8)) (.node 25519 (.leaf (1,1,9,11,10)) (.leaf (1,1,7,11,11))))) (.node 36184 (.node 34123 (.leaf (1,4,2,11,13)) (.leaf (1,4,8,11,15))) (.node 40498 (.leaf (1,1,3,11,16)) (.node 40549 (.leaf (1,4,4,11,18)) (.leaf (1,1,8,11,18))))))

set_option maxRecDepth 100000 in
private def t30 : Tree :=
  (.node 16310 (.node 13835 (.leaf (2,1,9,3,4)) (.node 15866 (.leaf (2,1,9,5,6)) (.leaf (2,3,1,5,7)))) (.node 28355 (.node 26045 (.leaf (2,1,9,7,7)) (.leaf (2,1,9,1,12))) (.node 38428 (.leaf (2,1,9,2,13)) (.leaf (1,4,9,11,17)))))

set_option maxRecDepth 100000 in
private def t31 : Tree :=
  (.node 17150 (.node 14885 (.leaf (2,1,4,12,4)) (.leaf (2,1,2,12,6))) (.node 25670 (.leaf (2,1,10,12,7)) (.node 27740 (.leaf (2,1,6,12,11)) (.leaf (2,1,1,12,12)))))

set_option maxRecDepth 100000 in
private def t32 : Tree :=
  (.node 10498 (.leaf (1,1,2,11,1)) (.leaf (1,4,6,11,4)))

set_option maxRecDepth 100000 in
private def t33 : Tree :=
  (.leaf (2,1,9,12,1))

set_option maxRecDepth 100000 in
private def t34 : Tree :=
  (.node 26089 (.node 13309 (.leaf (1,1,10,2,4)) (.node 24064 (.leaf (1,1,7,2,6)) (.leaf (1,1,9,2,11)))) (.node 30454 (.leaf (1,1,1,2,12)) (.node 32554 (.leaf (1,1,6,2,14)) (.leaf (1,1,3,2,15)))))

set_option maxRecDepth 100000 in
private def t35 : Tree :=
  (.node 25604 (.node 12809 (.node 8474 (.node 4199 (.node 4184 (.leaf (2,4,1,12,1)) (.leaf (2,4,3,12,1))) (.node 6404 (.leaf (2,4,4,12,1)) (.leaf (2,4,8,12,2)))) (.node 8564 (.node 8534 (.leaf (2,4,3,12,3)) (.leaf (2,4,7,12,3))) (.node 10589 (.leaf (2,4,9,12,3)) (.leaf (2,4,1,12,4))))) (.node 17114 (.node 14954 (.node 14879 (.leaf (2,4,6,12,5)) (.leaf (2,4,1,12,6))) (.node 17069 (.leaf (2,4,6,12,6)) (.leaf (2,4,4,12,7)))) (.node 19199 (.node 19169 (.leaf (2,4,7,12,7)) (.leaf (2,4,1,12,8))) (.node 19259 (.leaf (2,4,3,12,8)) (.node 23579 (.leaf (2,4,7,12,8)) (.leaf (2,4,9,12,10))))))) (.node 36449 (.node 29924 (.node 29894 (.node 27854 (.leaf (2,4,1,12,11)) (.leaf (2,4,8,12,12))) (.node 29909 (.leaf (2,4,1,12,13)) (.leaf (2,4,2,12,13)))) (.node 32144 (.node 32084 (.leaf (2,4,3,12,13)) (.leaf (2,4,4,12,14))) (.node 34304 (.leaf (2,4,8,12,14)) (.node 36419 (.leaf (2,4,9,12,15)) (.leaf (2,4,7,12,16)))))) (.node 40649 (.node 38519 (.node 38504 (.leaf (2,4,9,12,16)) (.leaf (2,4,3,12,17))) (.node 40619 (.leaf (2,4,4,12,17)) (.leaf (2,4,1,12,18)))) (.node 40709 (.node 40664 (.leaf (2,4,3,12,18)) (.leaf (2,4,4,12,18))) (.node 40724 (.leaf (2,4,7,12,18)) (.node 40739 (.leaf (2,4,8,12,18)) (.leaf (2,4,9,12,18))))))))

set_option maxRecDepth 100000 in
private def t36 : Tree :=
  (.node 21644 (.node 11999 (.node 6659 (.node 4844 (.leaf (2,4,4,7,1)) (.node 5219 (.leaf (2,4,3,3,2)) (.leaf (2,4,6,5,2)))) (.node 6914 (.node 6674 (.leaf (2,4,3,1,3)) (.leaf (2,4,4,1,3))) (.node 9554 (.leaf (2,4,9,2,3)) (.leaf (2,4,9,5,4))))) (.node 15254 (.node 13304 (.leaf (2,4,7,7,5)) (.node 13829 (.leaf (2,4,6,2,6)) (.leaf (2,4,8,5,6)))) (.node 15629 (.node 15299 (.leaf (2,4,4,1,7)) (.leaf (2,4,7,1,7))) (.node 15659 (.leaf (2,4,7,3,7)) (.leaf (2,4,9,3,7)))))) (.node 30344 (.node 26219 (.node 21914 (.leaf (2,4,1,1,10)) (.node 23999 (.leaf (2,4,8,2,10)) (.leaf (2,4,4,2,11)))) (.node 27044 (.node 27029 (.leaf (2,4,9,2,12)) (.leaf (2,4,8,7,12))) (.node 28754 (.leaf (2,4,9,7,12)) (.leaf (2,4,2,5,13))))) (.node 33029 (.node 32744 (.node 31334 (.leaf (2,4,9,1,14)) (.leaf (2,4,9,7,14))) (.node 32819 (.leaf (2,4,4,3,15)) (.leaf (2,4,9,3,15)))) (.node 34889 (.node 33404 (.leaf (2,4,1,5,15)) (.leaf (2,4,4,7,15))) (.node 36749 (.leaf (2,4,4,3,16)) (.leaf (2,4,7,1,17)))))))

set_option maxRecDepth 100000 in
private def t37 : Tree :=
  (.node 27794 (.node 17054 (.node 14999 (.leaf (2,4,1,12,3)) (.leaf (2,4,9,12,6))) (.node 19244 (.leaf (2,4,3,12,7)) (.leaf (2,4,6,12,8)))) (.node 34274 (.node 29999 (.leaf (2,4,4,12,12)) (.leaf (2,4,8,12,13))) (.node 38489 (.leaf (2,4,7,12,15)) (.leaf (2,4,2,12,17)))))

set_option maxRecDepth 100000 in
private def t38 : Tree :=
  (.node 25570 (.node 16930 (.leaf (1,3,1,11,6)) (.leaf (1,3,6,11,7))) (.node 27595 (.leaf (1,3,10,11,11)) (.node 31915 (.leaf (1,3,2,11,12)) (.leaf (1,3,4,11,14)))))

set_option maxRecDepth 100000 in
private def t39 : Tree :=
  (.node 30524 (.node 22439 (.leaf (2,4,10,1,8)) (.leaf (2,4,10,5,10))) (.node 35639 (.leaf (2,4,10,2,14)) (.node 37124 (.leaf (2,4,10,7,16)) (.leaf (2,4,10,3,17)))))

set_option maxRecDepth 100000 in
private def t40 : Tree :=
  (.node 32129 (.node 23504 (.leaf (2,4,9,12,2)) (.leaf (2,4,4,12,10))) (.node 36359 (.leaf (2,4,7,12,14)) (.node 38474 (.leaf (2,4,3,12,16)) (.leaf (2,4,1,12,17)))))

set_option maxRecDepth 100000 in
private def t41 : Tree :=
  (.leaf (1,3,9,11,17))

set_option maxRecDepth 100000 in
private def t42 : Tree :=
  (.leaf (2,4,10,12,18))

set_option maxRecDepth 100000 in
private def tree (r : ℕ) : Tree :=
  if r < 22263485343435683412693923533443917032613157943146077977190561 then
    if r < 834490119087067 then
      if r < 8388609 then
        if r < 7179 then
          if r < 2393 then
            if r < 3 then
              .nil
            else
              .nil
          else
            if r < 2731 then
              t0
            else
              t1
        else
          if r < 2796203 then
            if r < 8193 then
              t2
            else
              .nil
          else
            if r < 6535283 then
              t3
            else
              t4
      else
        if r < 20073941337 then
          if r < 6691313779 then
            if r < 19605849 then
              t5
            else
              t6
          else
            if r < 7636430393 then
              t7
            else
              t8
        else
          if r < 18273977930449 then
            if r < 22909291179 then
              .nil
            else
              t9
          else
            if r < 54821933791347 then
              t10
            else
              .nil
    else
      if r < 7000211323384842019803 then
        if r < 5990804564926053993 then
          if r < 1996934854975351331 then
            if r < 2503470357261201 then
              t11
            else
              .nil
          else
            if r < 2278992515226779977 then
              t12
            else
              t13
        else
          if r < 2333403774461614006601 then
            if r < 6836977545680339931 then
              t14
            else
              .nil
          else
            if r < 5453629088937684484961 then
              t15
            else
              t16
      else
        if r < 16751505696859926953388579 then
          if r < 5583835232286642317796193 then
            if r < 16360887266813053454883 then
              t17
            else
              t18
          else
            if r < 6372525708054667852027331 then
              t19
            else
              t20
        else
          if r < 15249454019374820169901403083 then
            if r < 19117577124164003556081993 then
              .nil
            else
              .nil
          else
            if r < 45748362058124460509704209249 then
              t21
            else
              .nil
  else
    if r < 18578658535536814198302193007693536644657842577220295668204930105806809574587 then
      if r < 186759673523312664796874961197959443415032030240296678034162534719649 then
        if r < 159829561280524771219729677046593880377129860873845693798251037419 then
          if r < 53276520426841590406576559015531293459043286957948564599417012473 then
            if r < 66790456030307050238081770600331751097839473829438233931571683 then
              t22
            else
              t23
          else
            if r < 60801578472922851400067105169835337416066534342731938955707422091 then
              t24
            else
              t25
        else
          if r < 62253224507770888265624987065986481138344010080098892678054178239883 then
            if r < 182404735418768554200201315509506012248199603028195816867122266273 then
              .nil
            else
              t26
          else
            if r < 145498177285704383400360582671415962436647216682157529921007861063763 then
              t27
            else
              t28
      else
        if r < 446915898741287206858921782146716948092171648365029950535750945584120057 then
          if r < 148971966247095735619640594048905649364057216121676650178583648528040019 then
            if r < 436494531857113150201081748014247887309941650046472589763023583191289 then
              .nil
            else
              .nil
          else
            if r < 170013556130722295853421839677209079988817491528750075903765960773120473 then
              t29
            else
              t30
        else
          if r < 406842439820818453977238462347561328413240257228298931637711944130077291889 then
            if r < 510040668392166887560265519031627239966452474586250227711297882319361419 then
              t31
            else
              .nil
          else
            if r < 1220527319462455361931715387042683985239720771684896794913135832390231875667 then
              t32
            else
              t33
    else
      if r < 155849102199130939415205560984075070739206580163853367224964890529941955058666679483 then
        if r < 133376189626618789129611443602231899571998651861864502602043193229587085935960073 then
          if r < 44458729875539596376537147867410633190666217287288167534014397743195695311986691 then
            if r < 55735975606610442594906579023080609933973527731660887004614790317420428723761 then
              t34
            else
              .nil
          else
            if r < 50738316460551039575563289104011048576560568078388627469867664118958396948197097 then
              t35
            else
              .nil
        else
          if r < 51949700733043646471735186994691690246402193387951122408321630176647318352888893161 then
            if r < 152214949381653118726689867312033145729681704235165882409602992356875190844591291 then
              .nil
            else
              .nil
          else
            if r < 121416791290098637704322950825898439243709439411583985535393320236667443897035653121 then
              t36
            else
              t37
      else
        if r < 372946901562520338020586907434891644278921346332101107769340983038151098455389364002819 then
          if r < 124315633854173446006862302478297214759640448777367035923113661012717032818463121334273 then
            if r < 364250373870295913112968852477695317731128318234751956606179960710002331691106959363 then
              .nil
            else
              .nil
          else
            if r < 141874632701942198514308795682503006062924390142494515297126372012423826421739567222691 then
              t38
            else
              t39
        else
          if r < 339505996055747681044740948068229693508578065610989375106023408225730216627222784363899563 then
            if r < 425623898105826595542926387047509018188773170427483545891379116037271479265218701668073 then
              t40
            else
              .nil
          else
            if r < 1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698689 then
              t41
            else
              t42

private theorem mem_divisors {ι : Type*} [DecidableEq ι] (pos : Fin primes.length → ι) (i : ι) :
    tokenMultiplier primes pos i ∈ divisors := by
  let flags : Fin 6 → Bool := fun j => decide (pos j = i)
  have enumerated : ∀ b : Fin 6 → Bool,
      (∏ j : Fin 6, if b j then primes[j] else 1) ∈ divisors := by decide +kernel
  simpa [tokenMultiplier, flags] using enumerated flags

set_option maxRecDepth 8192 in
private theorem divisors_quot : ∀ r ∈ divisors, ∀ d ∈ divisors, d ∣ r → r / d ∈ divisors := by
  decide +kernel

/-- A reachable pair: the unused product and the residues.  Once the product is one,
every state other than `base` is allowed. -/
private def allowed (r : ℕ) (s : State) : Prop :=
  r ∈ divisors ∧ (if r = 1 then s ≠ base else s ∈ (tree r).toList)

private def closedRow (r : ℕ) (s : State) : Bool :=
  divisors.all fun d =>
    !(decide (d ∣ r) && live (advance d s)) ||
      (if r / d = 1 then decide (advance d s ≠ base) else (tree (r / d)).mem (advance d s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s2 : ((tree 2393).toList).all (closedRow 2393) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s3 : ((tree 2731).toList).all (closedRow 2731) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : ((tree 7179).toList).all (closedRow 7179) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : ((tree 2796203).toList).all (closedRow 2796203) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s7 : ((tree 6535283).toList).all (closedRow 6535283) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : ((tree 8388609).toList).all (closedRow 8388609) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s9 : ((tree 19605849).toList).all (closedRow 19605849) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : ((tree 6691313779).toList).all (closedRow 6691313779) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s11 : ((tree 7636430393).toList).all (closedRow 7636430393) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s13 : ((tree 22909291179).toList).all (closedRow 22909291179) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : ((tree 18273977930449).toList).all (closedRow 18273977930449) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : ((tree 834490119087067).toList).all (closedRow 834490119087067) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : ((tree 1996934854975351331).toList).all (closedRow 1996934854975351331) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s19 : ((tree 2278992515226779977).toList).all (closedRow 2278992515226779977) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : ((tree 5990804564926053993).toList).all (closedRow 5990804564926053993) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : ((tree 2333403774461614006601).toList).all (closedRow 2333403774461614006601) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s23 : ((tree 5453629088937684484961).toList).all (closedRow 5453629088937684484961) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : ((tree 7000211323384842019803).toList).all (closedRow 7000211323384842019803) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s25 : ((tree 16360887266813053454883).toList).all (closedRow 16360887266813053454883) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : ((tree 5583835232286642317796193).toList).all (closedRow 5583835232286642317796193) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s27 : ((tree 6372525708054667852027331).toList).all (closedRow 6372525708054667852027331) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : ((tree 15249454019374820169901403083).toList).all (closedRow 15249454019374820169901403083) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : ((tree 22263485343435683412693923533443917032613157943146077977190561).toList).all (closedRow 22263485343435683412693923533443917032613157943146077977190561) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s33 : ((tree 66790456030307050238081770600331751097839473829438233931571683).toList).all (closedRow 66790456030307050238081770600331751097839473829438233931571683) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s34 : ((tree 53276520426841590406576559015531293459043286957948564599417012473).toList).all (closedRow 53276520426841590406576559015531293459043286957948564599417012473) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s35 : ((tree 60801578472922851400067105169835337416066534342731938955707422091).toList).all (closedRow 60801578472922851400067105169835337416066534342731938955707422091) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s37 : ((tree 182404735418768554200201315509506012248199603028195816867122266273).toList).all (closedRow 182404735418768554200201315509506012248199603028195816867122266273) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : ((tree 62253224507770888265624987065986481138344010080098892678054178239883).toList).all (closedRow 62253224507770888265624987065986481138344010080098892678054178239883) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s39 : ((tree 145498177285704383400360582671415962436647216682157529921007861063763).toList).all (closedRow 145498177285704383400360582671415962436647216682157529921007861063763) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : ((tree 148971966247095735619640594048905649364057216121676650178583648528040019).toList).all (closedRow 148971966247095735619640594048905649364057216121676650178583648528040019) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s43 : ((tree 170013556130722295853421839677209079988817491528750075903765960773120473).toList).all (closedRow 170013556130722295853421839677209079988817491528750075903765960773120473) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : ((tree 446915898741287206858921782146716948092171648365029950535750945584120057).toList).all (closedRow 446915898741287206858921782146716948092171648365029950535750945584120057) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s46 : ((tree 406842439820818453977238462347561328413240257228298931637711944130077291889).toList).all (closedRow 406842439820818453977238462347561328413240257228298931637711944130077291889) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s47 : ((tree 1220527319462455361931715387042683985239720771684896794913135832390231875667).toList).all (closedRow 1220527319462455361931715387042683985239720771684896794913135832390231875667) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : ((tree 18578658535536814198302193007693536644657842577220295668204930105806809574587).toList).all (closedRow 18578658535536814198302193007693536644657842577220295668204930105806809574587) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : ((tree 44458729875539596376537147867410633190666217287288167534014397743195695311986691).toList).all (closedRow 44458729875539596376537147867410633190666217287288167534014397743195695311986691) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s54 : ((tree 51949700733043646471735186994691690246402193387951122408321630176647318352888893161).toList).all (closedRow 51949700733043646471735186994691690246402193387951122408321630176647318352888893161) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s55 : ((tree 121416791290098637704322950825898439243709439411583985535393320236667443897035653121).toList).all (closedRow 121416791290098637704322950825898439243709439411583985535393320236667443897035653121) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : ((tree 124315633854173446006862302478297214759640448777367035923113661012717032818463121334273).toList).all (closedRow 124315633854173446006862302478297214759640448777367035923113661012717032818463121334273) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s59 : ((tree 141874632701942198514308795682503006062924390142494515297126372012423826421739567222691).toList).all (closedRow 141874632701942198514308795682503006062924390142494515297126372012423826421739567222691) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : ((tree 372946901562520338020586907434891644278921346332101107769340983038151098455389364002819).toList).all (closedRow 372946901562520338020586907434891644278921346332101107769340983038151098455389364002819) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s62 : ((tree 339505996055747681044740948068229693508578065610989375106023408225730216627222784363899563).toList).all (closedRow 339505996055747681044740948068229693508578065610989375106023408225730216627222784363899563) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : ((tree 1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698689).toList).all (closedRow 1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698689) = true := by decide +kernel

private theorem closed {r : ℕ} (hr : r ∈ divisors) (h1 : r ≠ 1) :
    ((tree r).toList).all (closedRow r) = true := by
  simp only [divisors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · rfl
  · exact s2
  · exact s3
  · exact s4
  · rfl
  · exact s6
  · exact s7
  · exact s8
  · exact s9
  · exact s10
  · exact s11
  · rfl
  · exact s13
  · exact s14
  · rfl
  · exact s16
  · rfl
  · exact s18
  · exact s19
  · exact s20
  · rfl
  · exact s22
  · exact s23
  · exact s24
  · exact s25
  · exact s26
  · exact s27
  · rfl
  · rfl
  · exact s30
  · rfl
  · exact s32
  · exact s33
  · exact s34
  · exact s35
  · rfl
  · exact s37
  · exact s38
  · exact s39
  · rfl
  · rfl
  · exact s42
  · exact s43
  · exact s44
  · rfl
  · exact s46
  · exact s47
  · exact s48
  · rfl
  · exact s50
  · rfl
  · rfl
  · rfl
  · exact s54
  · exact s55
  · rfl
  · rfl
  · exact s58
  · exact s59
  · exact s60
  · rfl
  · exact s62
  · exact s63

private theorem next_mem {r d : ℕ} {s : State} (h : allowed r s)
    (hd : d ∈ divisors) (hdiv : d ∣ r) (hl : live (advance d s) = true) :
    allowed (r / d) (advance d s) := by
  obtain ⟨hr, hs⟩ := h
  refine ⟨divisors_quot r hr d hd hdiv, ?_⟩
  by_cases h1 : r = 1
  · subst h1
    have hd1 : d = 1 := Nat.dvd_one.mp hdiv
    subst hd1
    simp only [if_true] at hs
    simpa using unit_ne s hs
  · simp only [h1, if_false] at hs
    have H := List.all_eq_true.mp (List.all_eq_true.mp (closed hr h1) s hs) d hd
    simp only [hdiv, hl, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at H
    by_cases hq : r / d = 1
    · simp only [hq, if_true, decide_eq_true_eq] at H ⊢
      exact H
    · simp only [hq, if_false] at H ⊢
      exact Tree.mem_toList _ _ H

set_option maxRecDepth 8192 in
private theorem initial : allowed total base := by
  unfold allowed
  decide +kernel

private theorem final_bad : ¬ allowed 1 base := by
  simp [allowed]

private theorem quietBlock (pos : Fin primes.length → Fin 299) :
    ∃ t : ℕ, t < 7 ∧ ∀ j : Fin primes.length, (pos j).val / 17 ≠ t := by
  let used := Finset.univ.image (fun i : Fin primes.length => (pos i).val / 17)
  have size : used.card ≤ 6 := (Finset.card_image_le.trans (by decide))
  by_contra! h
  have sub : Finset.range 7 ⊆ used := by
    intro t ht
    obtain ⟨j,hj⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have := Finset.card_le_card sub
  simp at this
  omega

theorem obstruction (primes_prime : ∀ p ∈ primes, Nat.Prime p) (d : Fin 299 → ℕ) (hprod : (∏ i, d i) = total)
    (xs : ∀ q ∈ ({3,5,11,13,19} : Finset ℕ), ∃ x : Fin 299 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i+1) + 1 = (d i : ZMod q) * x i)) : False := by
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes primes_prime d (hprod.trans (by decide +kernel))
  obtain ⟨t, ht, hquiet⟩ := quietBlock pos
  let s : Fin 299 := ⟨17*t, by omega⟩
  let idx (j : ℕ) : Fin 299 := ⟨(17*t+j)%299, Nat.mod_lt _ (by decide)⟩
  have quiet (j : ℕ) (hj : j < 17) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 17*t+j := by
        change ((17*t+j)%299) = _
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
      change (17*t+(i+1))%299 = ((17*t+i)%299+1)%299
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
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k 299, d (idx j)
  have rzero : rem 0 = total := by
    change (∏ j ∈ Finset.Ico 0 299, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin 299, d (s+j) := by rfl
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  have trace (k : ℕ) (hk : k ≤ 299) : allowed (rem k) (X k) := by
    induction k with
    | zero => simpa [rzero,seed] using initial
    | succ k ih =>
      have hk' : k < 299 := by omega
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
  have last := trace 299 (by omega)
  have endx : X 299 = X 0 := by simp [X,idx]
  have endr : rem 299 = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact final_bad last

end Case299

namespace Case305

private abbrev primes : List ℕ := [3, 11, 331841, 768614336404564651, 31347559232075126851, 247054336699552168887961800292921715571154497761]
private abbrev total : ℕ := 2^305+1

private def divisors : List ℕ := [1, 3, 11, 33, 331841, 995523, 3650251, 10950753, 768614336404564651, 2305843009213693953, 8454757700450211161, 25364273101350633483, 31347559232075126851, 94042677696225380553, 344823151552826395361, 1034469454658479186083, 255057750006827138352491, 765173250020481415057473, 2805635250075098521877401, 8416905750225295565632203, 10402405403131042169362691, 31207216209393126508088073, 114426459434441463862989601, 343279378303324391588968803, 24094183437064207887123437636255544001, 72282550311192623661370312908766632003, 265036017807706286758357813998810984011, 795108053423118860275073441996432952033, 7995437925938823809470928668652675976835841, 23986313777816471428412786005958027930507523, 87949817185327061904180215355179435745194251, 263849451555981185712540646065538307235582753, 247054336699552168887961800292921715571154497761, 741163010098656506663885400878765146713463493283, 2717597703695073857767579803222138871282699475371, 8152793111085221573302739409666416613848098426113, 81982758144716091275950131771003435016847479691508001, 245948274434148273827850395313010305050542439074524003, 901810339591877004035451449481037785185322276606588011, 2705431018775631012106354348443113355555966829819764033, 189889505058196173292071432587959953750541346680349886749759246411, 569668515174588519876214297763879861251624040041049660249277739233, 2088784555640157906212785758467559491255954813483848754247351710521, 6266353666920473718638357275402678473767864440451546262742055131563, 7744550453230243416431581193994491171070120415266537383403270480611, 23233651359690730249294743581983473513210361245799612150209811441833, 85190054985532677580747393133939402881771324567931911217435975286721, 255570164956598032742242179401818208645313973703795733652307925860163, 63013123248016876341414276261421219012533391023753986768926858088272651, 189039369744050629024242828784263657037600173071261960306780574264817953, 693144355728185639755557038875633409137867301261293854458195438970999161, 2079433067184556919266671116626900227413601903783881563374586316912997483, 2569959366950377205552072334996325944699079828722463031845924679556434851, 7709878100851131616656217004988977834097239486167389095537774038669304553, 28269553036454149261072795684959585391689878115947093350305171475120783361, 84808659109362447783218387054878756175069634347841280050915514425362350083, 5952572507361233949901916519265853330236467628966698456293963929178221953542991481761, 17857717522083701849705749557797559990709402886900095368881891787534665860628974445283, 65478297580973573448921081711924386632601143918633683019233603220960441488972906299371, 196434892742920720346763245135773159897803431755901049057700809662881324466918718898113, 1975307613415259235169401879669700034958999654463938182435045284222430351285659836299052001, 5925922840245777705508205639009100104876998963391814547305135852667291053856979508897156003, 21728383747567851586863420676366700384548996199103320006785498126446733864142258199289572011, 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716033]

set_option maxRecDepth 100000 in
private def t0 : Tree :=
  (.node 18700 (.node 10435 (.node 6670 (.node 4990 (.node 3985 (.node 2950 (.node 2665 (.node 2455 (.leaf (1,3,4,1,1)) (.leaf (1,3,9,1,1))) (.node 2800 (.leaf (1,3,1,3,1)) (.leaf (1,3,10,3,1)))) (.node 3670 (.node 3655 (.leaf (1,3,9,4,1)) (.leaf (1,3,1,9,1))) (.node 3830 (.leaf (1,3,2,9,1)) (.leaf (2,1,2,10,1))))) (.node 4090 (.node 4060 (.node 4030 (.leaf (1,3,1,11,1)) (.leaf (1,3,4,11,1))) (.node 4075 (.leaf (1,3,6,11,1)) (.leaf (1,3,7,11,1)))) (.node 4525 (.node 4120 (.leaf (1,3,8,11,1)) (.leaf (1,3,10,11,1))) (.node 4810 (.leaf (1,3,4,1,2)) (.node 4945 (.leaf (1,3,1,3,2)) (.leaf (1,3,10,3,2))))))) (.node 6065 (.node 5800 (.node 5275 (.node 5095 (.leaf (1,3,2,4,2)) (.leaf (1,3,9,4,2))) (.node 5680 (.leaf (1,3,10,5,2)) (.leaf (1,3,4,8,2)))) (.node 5830 (.node 5815 (.leaf (1,3,1,9,2)) (.leaf (1,3,2,9,2))) (.node 5975 (.leaf (1,3,3,9,2)) (.leaf (2,1,2,10,2))))) (.node 6160 (.node 6130 (.node 6085 (.leaf (2,1,8,10,2)) (.leaf (1,3,9,10,2))) (.node 6145 (.leaf (1,3,1,11,2)) (.leaf (1,3,2,11,2)))) (.node 6205 (.node 6175 (.leaf (1,3,3,11,2)) (.leaf (1,3,4,11,2))) (.node 6220 (.leaf (1,3,6,11,2)) (.node 6235 (.leaf (1,3,7,11,2)) (.leaf (1,3,8,11,2)))))))) (.node 8320 (.node 7825 (.node 7255 (.node 7090 (.node 7040 (.leaf (1,3,4,1,3)) (.leaf (2,1,7,3,3))) (.node 7240 (.leaf (1,3,10,3,3)) (.leaf (1,3,9,4,3)))) (.node 7660 (.node 7420 (.leaf (1,3,10,4,3)) (.leaf (1,3,10,5,3))) (.node 7735 (.leaf (1,3,4,7,3)) (.leaf (1,3,9,7,3))))) (.node 8185 (.node 7975 (.node 7960 (.leaf (1,3,4,8,3)) (.leaf (1,3,2,9,3))) (.node 8065 (.leaf (1,3,3,9,3)) (.leaf (1,3,9,9,3)))) (.node 8275 (.node 8210 (.leaf (1,3,6,10,3)) (.leaf (2,1,8,10,3))) (.node 8290 (.leaf (1,3,1,11,3)) (.node 8305 (.leaf (1,3,2,11,3)) (.leaf (1,3,3,11,3))))))) (.node 9385 (.node 8815 (.node 8365 (.node 8350 (.leaf (1,3,4,11,3)) (.leaf (1,3,6,11,3))) (.node 8410 (.leaf (1,3,7,11,3)) (.leaf (1,3,10,11,3)))) (.node 9185 (.node 9100 (.leaf (1,3,4,1,4)) (.leaf (1,3,1,3,4))) (.node 9280 (.leaf (2,1,7,3,4)) (.leaf (1,3,2,4,4))))) (.node 10040 (.node 9805 (.node 9400 (.leaf (1,3,9,4,4)) (.leaf (1,3,10,4,4))) (.node 9970 (.leaf (1,3,4,7,4)) (.leaf (1,3,4,8,4)))) (.node 10355 (.node 10090 (.leaf (2,1,9,8,4)) (.leaf (1,3,1,9,4))) (.node 10375 (.leaf (2,1,8,10,4)) (.node 10420 (.leaf (1,3,9,10,4)) (.leaf (1,3,1,11,4))))))))) (.node 14620 (.node 12580 (.node 11530 (.node 10555 (.node 10465 (.node 10450 (.leaf (1,3,2,11,4)) (.leaf (1,3,3,11,4))) (.node 10510 (.leaf (1,3,4,11,4)) (.leaf (1,3,7,11,4)))) (.node 11035 (.node 10960 (.leaf (1,3,10,11,4)) (.leaf (1,3,4,1,5))) (.node 11330 (.leaf (1,3,9,1,5)) (.leaf (2,1,7,3,5))))) (.node 12235 (.node 11950 (.node 11710 (.leaf (1,3,9,4,5)) (.leaf (1,3,10,5,5))) (.node 12185 (.leaf (1,3,4,7,5)) (.leaf (2,1,9,8,5)))) (.node 12410 (.node 12265 (.leaf (1,3,1,9,5)) (.leaf (1,3,3,9,5))) (.node 12520 (.leaf (2,1,2,10,5)) (.node 12565 (.leaf (1,3,9,10,5)) (.leaf (1,3,1,11,5))))))) (.node 13690 (.node 12670 (.node 12640 (.node 12610 (.leaf (1,3,2,11,5)) (.leaf (1,3,4,11,5))) (.node 12655 (.leaf (1,3,6,11,5)) (.leaf (1,3,7,11,5)))) (.node 13475 (.node 13390 (.leaf (1,3,8,11,5)) (.leaf (1,3,1,3,6))) (.node 13570 (.leaf (2,1,7,3,6)) (.leaf (1,3,2,4,6))))) (.node 14330 (.node 14095 (.node 13855 (.leaf (1,3,10,4,6)) (.leaf (1,3,10,5,6))) (.node 14260 (.leaf (1,3,4,7,6)) (.leaf (1,3,4,8,6)))) (.node 14395 (.node 14380 (.leaf (2,1,9,8,6)) (.leaf (1,3,1,9,6))) (.node 14500 (.leaf (1,3,2,9,6)) (.node 14555 (.leaf (1,3,9,9,6)) (.leaf (2,1,2,10,6)))))))) (.node 16525 (.node 14815 (.node 14740 (.node 14665 (.node 14645 (.leaf (1,3,6,10,6)) (.leaf (2,1,8,10,6))) (.node 14725 (.leaf (1,3,9,10,6)) (.leaf (1,3,2,11,6)))) (.node 14785 (.node 14755 (.leaf (1,3,3,11,6)) (.leaf (1,3,4,11,6))) (.node 14800 (.leaf (1,3,6,11,6)) (.leaf (1,3,7,11,6))))) (.node 15670 (.node 15250 (.node 14845 (.leaf (1,3,8,11,6)) (.leaf (1,3,10,11,6))) (.node 15620 (.leaf (1,3,4,1,7)) (.leaf (2,1,7,3,7)))) (.node 15820 (.node 15715 (.leaf (1,3,10,3,7)) (.leaf (1,3,2,4,7))) (.node 16315 (.leaf (1,3,9,4,7)) (.node 16475 (.leaf (1,3,9,7,7)) (.leaf (2,1,9,8,7))))))) (.node 17395 (.node 16810 (.node 16700 (.node 16645 (.leaf (1,3,1,9,7)) (.leaf (1,3,9,9,7))) (.node 16790 (.leaf (2,1,2,10,7)) (.leaf (2,1,8,10,7)))) (.node 16885 (.node 16855 (.leaf (1,3,9,10,7)) (.leaf (1,3,1,11,7))) (.node 16960 (.leaf (1,3,3,11,7)) (.node 16990 (.leaf (1,3,8,11,7)) (.leaf (1,3,10,11,7)))))) (.node 17980 (.node 17815 (.node 17765 (.leaf (1,3,4,1,8)) (.leaf (2,1,7,3,8))) (.node 17860 (.leaf (1,3,10,3,8)) (.leaf (1,3,2,4,8)))) (.node 18460 (.node 18145 (.leaf (1,3,10,4,8)) (.leaf (1,3,10,5,8))) (.node 18620 (.leaf (1,3,9,7,8)) (.node 18685 (.leaf (2,1,9,8,8)) (.leaf (1,3,2,9,8)))))))))) (.node 30550 (.node 24400 (.node 22435 (.node 19075 (.node 19000 (.node 18935 (.node 18845 (.leaf (1,3,3,9,8)) (.leaf (2,1,2,10,8))) (.node 18955 (.leaf (2,1,8,10,8)) (.leaf (1,3,9,10,8)))) (.node 19030 (.node 19015 (.leaf (1,3,1,11,8)) (.leaf (1,3,2,11,8))) (.node 19045 (.leaf (1,3,3,11,8)) (.leaf (1,3,4,11,8))))) (.node 21760 (.node 19135 (.node 19105 (.leaf (1,3,6,11,8)) (.leaf (1,3,8,11,8))) (.node 21685 (.leaf (1,3,10,11,8)) (.leaf (1,3,4,1,10)))) (.node 22105 (.node 21970 (.leaf (1,3,9,1,10)) (.leaf (1,3,1,3,10))) (.node 22150 (.leaf (1,3,10,3,10)) (.node 22270 (.leaf (1,3,2,4,10)) (.leaf (1,3,10,4,10))))))) (.node 23290 (.node 23080 (.node 22840 (.node 22675 (.leaf (1,3,10,5,10)) (.leaf (1,3,4,7,10))) (.node 22960 (.leaf (1,3,4,8,10)) (.leaf (1,3,1,9,10)))) (.node 23200 (.node 23135 (.leaf (1,3,9,9,10)) (.leaf (2,1,2,10,10))) (.node 23245 (.leaf (1,3,6,10,10)) (.leaf (1,3,9,10,10))))) (.node 23395 (.node 23335 (.node 23305 (.leaf (1,3,1,11,10)) (.leaf (1,3,2,11,10))) (.node 23365 (.leaf (1,3,4,11,10)) (.leaf (1,3,6,11,10)))) (.node 23905 (.node 23425 (.leaf (1,3,8,11,10)) (.leaf (1,3,10,11,10))) (.node 24200 (.leaf (1,3,9,1,11)) (.node 24250 (.leaf (2,1,7,3,11)) (.leaf (1,3,10,3,11)))))))) (.node 26545 (.node 25280 (.node 24985 (.node 24580 (.node 24415 (.leaf (1,3,9,4,11)) (.leaf (1,3,10,4,11))) (.node 24895 (.leaf (1,3,10,5,11)) (.leaf (1,3,9,7,11)))) (.node 25120 (.node 25105 (.leaf (1,3,4,8,11)) (.leaf (1,3,1,9,11))) (.node 25135 (.leaf (1,3,2,9,11)) (.leaf (1,3,3,9,11))))) (.node 25465 (.node 25435 (.node 25345 (.leaf (2,1,2,10,11)) (.leaf (1,3,6,10,11))) (.node 25450 (.leaf (1,3,1,11,11)) (.leaf (1,3,2,11,11)))) (.node 25540 (.node 25525 (.leaf (1,3,3,11,11)) (.leaf (1,3,7,11,11))) (.node 26050 (.leaf (1,3,8,11,11)) (.node 26395 (.leaf (1,3,9,1,12)) (.leaf (1,3,10,3,12))))))) (.node 27625 (.node 27265 (.node 26965 (.node 26560 (.leaf (1,3,9,4,12)) (.leaf (1,3,10,4,12))) (.node 27200 (.leaf (1,3,4,7,12)) (.leaf (2,1,9,8,12)))) (.node 27515 (.node 27370 (.leaf (1,3,2,9,12)) (.leaf (1,3,9,9,12))) (.node 27535 (.leaf (2,1,8,10,12)) (.node 27610 (.leaf (1,3,9,10,12)) (.leaf (1,3,3,11,12)))))) (.node 29185 (.node 27715 (.node 27655 (.leaf (1,3,4,11,12)) (.leaf (1,3,6,11,12))) (.node 28490 (.leaf (1,3,10,11,12)) (.leaf (2,1,7,3,13)))) (.node 29660 (.node 29410 (.leaf (1,3,9,7,13)) (.leaf (1,3,2,9,13))) (.node 30265 (.leaf (2,1,8,10,13)) (.node 30340 (.leaf (1,3,4,1,14)) (.leaf (1,3,9,1,14))))))))) (.node 36205 (.node 32005 (.node 31570 (.node 31255 (.node 30730 (.node 30685 (.leaf (1,3,1,3,14)) (.leaf (1,3,10,3,14))) (.node 31015 (.leaf (1,3,2,4,14)) (.leaf (1,3,10,5,14)))) (.node 31420 (.node 31330 (.leaf (1,3,4,7,14)) (.leaf (1,3,9,7,14))) (.node 31490 (.leaf (1,3,4,8,14)) (.leaf (2,1,9,8,14))))) (.node 31805 (.node 31715 (.node 31660 (.leaf (1,3,3,9,14)) (.leaf (1,3,9,9,14))) (.node 31780 (.leaf (2,1,2,10,14)) (.leaf (1,3,6,10,14)))) (.node 31945 (.node 31900 (.leaf (2,1,8,10,14)) (.leaf (1,3,3,11,14))) (.node 31960 (.leaf (1,3,6,11,14)) (.node 31975 (.leaf (1,3,7,11,14)) (.leaf (1,3,8,11,14))))))) (.node 34925 (.node 33805 (.node 33475 (.node 32830 (.leaf (1,3,10,11,14)) (.leaf (1,3,10,3,15))) (.node 33715 (.leaf (1,3,9,7,15)) (.leaf (1,3,3,9,15)))) (.node 34105 (.node 34030 (.leaf (1,3,9,9,15)) (.leaf (1,3,2,11,15))) (.node 34150 (.leaf (1,3,7,11,15)) (.leaf (1,3,10,11,15))))) (.node 35950 (.node 35545 (.node 35140 (.leaf (2,1,7,3,16)) (.leaf (1,3,10,4,16))) (.node 35620 (.leaf (1,3,4,7,16)) (.leaf (1,3,9,7,16)))) (.node 36070 (.node 36005 (.leaf (1,3,9,9,16)) (.leaf (2,1,2,10,16))) (.node 36115 (.leaf (1,3,6,10,16)) (.node 36160 (.leaf (1,3,9,10,16)) (.leaf (1,3,1,11,16)))))))) (.node 38845 (.node 37285 (.node 36985 (.node 36265 (.node 36250 (.leaf (1,3,4,11,16)) (.leaf (1,3,7,11,16))) (.node 36700 (.leaf (1,3,8,11,16)) (.leaf (1,3,4,1,17)))) (.node 37120 (.node 37070 (.leaf (1,3,1,3,17)) (.leaf (2,1,7,3,17))) (.node 37165 (.leaf (1,3,10,3,17)) (.leaf (1,3,2,4,17))))) (.node 37925 (.node 37690 (.node 37450 (.leaf (1,3,10,4,17)) (.leaf (1,3,10,5,17))) (.node 37855 (.leaf (1,3,4,7,17)) (.leaf (1,3,4,8,17)))) (.node 37990 (.node 37975 (.leaf (2,1,9,8,17)) (.leaf (1,3,1,9,17))) (.node 38005 (.leaf (1,3,2,9,17)) (.node 38215 (.leaf (1,3,3,9,17)) (.leaf (1,3,6,10,17))))))) (.node 40240 (.node 39310 (.node 39130 (.node 38920 (.leaf (1,3,4,1,18)) (.leaf (1,3,9,1,18))) (.node 39215 (.leaf (1,3,1,3,18)) (.leaf (2,1,7,3,18)))) (.node 40070 (.node 39430 (.leaf (1,3,2,4,18)) (.leaf (1,3,10,4,18))) (.node 40120 (.leaf (2,1,9,8,18)) (.node 40135 (.leaf (1,3,1,9,18)) (.leaf (1,3,2,9,18)))))) (.node 40480 (.node 40385 (.node 40360 (.leaf (1,3,9,9,18)) (.leaf (1,3,6,10,18))) (.node 40465 (.leaf (2,1,8,10,18)) (.leaf (1,3,2,11,18)))) (.node 40525 (.node 40495 (.leaf (1,3,3,11,18)) (.leaf (1,3,4,11,18))) (.node 40540 (.leaf (1,3,6,11,18)) (.node 40585 (.leaf (1,3,7,11,18)) (.leaf (1,3,10,11,18)))))))))))

set_option maxRecDepth 100000 in
private def t1 : Tree :=
  (.node 23564 (.node 13484 (.node 7079 (.node 4619 (.node 4079 (.node 2504 (.node 2384 (.leaf (2,4,3,1,1)) (.node 2474 (.leaf (2,4,4,1,1)) (.leaf (2,4,10,1,1)))) (.node 2879 (.node 2804 (.leaf (2,4,1,2,1)) (.leaf (2,4,10,3,1))) (.node 3989 (.leaf (2,4,4,4,1)) (.leaf (2,4,1,11,1))))) (.node 4199 (.node 4169 (.node 4154 (.leaf (2,4,7,11,1)) (.leaf (2,4,1,12,1))) (.node 4184 (.leaf (2,4,2,12,1)) (.leaf (2,4,3,12,1)))) (.node 4259 (.node 4244 (.leaf (2,4,4,12,1)) (.leaf (2,4,7,12,1))) (.node 4529 (.leaf (2,4,8,12,1)) (.leaf (2,4,4,1,2)))))) (.node 6224 (.node 4949 (.node 4784 (.leaf (2,4,10,1,2)) (.node 4904 (.leaf (2,4,10,2,2)) (.leaf (2,4,7,3,2)))) (.node 5174 (.node 5024 (.leaf (2,4,10,3,2)) (.leaf (2,4,4,4,2))) (.node 5609 (.leaf (2,4,3,5,2)) (.leaf (2,4,10,7,2))))) (.node 6659 (.node 6374 (.node 6329 (.leaf (2,4,7,11,2)) (.leaf (2,4,3,12,2))) (.node 6404 (.leaf (2,4,6,12,2)) (.leaf (2,4,8,12,2)))) (.node 6794 (.node 6674 (.leaf (2,4,3,1,3)) (.leaf (2,4,4,1,3))) (.node 7049 (.leaf (2,4,1,2,3)) (.leaf (2,4,7,3,3))))))) (.node 10679 (.node 8474 (.node 7754 (.node 7094 (.leaf (2,4,9,3,3)) (.node 7319 (.leaf (2,4,10,3,3)) (.leaf (2,4,3,5,3)))) (.node 8279 (.node 8144 (.leaf (2,4,10,7,3)) (.leaf (2,4,3,10,3))) (.node 8444 (.leaf (2,4,1,11,3)) (.leaf (2,4,1,12,3))))) (.node 8564 (.node 8519 (.node 8489 (.leaf (2,4,3,12,3)) (.leaf (2,4,4,12,3))) (.node 8534 (.leaf (2,4,6,12,3)) (.leaf (2,4,7,12,3)))) (.node 9809 (.node 9074 (.leaf (2,4,9,12,3)) (.leaf (2,4,10,2,4))) (.node 10514 (.leaf (2,4,4,7,4)) (.leaf (2,4,7,11,4)))))) (.node 12734 (.node 11369 (.node 11084 (.node 10949 (.leaf (2,4,7,12,4)) (.leaf (2,4,3,1,5))) (.node 11219 (.leaf (2,4,1,2,5)) (.leaf (2,4,10,2,5)))) (.node 12044 (.node 11384 (.leaf (2,4,9,3,5)) (.leaf (2,4,10,3,5))) (.node 12659 (.leaf (2,4,10,7,5)) (.leaf (2,4,7,11,5))))) (.node 13094 (.node 12809 (.node 12749 (.leaf (2,4,1,12,5)) (.leaf (2,4,2,12,5))) (.node 12824 (.leaf (2,4,6,12,5)) (.leaf (2,4,7,12,5)))) (.node 13229 (.node 13199 (.leaf (2,4,3,1,6)) (.leaf (2,4,10,1,6))) (.node 13364 (.leaf (2,4,1,2,6)) (.leaf (2,4,10,2,6)))))))) (.node 17129 (.node 15509 (.node 14924 (.node 14099 (.node 13514 (.leaf (2,4,7,3,6)) (.node 13604 (.leaf (2,4,9,3,6)) (.leaf (2,4,4,4,6)))) (.node 14714 (.node 14159 (.leaf (2,4,4,7,6)) (.leaf (2,4,8,7,6))) (.node 14909 (.leaf (2,4,1,11,6)) (.leaf (2,4,3,12,6))))) (.node 14999 (.node 14969 (.node 14954 (.leaf (2,4,4,12,6)) (.leaf (2,4,6,12,6))) (.node 14984 (.leaf (2,4,7,12,6)) (.leaf (2,4,8,12,6)))) (.node 15344 (.node 15239 (.leaf (2,4,9,12,6)) (.leaf (2,4,3,1,7))) (.node 15374 (.leaf (2,4,10,1,7)) (.leaf (2,4,1,2,7)))))) (.node 16724 (.node 16244 (.node 15659 (.node 15629 (.leaf (2,4,10,2,7)) (.leaf (2,4,7,3,7))) (.node 15899 (.leaf (2,4,9,3,7)) (.leaf (2,4,3,5,7)))) (.node 16334 (.node 16304 (.leaf (2,4,4,7,7)) (.leaf (2,4,8,7,7))) (.node 16454 (.leaf (2,4,10,7,7)) (.leaf (2,4,7,8,7))))) (.node 17039 (.node 16949 (.node 16859 (.leaf (2,4,3,10,7)) (.leaf (2,4,1,11,7))) (.node 17024 (.leaf (2,4,7,11,7)) (.leaf (2,4,1,12,7)))) (.node 17069 (.node 17054 (.leaf (2,4,2,12,7)) (.leaf (2,4,3,12,7))) (.node 17114 (.leaf (2,4,4,12,7)) (.leaf (2,4,7,12,7))))))) (.node 19199 (.node 18389 (.node 17399 (.node 17144 (.leaf (2,4,8,12,7)) (.node 17384 (.leaf (2,4,9,12,7)) (.leaf (2,4,3,1,8)))) (.node 17804 (.node 17519 (.leaf (2,4,4,1,8)) (.leaf (2,4,1,2,8))) (.node 17819 (.leaf (2,4,9,3,8)) (.leaf (2,4,10,3,8))))) (.node 19004 (.node 18599 (.node 18479 (.leaf (2,4,4,7,8)) (.leaf (2,4,10,7,8))) (.node 18869 (.leaf (2,4,7,8,8)) (.leaf (2,4,3,10,8)))) (.node 19169 (.node 19094 (.leaf (2,4,1,11,8)) (.leaf (2,4,7,11,8))) (.node 19184 (.leaf (2,4,1,12,8)) (.leaf (2,4,2,12,8)))))) (.node 22109 (.node 19289 (.node 19244 (.node 19214 (.leaf (2,4,3,12,8)) (.leaf (2,4,4,12,8))) (.node 19274 (.leaf (2,4,6,12,8)) (.leaf (2,4,8,12,8)))) (.node 21779 (.node 21674 (.leaf (2,4,9,12,8)) (.leaf (2,4,3,1,10))) (.node 21809 (.leaf (2,4,10,1,10)) (.leaf (2,4,1,2,10))))) (.node 22769 (.node 22334 (.node 22184 (.leaf (2,4,10,3,10)) (.leaf (2,4,4,4,10))) (.node 22679 (.leaf (2,4,3,5,10)) (.leaf (2,4,4,7,10)))) (.node 23459 (.node 22889 (.leaf (2,4,10,7,10)) (.leaf (2,4,7,8,10))) (.node 23489 (.leaf (2,4,1,12,10)) (.leaf (2,4,3,12,10))))))))) (.node 32909 (.node 28769 (.node 26969 (.node 25619 (.node 24209 (.node 23579 (.leaf (2,4,8,12,10)) (.node 24089 (.leaf (2,4,9,12,10)) (.leaf (2,4,10,2,11)))) (.node 24884 (.node 24479 (.leaf (2,4,7,3,11)) (.leaf (2,4,3,5,11))) (.node 24914 (.leaf (2,4,8,7,11)) (.leaf (2,4,10,7,11))))) (.node 25979 (.node 25649 (.node 25634 (.leaf (2,4,2,12,11)) (.leaf (2,4,3,12,11))) (.node 25964 (.leaf (2,4,4,12,11)) (.leaf (2,4,3,1,12)))) (.node 26384 (.node 26354 (.leaf (2,4,4,1,12)) (.leaf (2,4,7,3,12))) (.node 26474 (.leaf (2,4,9,3,12)) (.leaf (2,4,4,4,12)))))) (.node 27794 (.node 27674 (.node 27059 (.leaf (2,4,4,7,12)) (.node 27179 (.leaf (2,4,10,7,12)) (.leaf (2,4,7,8,12)))) (.node 27764 (.node 27749 (.leaf (2,4,7,11,12)) (.leaf (2,4,1,12,12))) (.node 27779 (.leaf (2,4,2,12,12)) (.leaf (2,4,3,12,12))))) (.node 28124 (.node 27854 (.node 27839 (.leaf (2,4,4,12,12)) (.leaf (2,4,7,12,12))) (.node 27869 (.leaf (2,4,8,12,12)) (.leaf (2,4,9,12,12)))) (.node 28499 (.node 28214 (.leaf (2,4,4,1,13)) (.leaf (2,4,10,1,13))) (.node 28544 (.leaf (2,4,7,3,13)) (.leaf (2,4,10,3,13))))))) (.node 30689 (.node 29939 (.node 29594 (.node 29114 (.leaf (2,4,3,5,13)) (.node 29174 (.leaf (2,4,4,7,13)) (.leaf (2,4,8,7,13)))) (.node 29894 (.node 29729 (.leaf (2,4,3,10,13)) (.leaf (2,4,1,11,13))) (.node 29909 (.leaf (2,4,1,12,13)) (.leaf (2,4,2,12,13))))) (.node 30014 (.node 29984 (.node 29969 (.leaf (2,4,4,12,13)) (.leaf (2,4,6,12,13))) (.node 29999 (.leaf (2,4,7,12,13)) (.leaf (2,4,8,12,13)))) (.node 30389 (.node 30359 (.leaf (2,4,9,12,13)) (.leaf (2,4,10,1,14))) (.node 30644 (.leaf (2,4,1,2,14)) (.leaf (2,4,7,3,14)))))) (.node 32084 (.node 31739 (.node 31319 (.node 30764 (.leaf (2,4,10,3,14)) (.leaf (2,4,4,4,14))) (.node 31469 (.leaf (2,4,8,7,14)) (.leaf (2,4,7,8,14)))) (.node 32039 (.node 31964 (.leaf (2,4,3,10,14)) (.leaf (2,4,7,11,14))) (.node 32054 (.leaf (2,4,1,12,14)) (.leaf (2,4,2,12,14))))) (.node 32414 (.node 32159 (.node 32114 (.leaf (2,4,4,12,14)) (.leaf (2,4,6,12,14))) (.node 32399 (.leaf (2,4,9,12,14)) (.leaf (2,4,3,1,15)))) (.node 32789 (.node 32669 (.leaf (2,4,4,1,15)) (.leaf (2,4,10,2,15))) (.node 32834 (.leaf (2,4,7,3,15)) (.leaf (2,4,10,3,15)))))))) (.node 36704 (.node 34649 (.node 34184 (.node 33464 (.node 33059 (.leaf (2,4,4,4,15)) (.node 33404 (.leaf (2,4,3,5,15)) (.leaf (2,4,4,7,15)))) (.node 33884 (.node 33614 (.leaf (2,4,8,7,15)) (.leaf (2,4,7,8,15))) (.node 34109 (.leaf (2,4,3,10,15)) (.leaf (2,4,7,11,15))))) (.node 34274 (.node 34229 (.node 34214 (.leaf (2,4,1,12,15)) (.leaf (2,4,3,12,15))) (.node 34259 (.leaf (2,4,4,12,15)) (.leaf (2,4,6,12,15)))) (.node 34304 (.node 34289 (.leaf (2,4,7,12,15)) (.leaf (2,4,8,12,15))) (.node 34544 (.leaf (2,4,9,12,15)) (.leaf (2,4,3,1,16)))))) (.node 36029 (.node 35204 (.node 34964 (.node 34814 (.leaf (2,4,10,1,16)) (.leaf (2,4,10,2,16))) (.node 35054 (.leaf (2,4,9,3,16)) (.leaf (2,4,4,4,16)))) (.node 35609 (.node 35549 (.leaf (2,4,3,5,16)) (.leaf (2,4,4,7,16))) (.node 35759 (.leaf (2,4,8,7,16)) (.leaf (2,4,7,8,16))))) (.node 36374 (.node 36254 (.node 36164 (.leaf (2,4,3,10,16)) (.leaf (2,4,1,11,16))) (.node 36344 (.leaf (2,4,7,11,16)) (.leaf (2,4,2,12,16)))) (.node 36419 (.node 36404 (.leaf (2,4,4,12,16)) (.leaf (2,4,6,12,16))) (.node 36434 (.leaf (2,4,7,12,16)) (.leaf (2,4,8,12,16))))))) (.node 38564 (.node 37754 (.node 37079 (.node 36824 (.leaf (2,4,4,1,17)) (.node 36959 (.leaf (2,4,1,2,17)) (.leaf (2,4,10,2,17)))) (.node 37199 (.node 37109 (.leaf (2,4,7,3,17)) (.leaf (2,4,9,3,17))) (.node 37349 (.leaf (2,4,4,4,17)) (.leaf (2,4,3,5,17))))) (.node 38309 (.node 37904 (.node 37784 (.leaf (2,4,8,7,17)) (.leaf (2,4,10,7,17))) (.node 38174 (.leaf (2,4,7,8,17)) (.leaf (2,4,3,10,17)))) (.node 38504 (.node 38489 (.leaf (2,4,1,11,17)) (.leaf (2,4,2,12,17))) (.node 38549 (.leaf (2,4,3,12,17)) (.leaf (2,4,6,12,17)))))) (.node 39344 (.node 38849 (.node 38594 (.node 38579 (.leaf (2,4,7,12,17)) (.leaf (2,4,8,12,17))) (.node 38834 (.leaf (2,4,9,12,17)) (.leaf (2,4,3,1,18)))) (.node 39224 (.node 38969 (.leaf (2,4,4,1,18)) (.leaf (2,4,1,2,18))) (.node 39254 (.leaf (2,4,7,3,18)) (.leaf (2,4,9,3,18))))) (.node 40049 (.node 39839 (.node 39494 (.leaf (2,4,4,4,18)) (.leaf (2,4,3,5,18))) (.node 39899 (.leaf (2,4,4,7,18)) (.leaf (2,4,8,7,18)))) (.node 40454 (.node 40319 (.leaf (2,4,7,8,18)) (.leaf (2,4,3,10,18))) (.node 40544 (.leaf (2,4,1,11,18)) (.leaf (2,4,7,11,18))))))))))

set_option maxRecDepth 100000 in
private def t2 : Tree :=
  (.node 23230 (.node 11005 (.node 7775 (.node 5630 (.node 3385 (.node 2425 (.leaf (1,3,6,1,1)) (.node 2860 (.leaf (1,3,7,1,1)) (.leaf (1,3,3,4,1)))) (.node 4550 (.node 3925 (.leaf (1,3,5,7,1)) (.leaf (1,3,8,10,1))) (.node 5035 (.leaf (2,1,6,1,2)) (.leaf (1,3,5,4,2))))) (.node 6350 (.node 5855 (.leaf (2,1,1,8,2)) (.node 5890 (.leaf (2,1,5,9,2)) (.leaf (1,3,7,9,2)))) (.node 7150 (.node 6700 (.leaf (2,1,5,12,2)) (.leaf (1,3,6,1,3))) (.node 7675 (.leaf (1,3,3,4,3)) (.leaf (1,3,5,7,3)))))) (.node 9325 (.node 8495 (.node 8000 (.leaf (2,1,1,8,3)) (.node 8035 (.leaf (2,1,5,9,3)) (.leaf (1,3,7,9,3)))) (.node 8860 (.node 8840 (.leaf (2,1,5,12,3)) (.leaf (2,1,6,1,4))) (.node 9295 (.leaf (1,3,7,1,4)) (.leaf (1,3,3,4,4))))) (.node 10180 (.node 9920 (.leaf (1,3,5,4,4)) (.node 10145 (.leaf (2,1,1,8,4)) (.leaf (2,1,5,9,4)))) (.node 10640 (.node 10360 (.leaf (1,3,7,9,4)) (.leaf (1,3,8,10,4))) (.node 10990 (.leaf (2,1,5,12,4)) (.leaf (1,3,6,1,5))))))) (.node 15760 (.node 12785 (.node 12065 (.node 11440 (.leaf (1,3,7,1,5)) (.node 11470 (.leaf (1,3,3,4,5)) (.leaf (1,3,5,4,5)))) (.node 12325 (.node 12290 (.leaf (2,1,1,8,5)) (.leaf (2,1,5,9,5))) (.node 12505 (.leaf (1,3,7,9,5)) (.leaf (1,3,8,10,5))))) (.node 14110 (.node 13130 (.leaf (2,1,5,12,5)) (.node 13135 (.leaf (2,1,6,1,6)) (.leaf (1,3,6,1,6)))) (.node 15295 (.node 15275 (.leaf (1,3,5,7,6)) (.leaf (2,1,6,1,7))) (.node 15730 (.leaf (1,3,7,1,7)) (.leaf (1,3,3,4,7)))))) (.node 18400 (.node 16615 (.node 16255 (.leaf (1,3,5,4,7)) (.node 16355 (.leaf (1,3,5,7,7)) (.leaf (2,1,1,8,7)))) (.node 17420 (.node 16795 (.leaf (1,3,7,9,7)) (.leaf (1,3,8,10,7))) (.node 17425 (.leaf (2,1,6,1,8)) (.leaf (1,3,6,1,8))))) (.node 21715 (.node 18725 (.leaf (1,3,5,7,8)) (.node 18940 (.leaf (2,1,5,9,8)) (.leaf (1,3,8,10,8)))) (.node 22790 (.node 22195 (.leaf (1,3,6,1,10)) (.leaf (1,3,5,4,10))) (.node 23050 (.leaf (2,1,1,8,10)) (.leaf (1,3,7,9,10)))))))) (.node 32455 (.node 27080 (.node 25375 (.node 23875 (.node 23510 (.leaf (1,3,8,10,10)) (.node 23860 (.leaf (2,1,5,12,10)) (.leaf (1,3,6,1,11)))) (.node 24340 (.node 24310 (.leaf (1,3,7,1,11)) (.leaf (1,3,3,4,11))) (.node 25160 (.leaf (1,3,5,4,11)) (.leaf (2,1,5,9,11))))) (.node 26020 (.node 26000 (.leaf (1,3,8,10,11)) (.node 26005 (.leaf (2,1,6,1,12)) (.leaf (1,3,6,1,12)))) (.node 26485 (.node 26455 (.leaf (1,3,7,1,12)) (.leaf (1,3,3,4,12))) (.node 26980 (.leaf (1,3,5,4,12)) (.leaf (1,3,5,7,12)))))) (.node 29450 (.node 27800 (.node 27340 (.leaf (2,1,1,8,12)) (.node 27520 (.leaf (1,3,7,9,12)) (.leaf (1,3,8,10,12)))) (.node 28630 (.node 28145 (.leaf (2,1,5,12,12)) (.leaf (2,1,6,1,13))) (.node 29125 (.leaf (1,3,5,4,13)) (.leaf (1,3,5,7,13))))) (.node 30295 (.node 29945 (.leaf (2,1,5,9,13)) (.node 30290 (.leaf (2,1,5,12,13)) (.leaf (2,1,6,1,14)))) (.node 30745 (.node 30310 (.leaf (1,3,6,1,14)) (.leaf (1,3,7,1,14))) (.node 32435 (.leaf (1,3,3,4,14)) (.leaf (2,1,6,1,15))))))) (.node 36745 (.node 35560 (.node 33740 (.node 33415 (.leaf (1,3,7,1,15)) (.node 33515 (.leaf (1,3,5,7,15)) (.leaf (2,1,1,8,15)))) (.node 34235 (.node 33775 (.leaf (2,1,5,9,15)) (.leaf (1,3,7,9,15))) (.node 35065 (.leaf (2,1,5,12,15)) (.leaf (1,3,5,4,16))))) (.node 35920 (.node 35660 (.leaf (1,3,5,7,16)) (.node 35885 (.leaf (2,1,1,8,16)) (.leaf (2,1,5,9,16)))) (.node 36380 (.node 36100 (.leaf (1,3,7,9,16)) (.leaf (1,3,8,10,16))) (.node 36730 (.leaf (2,1,5,12,16)) (.leaf (1,3,6,1,17)))))) (.node 38525 (.node 37705 (.node 37180 (.leaf (1,3,7,1,17)) (.node 37210 (.leaf (1,3,3,4,17)) (.leaf (1,3,5,4,17)))) (.node 38065 (.node 37805 (.leaf (1,3,5,7,17)) (.leaf (2,1,1,8,17))) (.node 38245 (.leaf (1,3,7,9,17)) (.leaf (1,3,8,10,17))))) (.node 39950 (.node 38890 (.node 38870 (.leaf (2,1,5,12,17)) (.leaf (2,1,6,1,18))) (.node 39325 (.leaf (1,3,7,1,18)) (.leaf (1,3,3,4,18)))) (.node 40210 (.node 40175 (.leaf (2,1,1,8,18)) (.leaf (2,1,5,9,18))) (.node 40670 (.leaf (1,3,7,9,18)) (.leaf (2,1,5,12,18)))))))))

set_option maxRecDepth 100000 in
private def t3 : Tree :=
  (.node 21704 (.node 8834 (.node 4709 (.node 3344 (.node 2444 (.leaf (2,4,5,1,1)) (.node 2744 (.leaf (2,4,8,1,1)) (.leaf (2,4,6,3,1)))) (.node 4544 (.leaf (2,4,2,7,1)) (.node 4589 (.leaf (2,4,5,1,2)) (.leaf (2,4,8,1,2))))) (.node 6689 (.node 4889 (.leaf (2,4,5,2,2)) (.node 5489 (.leaf (2,4,6,3,2)) (.leaf (2,4,2,7,2)))) (.node 7034 (.leaf (2,4,5,1,3)) (.node 7634 (.leaf (2,4,6,3,3)) (.leaf (2,4,2,7,3)))))) (.node 13124 (.node 11144 (.node 8999 (.leaf (2,4,5,1,4)) (.node 10979 (.leaf (2,4,5,2,4)) (.leaf (2,4,5,1,5)))) (.node 11324 (.leaf (2,4,5,2,5)) (.node 11924 (.leaf (2,4,6,3,5)) (.leaf (2,4,2,7,5))))) (.node 15314 (.node 13289 (.leaf (2,4,5,1,6)) (.node 13469 (.leaf (2,4,5,2,6)) (.leaf (2,4,6,3,6)))) (.node 16214 (.node 15434 (.leaf (2,4,8,1,7)) (.leaf (2,4,5,2,7))) (.node 17579 (.leaf (2,4,2,7,7)) (.leaf (2,4,5,2,8))))))) (.node 30629 (.node 24794 (.node 22049 (.node 21749 (.leaf (2,4,5,1,10)) (.node 21869 (.leaf (2,4,8,1,10)) (.leaf (2,4,5,2,10)))) (.node 22649 (.leaf (2,4,6,3,10)) (.node 24014 (.leaf (2,4,2,7,10)) (.leaf (2,4,5,2,11))))) (.node 28139 (.node 26039 (.leaf (2,4,2,7,11)) (.node 26939 (.leaf (2,4,8,1,12)) (.leaf (2,4,2,7,12)))) (.node 30284 (.node 29084 (.leaf (2,4,5,1,13)) (.leaf (2,4,2,7,13))) (.node 30329 (.leaf (2,4,5,1,14)) (.leaf (2,4,8,1,14)))))) (.node 34919 (.node 32774 (.node 31229 (.leaf (2,4,6,3,14)) (.node 32594 (.leaf (2,4,2,7,14)) (.leaf (2,4,5,2,15)))) (.node 34574 (.leaf (2,4,6,3,15)) (.node 34619 (.leaf (2,4,5,1,16)) (.leaf (2,4,8,1,16))))) (.node 38909 (.node 36764 (.leaf (2,4,6,3,16)) (.node 38864 (.leaf (2,4,8,1,17)) (.leaf (2,4,5,1,18)))) (.node 39209 (.node 39029 (.leaf (2,4,8,1,18)) (.leaf (2,4,5,2,18))) (.node 39809 (.leaf (2,4,6,3,18)) (.leaf (2,4,2,7,18))))))))

set_option maxRecDepth 100000 in
private def t4 : Tree :=
  (.node 18950 (.node 12080 (.node 7705 (.node 3935 (.node 3500 (.leaf (1,3,7,7,1)) (.leaf (2,1,2,8,1))) (.node 7160 (.leaf (2,1,9,10,1)) (.leaf (2,1,4,4,3)))) (.node 8225 (.node 7790 (.leaf (1,3,7,7,3)) (.leaf (2,1,2,8,3))) (.node 9305 (.leaf (2,1,9,10,3)) (.node 9850 (.leaf (2,1,4,4,4)) (.leaf (1,3,7,7,4)))))) (.node 16370 (.node 13595 (.node 12515 (.leaf (2,1,2,8,5)) (.leaf (2,1,9,10,5))) (.node 14225 (.leaf (2,1,4,4,6)) (.node 14660 (.leaf (2,1,2,8,6)) (.leaf (2,1,9,10,6))))) (.node 17885 (.node 16805 (.leaf (2,1,2,8,7)) (.leaf (2,1,9,10,7))) (.node 18430 (.leaf (2,1,4,4,8)) (.node 18515 (.leaf (1,3,7,7,8)) (.leaf (2,1,2,8,8))))))) (.node 30755 (.node 24865 (.node 22805 (.node 22175 (.leaf (2,1,9,10,8)) (.leaf (2,1,4,4,10))) (.node 23240 (.leaf (2,1,2,8,10)) (.node 24320 (.leaf (2,1,9,10,10)) (.leaf (2,1,4,4,11))))) (.node 26465 (.node 25385 (.leaf (1,3,7,7,11)) (.leaf (2,1,9,10,11))) (.node 27010 (.leaf (2,1,4,4,12)) (.node 27530 (.leaf (1,3,7,7,12)) (.leaf (2,1,9,10,12)))))) (.node 36110 (.node 31385 (.node 31300 (.leaf (2,1,4,4,14)) (.leaf (1,3,7,7,14))) (.node 32900 (.leaf (2,1,2,8,14)) (.node 35590 (.leaf (2,1,4,4,15)) (.leaf (1,3,7,7,16))))) (.node 37820 (.node 37735 (.leaf (2,1,9,10,16)) (.leaf (1,3,7,7,17))) (.node 39880 (.leaf (2,1,2,8,17)) (.node 39965 (.leaf (1,3,7,7,18)) (.leaf (2,1,2,8,18))))))))

set_option maxRecDepth 100000 in
private def t5 : Tree :=
  (.node 22055 (.node 12295 (.node 6820 (.node 4100 (.node 3545 (.node 2530 (.leaf (2,1,8,1,1)) (.node 2935 (.leaf (1,3,3,2,1)) (.leaf (1,3,8,4,1)))) (.node 3925 (.leaf (2,1,5,8,1)) (.node 3955 (.leaf (1,3,8,10,1)) (.leaf (1,3,10,10,1))))) (.node 5810 (.node 4550 (.leaf (2,1,9,11,1)) (.node 5795 (.leaf (2,1,6,1,2)) (.leaf (2,1,1,9,2)))) (.node 6670 (.node 5980 (.leaf (2,1,2,9,2)) (.leaf (1,3,2,10,2))) (.node 6805 (.leaf (1,3,4,1,3)) (.leaf (1,3,2,2,3)))))) (.node 8965 (.node 8005 (.node 6860 (.leaf (1,3,3,2,3)) (.node 7835 (.leaf (2,1,6,2,3)) (.leaf (2,1,5,8,3)))) (.node 8185 (.leaf (1,3,5,9,3)) (.node 8540 (.leaf (1,3,6,10,3)) (.leaf (2,1,8,12,3))))) (.node 11050 (.node 9335 (.leaf (1,3,3,2,4)) (.node 10150 (.leaf (2,1,6,4,4)) (.leaf (1,3,5,9,4)))) (.node 11285 (.node 11110 (.leaf (1,3,10,1,5)) (.leaf (1,3,3,2,5))) (.node 12095 (.leaf (2,1,4,3,5)) (.leaf (2,1,3,8,5))))))) (.node 15940 (.node 14440 (.node 13670 (.node 13235 (.leaf (1,3,5,9,5)) (.node 13255 (.leaf (2,1,2,2,6)) (.leaf (1,3,3,2,6)))) (.node 13760 (.leaf (2,1,9,4,6)) (.node 14345 (.leaf (2,1,4,5,6)) (.leaf (2,1,10,8,6))))) (.node 14585 (.node 14465 (.leaf (1,3,5,9,6)) (.node 14470 (.leaf (2,1,7,9,6)) (.leaf (1,3,7,9,6)))) (.node 15400 (.node 14810 (.leaf (2,1,4,10,6)) (.leaf (2,1,8,11,6))) (.node 15880 (.leaf (1,3,3,2,7)) (.leaf (1,3,2,5,7)))))) (.node 18550 (.node 16585 (.node 16280 (.leaf (1,3,6,5,7)) (.node 16415 (.leaf (2,1,7,7,7)) (.leaf (2,1,5,8,7)))) (.node 17540 (.leaf (1,3,5,9,7)) (.node 18395 (.leaf (2,1,3,2,8)) (.leaf (2,1,5,7,8))))) (.node 18890 (.node 18560 (.leaf (1,3,4,8,8)) (.node 18730 (.leaf (2,1,5,8,8)) (.leaf (1,3,5,9,8)))) (.node 19025 (.node 18965 (.leaf (2,1,5,10,8)) (.leaf (2,1,10,10,8))) (.node 21835 (.leaf (2,1,3,11,8)) (.leaf (1,3,3,2,10)))))))) (.node 31865 (.node 27310 (.node 24520 (.node 23500 (.node 22370 (.leaf (2,1,7,3,10)) (.node 22850 (.leaf (2,1,6,5,10)) (.leaf (2,1,5,8,10)))) (.node 23980 (.leaf (1,3,4,12,10)) (.node 23990 (.leaf (1,3,3,2,11)) (.leaf (2,1,4,2,11))))) (.node 26015 (.node 24560 (.leaf (1,3,6,5,11)) (.node 24565 (.leaf (2,1,9,5,11)) (.leaf (1,3,9,5,11)))) (.node 27005 (.node 26125 (.leaf (2,1,7,1,12)) (.leaf (1,3,3,2,12))) (.node 27040 (.leaf (2,1,7,7,12)) (.leaf (1,3,9,7,12)))))) (.node 29800 (.node 29155 (.node 27470 (.leaf (1,3,5,9,12)) (.node 28270 (.leaf (2,1,5,10,12)) (.leaf (1,3,3,2,13)))) (.node 29285 (.leaf (1,3,7,7,13)) (.node 29455 (.leaf (2,1,5,8,13)) (.leaf (1,3,5,9,13))))) (.node 31235 (.node 30670 (.leaf (1,3,6,11,13)) (.node 31210 (.leaf (1,3,9,3,14)) (.leaf (1,3,1,7,14)))) (.node 31600 (.node 31465 (.leaf (2,1,3,7,14)) (.leaf (1,3,7,8,14))) (.node 31615 (.leaf (1,3,5,9,14)) (.leaf (1,3,6,9,14))))))) (.node 35270 (.node 33080 (.node 32470 (.node 31885 (.leaf (2,1,1,11,14)) (.node 32170 (.leaf (1,3,2,11,14)) (.leaf (1,3,10,12,14)))) (.node 32560 (.leaf (1,3,8,1,15)) (.node 32875 (.leaf (1,3,3,2,15)) (.leaf (1,3,2,4,15))))) (.node 33985 (.node 33530 (.leaf (2,1,5,5,15)) (.node 33935 (.leaf (2,1,2,8,15)) (.leaf (2,1,7,10,15)))) (.node 34955 (.node 34705 (.leaf (1,3,10,10,15)) (.leaf (1,3,3,2,16))) (.node 35245 (.leaf (2,1,9,3,16)) (.leaf (1,3,6,5,16)))))) (.node 39095 (.node 36850 (.node 35960 (.leaf (2,1,8,5,16)) (.node 36220 (.leaf (2,1,10,9,16)) (.leaf (1,3,5,11,16)))) (.node 38995 (.node 37270 (.leaf (1,3,3,2,17)) (.leaf (1,3,9,4,17))) (.node 39035 (.leaf (1,3,3,2,18)) (.leaf (2,1,6,2,18))))) (.node 40075 (.node 39800 (.leaf (2,1,10,2,18)) (.node 40010 (.leaf (2,1,2,7,18)) (.leaf (2,1,5,8,18)))) (.node 40450 (.node 40085 (.leaf (1,3,9,8,18)) (.leaf (2,1,10,8,18))) (.node 40655 (.leaf (1,3,1,11,18)) (.leaf (2,1,4,12,18)))))))))

set_option maxRecDepth 100000 in
private def t6 : Tree :=
  (.node 22910 (.node 12500 (.node 10105 (.leaf (1,3,10,11,2)) (.leaf (1,3,2,9,4))) (.node 12595 (.leaf (2,1,8,10,5)) (.node 16945 (.leaf (1,3,3,11,5)) (.leaf (1,3,7,11,7))))) (.node 27685 (.node 25510 (.leaf (2,1,9,8,10)) (.node 27425 (.leaf (1,3,6,11,11)) (.leaf (2,1,2,10,12)))) (.node 31885 (.leaf (1,3,8,11,12)) (.node 40450 (.leaf (1,3,2,11,14)) (.leaf (1,3,1,11,18))))))

set_option maxRecDepth 100000 in
private def t7 : Tree :=
  (.node 23534 (.node 14879 (.node 6314 (.leaf (2,4,4,7,1)) (.leaf (2,4,2,12,2))) (.node 19259 (.leaf (2,4,1,12,6)) (.leaf (2,4,7,12,8)))) (.node 32144 (.node 29924 (.leaf (2,4,6,12,10)) (.leaf (2,4,3,12,13))) (.node 36449 (.leaf (2,4,8,12,14)) (.node 38519 (.leaf (2,4,9,12,16)) (.leaf (2,4,4,12,17))))))

set_option maxRecDepth 100000 in
private def t8 : Tree :=
  (.node 22220 (.node 11470 (.node 6830 (.node 4520 (.node 3335 (.node 2890 (.node 2710 (.leaf (2,1,4,2,1)) (.node 2725 (.leaf (1,3,4,3,1)) (.leaf (1,3,5,3,1)))) (.node 2915 (.leaf (1,3,5,4,1)) (.node 3095 (.leaf (2,1,7,4,1)) (.leaf (2,1,8,5,1))))) (.node 3880 (.node 3605 (.leaf (2,1,2,7,1)) (.node 3710 (.leaf (2,1,9,8,1)) (.leaf (2,1,5,9,1)))) (.node 4045 (.node 3950 (.leaf (1,3,5,10,1)) (.leaf (2,1,10,10,1))) (.node 4225 (.leaf (1,3,5,11,1)) (.leaf (1,3,6,12,1)))))) (.node 6020 (.node 5035 (.node 4685 (.leaf (2,1,4,1,2)) (.node 4870 (.leaf (2,1,4,2,2)) (.leaf (1,3,5,3,2)))) (.node 5825 (.node 5060 (.leaf (1,3,5,4,2)) (.leaf (2,1,7,4,2))) (.node 5855 (.leaf (2,1,3,9,2)) (.leaf (2,1,5,9,2))))) (.node 6190 (.node 6025 (.leaf (2,1,5,10,2)) (.node 6095 (.leaf (1,3,5,10,2)) (.leaf (2,1,10,10,2)))) (.node 6370 (.node 6350 (.leaf (1,3,5,11,2)) (.leaf (2,1,5,12,2))) (.node 6730 (.leaf (1,3,6,12,2)) (.leaf (1,3,8,1,3))))))) (.node 9325 (.node 8000 (.node 7015 (.node 6845 (.leaf (2,1,4,2,3)) (.node 7000 (.leaf (2,1,5,2,3)) (.leaf (1,3,4,3,3)))) (.node 7895 (.node 7750 (.leaf (1,3,5,3,3)) (.leaf (1,3,10,7,3))) (.node 7970 (.leaf (2,1,9,8,3)) (.leaf (2,1,3,9,3))))) (.node 8515 (.node 8170 (.leaf (2,1,5,9,3)) (.node 8335 (.leaf (1,3,5,10,3)) (.leaf (1,3,5,11,3)))) (.node 8875 (.node 8810 (.leaf (1,3,6,12,3)) (.leaf (2,1,4,1,4))) (.node 9145 (.leaf (1,3,8,1,4)) (.leaf (1,3,4,3,4)))))) (.node 10310 (.node 9770 (.node 9350 (.leaf (1,3,5,4,4)) (.node 9520 (.leaf (2,1,7,4,4)) (.leaf (1,3,7,5,4)))) (.node 10040 (.node 9895 (.leaf (2,1,2,7,4)) (.leaf (1,3,10,7,4))) (.node 10115 (.leaf (2,1,9,8,4)) (.leaf (2,1,3,9,4))))) (.node 10480 (.node 10315 (.leaf (2,1,5,10,4)) (.node 10420 (.leaf (1,3,5,10,4)) (.leaf (1,3,1,11,4)))) (.node 10955 (.node 10660 (.leaf (1,3,5,11,4)) (.leaf (1,3,6,12,4))) (.node 11020 (.leaf (2,1,4,1,5)) (.leaf (1,3,8,1,5)))))))) (.node 15760 (.node 13265 (.node 12290 (.node 11675 (.node 11495 (.leaf (1,3,5,4,5)) (.node 11665 (.leaf (2,1,7,4,5)) (.leaf (1,3,7,5,5)))) (.node 12185 (.leaf (2,1,8,5,5)) (.node 12260 (.leaf (2,1,9,8,5)) (.leaf (2,1,3,9,5))))) (.node 12530 (.node 12455 (.leaf (2,1,5,9,5)) (.node 12460 (.leaf (2,1,5,10,5)) (.leaf (1,3,5,10,5)))) (.node 12805 (.node 12565 (.leaf (2,1,10,10,5)) (.leaf (1,3,1,11,5))) (.node 13100 (.leaf (1,3,6,12,5)) (.leaf (2,1,4,1,6)))))) (.node 14770 (.node 14060 (.node 13435 (.leaf (2,1,4,2,6)) (.node 13615 (.leaf (1,3,4,3,6)) (.leaf (1,3,5,4,6)))) (.node 14500 (.node 14435 (.leaf (2,1,2,7,6)) (.leaf (2,1,5,9,6))) (.node 14710 (.leaf (1,3,9,9,6)) (.leaf (1,3,1,11,6))))) (.node 15310 (.node 14930 (.leaf (1,3,5,11,6)) (.node 14950 (.leaf (2,1,5,12,6)) (.leaf (1,3,6,12,6)))) (.node 15425 (.node 15410 (.leaf (1,3,8,1,7)) (.leaf (2,1,4,2,7))) (.node 15595 (.leaf (2,1,5,2,7)) (.leaf (1,3,5,3,7))))))) (.node 18110 (.node 16820 (.node 16205 (.node 15785 (.leaf (1,3,5,4,7)) (.node 15955 (.leaf (2,1,7,4,7)) (.leaf (1,3,7,5,7)))) (.node 16645 (.node 16580 (.leaf (2,1,2,7,7)) (.leaf (2,1,5,9,7))) (.node 16750 (.leaf (1,3,9,9,7)) (.leaf (1,3,5,10,7))))) (.node 17390 (.node 16855 (.leaf (2,1,10,10,7)) (.node 17075 (.leaf (1,3,1,11,7)) (.leaf (2,1,5,12,7)))) (.node 17570 (.node 17555 (.leaf (2,1,4,1,8)) (.leaf (2,1,4,2,8))) (.node 17725 (.leaf (2,1,5,2,8)) (.leaf (1,3,4,3,8)))))) (.node 18890 (.node 18620 (.node 18350 (.leaf (2,1,8,5,8)) (.node 18475 (.leaf (2,1,2,7,8)) (.leaf (1,3,10,7,8)))) (.node 18725 (.node 18695 (.leaf (2,1,9,8,8)) (.leaf (2,1,3,9,8))) (.node 18790 (.leaf (2,1,5,9,8)) (.leaf (1,3,9,9,8))))) (.node 19220 (.node 18965 (.leaf (2,1,5,10,8)) (.node 19060 (.leaf (2,1,10,10,8)) (.leaf (1,3,5,11,8)))) (.node 22015 (.node 21860 (.leaf (2,1,5,12,8)) (.leaf (2,1,5,2,10))) (.node 22195 (.leaf (1,3,4,3,10)) (.leaf (1,3,5,4,10))))))))) (.node 32470 (.node 27055 (.node 24785 (.node 23510 (.node 22765 (.node 22390 (.leaf (2,1,7,4,10)) (.node 22400 (.leaf (1,3,7,5,10)) (.leaf (2,1,8,5,10)))) (.node 22910 (.leaf (1,3,10,7,10)) (.node 23080 (.leaf (2,1,9,8,10)) (.leaf (1,3,9,9,10))))) (.node 24175 (.node 23530 (.leaf (2,1,5,12,10)) (.node 23990 (.leaf (1,3,6,12,10)) (.leaf (2,1,4,2,11)))) (.node 24365 (.node 24340 (.leaf (1,3,5,3,11)) (.leaf (1,3,5,4,11))) (.node 24545 (.leaf (2,1,7,4,11)) (.leaf (2,1,8,5,11)))))) (.node 25970 (.node 25330 (.node 25160 (.leaf (2,1,2,7,11)) (.node 25225 (.leaf (2,1,5,9,11)) (.leaf (1,3,9,9,11)))) (.node 25435 (.node 25400 (.leaf (1,3,5,10,11)) (.leaf (2,1,10,10,11))) (.node 25675 (.leaf (1,3,1,11,11)) (.leaf (1,3,6,12,11))))) (.node 26305 (.node 26035 (.leaf (2,1,4,1,12)) (.node 26150 (.leaf (1,3,8,1,12)) (.leaf (2,1,5,2,12)))) (.node 26690 (.node 26320 (.leaf (1,3,4,3,12)) (.leaf (1,3,5,3,12))) (.node 26930 (.leaf (2,1,8,5,12)) (.leaf (2,1,2,7,12))))))) (.node 29200 (.node 27640 (.node 27470 (.node 27275 (.leaf (1,3,10,7,12)) (.node 27370 (.leaf (2,1,3,9,12)) (.leaf (1,3,9,9,12)))) (.node 27545 (.node 27475 (.leaf (2,1,5,10,12)) (.leaf (1,3,5,10,12))) (.node 27580 (.leaf (2,1,10,10,12)) (.leaf (1,3,1,11,12))))) (.node 28115 (.node 27800 (.leaf (1,3,5,11,12)) (.node 27820 (.leaf (2,1,5,12,12)) (.leaf (1,3,6,12,12)))) (.node 28465 (.node 28180 (.leaf (2,1,4,1,13)) (.leaf (1,3,8,1,13))) (.node 28630 (.leaf (1,3,5,3,13)) (.leaf (1,3,5,4,13)))))) (.node 30610 (.node 29615 (.node 29450 (.leaf (1,3,10,7,13)) (.node 29515 (.leaf (2,1,5,9,13)) (.leaf (1,3,9,9,13)))) (.node 29945 (.node 29725 (.leaf (2,1,5,10,13)) (.leaf (1,3,1,11,13))) (.node 29965 (.leaf (2,1,5,12,13)) (.leaf (1,3,6,12,13))))) (.node 31565 (.node 30800 (.leaf (1,3,5,3,14)) (.node 30970 (.leaf (2,1,7,4,14)) (.leaf (1,3,7,5,14)))) (.node 31835 (.node 31595 (.leaf (2,1,3,9,14)) (.leaf (2,1,5,9,14))) (.node 32405 (.leaf (2,1,10,10,14)) (.leaf (2,1,4,1,15)))))))) (.node 36760 (.node 34730 (.node 33710 (.node 33115 (.node 32570 (.leaf (1,3,8,1,15)) (.node 32945 (.leaf (2,1,4,2,15)) (.leaf (2,1,7,4,15)))) (.node 33490 (.node 33125 (.leaf (1,3,7,5,15)) (.leaf (2,1,8,5,15))) (.node 33635 (.leaf (1,3,10,7,15)) (.leaf (2,1,9,8,15))))) (.node 33905 (.node 33740 (.leaf (2,1,3,9,15)) (.node 33805 (.leaf (2,1,5,9,15)) (.leaf (1,3,9,9,15)))) (.node 34235 (.node 33980 (.leaf (2,1,5,10,15)) (.leaf (2,1,10,10,15))) (.node 34550 (.leaf (2,1,5,12,15)) (.leaf (2,1,4,1,16)))))) (.node 35780 (.node 35090 (.node 34885 (.leaf (2,1,5,2,16)) (.node 34900 (.leaf (1,3,4,3,16)) (.leaf (1,3,5,3,16)))) (.node 35270 (.node 35260 (.leaf (2,1,7,4,16)) (.leaf (1,3,7,5,16))) (.node 35510 (.leaf (2,1,8,5,16)) (.leaf (2,1,2,7,16))))) (.node 36050 (.node 35855 (.leaf (2,1,9,8,16)) (.node 35885 (.leaf (2,1,3,9,16)) (.leaf (2,1,5,9,16)))) (.node 36220 (.node 36160 (.leaf (2,1,5,10,16)) (.leaf (1,3,1,11,16))) (.node 36400 (.leaf (1,3,5,11,16)) (.leaf (1,3,6,12,16))))))) (.node 38525 (.node 37780 (.node 37210 (.node 36875 (.leaf (1,3,8,1,17)) (.node 37030 (.leaf (2,1,5,2,17)) (.leaf (1,3,4,3,17)))) (.node 37415 (.node 37405 (.leaf (1,3,5,4,17)) (.leaf (1,3,7,5,17))) (.node 37655 (.leaf (2,1,8,5,17)) (.leaf (2,1,2,7,17))))) (.node 38030 (.node 37925 (.leaf (1,3,10,7,17)) (.node 38000 (.leaf (2,1,9,8,17)) (.leaf (2,1,3,9,17)))) (.node 38195 (.node 38095 (.leaf (2,1,5,9,17)) (.leaf (1,3,9,9,17))) (.node 38365 (.leaf (2,1,5,10,17)) (.leaf (1,3,5,11,17)))))) (.node 39925 (.node 39005 (.node 38840 (.leaf (2,1,5,12,17)) (.node 38905 (.leaf (2,1,4,1,18)) (.leaf (1,3,8,1,18)))) (.node 39355 (.node 39020 (.leaf (2,1,4,2,18)) (.leaf (2,1,5,2,18))) (.node 39800 (.leaf (1,3,5,4,18)) (.leaf (2,1,2,7,18))))) (.node 40240 (.node 40070 (.leaf (1,3,10,7,18)) (.node 40175 (.leaf (2,1,9,8,18)) (.leaf (2,1,5,9,18)))) (.node 40450 (.node 40340 (.leaf (1,3,9,9,18)) (.leaf (2,1,5,10,18))) (.node 40670 (.leaf (1,3,1,11,18)) (.leaf (2,1,5,12,18))))))))))

set_option maxRecDepth 100000 in
private def t9 : Tree :=
  (.node 18910 (.node 11425 (.node 7975 (.node 6040 (.node 3685 (.leaf (2,1,8,8,1)) (.node 3895 (.leaf (1,3,3,9,1)) (.leaf (1,3,6,10,1)))) (.node 7135 (.leaf (1,3,6,10,2)) (.node 7880 (.leaf (1,3,2,4,3)) (.leaf (2,1,8,8,3))))) (.node 9865 (.node 8185 (.leaf (1,3,3,9,3)) (.node 9280 (.leaf (1,3,6,10,3)) (.leaf (1,3,2,4,4)))) (.node 10025 (.leaf (1,3,8,7,4)) (.node 10120 (.leaf (2,1,8,8,4)) (.leaf (1,3,3,9,4)))))) (.node 16300 (.node 12475 (.node 12170 (.leaf (1,3,2,4,5)) (.node 12265 (.leaf (2,1,8,8,5)) (.leaf (1,3,3,9,5)))) (.node 14315 (.leaf (1,3,6,10,5)) (.node 14410 (.leaf (2,1,8,8,6)) (.leaf (1,3,3,9,6))))) (.node 16765 (.node 16460 (.leaf (1,3,8,7,7)) (.node 16555 (.leaf (2,1,8,8,7)) (.leaf (1,3,3,9,7)))) (.node 18605 (.node 18445 (.leaf (1,3,6,10,7)) (.leaf (1,3,8,7,8))) (.node 18700 (.leaf (2,1,8,8,8)) (.leaf (1,3,3,9,8))))))) (.node 31315 (.node 26440 (.node 23200 (.node 22150 (.leaf (1,3,6,10,8)) (.node 22735 (.leaf (1,3,2,4,10)) (.leaf (1,3,8,7,10)))) (.node 24295 (.leaf (1,3,6,10,10)) (.node 25345 (.leaf (1,3,2,4,11)) (.leaf (1,3,6,10,11))))) (.node 27280 (.node 27025 (.leaf (1,3,2,4,12)) (.node 27185 (.leaf (1,3,8,7,12)) (.leaf (2,1,8,8,12)))) (.node 27490 (.leaf (1,3,3,9,12)) (.node 30730 (.leaf (1,3,6,10,12)) (.leaf (1,3,2,4,14)))))) (.node 37750 (.node 35765 (.node 33460 (.leaf (1,3,8,7,14)) (.node 35605 (.leaf (1,3,8,7,15)) (.leaf (1,3,8,7,16)))) (.node 35860 (.leaf (2,1,8,8,16)) (.node 37165 (.leaf (1,3,3,9,16)) (.leaf (1,3,2,4,17))))) (.node 38215 (.node 37910 (.leaf (1,3,8,7,17)) (.node 38005 (.leaf (2,1,8,8,17)) (.leaf (1,3,3,9,17)))) (.node 40055 (.node 39895 (.leaf (1,3,6,10,17)) (.leaf (1,3,8,7,18))) (.node 40150 (.leaf (2,1,8,8,18)) (.leaf (1,3,3,9,18))))))))

set_option maxRecDepth 100000 in
private def t10 : Tree :=
  (.node 22094 (.node 11159 (.node 4934 (.node 3434 (.node 2579 (.leaf (2,4,4,1,1)) (.leaf (2,4,6,2,1))) (.node 4724 (.leaf (2,4,8,7,1)) (.leaf (2,4,6,2,2)))) (.node 6674 (.node 5579 (.leaf (2,4,9,3,2)) (.leaf (2,4,8,7,2))) (.node 6869 (.leaf (2,4,4,1,3)) (.node 7079 (.leaf (2,4,6,2,3)) (.leaf (2,4,9,3,3)))))) (.node 15659 (.node 13109 (.node 12014 (.leaf (2,4,6,2,5)) (.leaf (2,4,8,7,5))) (.node 13304 (.leaf (2,4,4,1,6)) (.node 15254 (.leaf (2,4,6,2,6)) (.leaf (2,4,4,1,7))))) (.node 18449 (.node 16304 (.leaf (2,4,9,3,7)) (.leaf (2,4,8,7,7))) (.node 21689 (.leaf (2,4,8,7,8)) (.node 21884 (.leaf (2,4,4,1,10)) (.leaf (2,4,6,2,10))))))) (.node 32819 (.node 28529 (.node 24029 (.node 22739 (.leaf (2,4,9,3,10)) (.leaf (2,4,8,7,10))) (.node 26174 (.leaf (2,4,6,2,11)) (.node 27029 (.leaf (2,4,6,2,12)) (.leaf (2,4,8,7,12))))) (.node 30674 (.node 30269 (.leaf (2,4,9,3,13)) (.leaf (2,4,4,1,14))) (.node 31319 (.leaf (2,4,9,3,14)) (.node 32609 (.leaf (2,4,8,7,14)) (.leaf (2,4,6,2,15)))))) (.node 36899 (.node 34559 (.node 33464 (.leaf (2,4,9,3,15)) (.leaf (2,4,8,7,15))) (.node 34964 (.leaf (2,4,4,1,16)) (.node 36704 (.leaf (2,4,9,3,16)) (.leaf (2,4,4,1,17))))) (.node 39044 (.node 38849 (.leaf (2,4,6,2,17)) (.leaf (2,4,4,1,18))) (.node 39254 (.leaf (2,4,6,2,18)) (.node 39899 (.leaf (2,4,9,3,18)) (.leaf (2,4,8,7,18))))))))

set_option maxRecDepth 100000 in
private def t11 : Tree :=
  (.node 18760 (.node 8845 (.node 8215 (.leaf (1,3,5,4,3)) (.leaf (1,3,8,10,3))) (.node 10985 (.leaf (1,3,6,1,4)) (.node 18500 (.leaf (2,1,6,1,5)) (.leaf (2,1,1,8,8))))) (.node 22165 (.node 19220 (.leaf (1,3,7,9,8)) (.node 21730 (.leaf (2,1,5,12,8)) (.leaf (1,3,7,1,10)))) (.node 31595 (.leaf (1,3,3,4,10)) (.node 39850 (.leaf (2,1,5,9,14)) (.leaf (1,3,5,7,18))))))

set_option maxRecDepth 100000 in
private def t12 : Tree :=
  (.node 15614 (.node 15269 (.leaf (2,4,8,1,3)) (.leaf (2,4,5,1,7))) (.node 26159 (.leaf (2,4,6,3,7)) (.node 33374 (.leaf (2,4,5,2,12)) (.leaf (2,4,2,7,15)))))

set_option maxRecDepth 100000 in
private def t13 : Tree :=
  (.node 29675 (.node 24950 (.leaf (1,3,7,7,5)) (.leaf (2,1,2,8,11))) (.node 35045 (.leaf (2,1,9,10,13)) (.leaf (2,1,4,4,16))))

set_option maxRecDepth 100000 in
private def t14 : Tree :=
  (.node 17900 (.node 10975 (.node 5135 (.node 2990 (.leaf (1,3,5,1,1)) (.node 4540 (.leaf (2,1,1,5,1)) (.leaf (1,3,5,1,2)))) (.node 8830 (.node 6685 (.leaf (2,1,1,5,2)) (.leaf (1,3,5,1,3))) (.node 9320 (.leaf (1,3,5,1,4)) (.leaf (2,1,5,4,4))))) (.node 13610 (.node 11570 (.node 11465 (.leaf (1,3,5,1,5)) (.leaf (2,1,5,4,5))) (.node 13120 (.leaf (2,1,1,5,5)) (.leaf (1,3,5,1,6)))) (.node 15755 (.node 13715 (.leaf (2,1,5,4,6)) (.leaf (2,1,1,5,6))) (.node 15860 (.leaf (2,1,5,4,7)) (.leaf (2,1,1,5,7)))))) (.node 30770 (.node 23845 (.node 18005 (.leaf (2,1,5,4,8)) (.node 22295 (.leaf (2,1,1,5,8)) (.leaf (2,1,1,5,10)))) (.node 26480 (.node 24440 (.leaf (1,3,5,1,11)) (.leaf (2,1,1,5,11))) (.node 30280 (.leaf (2,1,5,4,12)) (.leaf (1,3,5,1,14))))) (.node 35165 (.node 32425 (.node 30875 (.leaf (2,1,5,4,14)) (.leaf (2,1,1,5,14))) (.node 34570 (.leaf (1,3,5,1,15)) (.leaf (1,3,5,1,16)))) (.node 38860 (.node 37205 (.leaf (2,1,1,5,16)) (.leaf (2,1,5,4,17))) (.node 39350 (.leaf (1,3,5,1,18)) (.leaf (2,1,5,4,18)))))))

set_option maxRecDepth 100000 in
private def t15 : Tree :=
  (.node 21835 (.node 11110 (.node 8965 (.leaf (1,3,3,2,1)) (.leaf (1,3,3,2,4))) (.node 13255 (.leaf (1,3,3,2,5)) (.node 15400 (.leaf (1,3,3,2,6)) (.leaf (1,3,3,2,7))))) (.node 28270 (.node 26125 (.leaf (1,3,3,2,10)) (.leaf (1,3,3,2,12))) (.node 32560 (.leaf (1,3,3,2,13)) (.node 36850 (.leaf (1,3,3,2,15)) (.leaf (1,3,3,2,17))))))

set_option maxRecDepth 100000 in
private def t16 : Tree :=
  (.node 16330 (.node 11915 (.node 5240 (.node 3985 (.leaf (2,1,5,9,1)) (.leaf (1,3,1,11,1))) (.node 8975 (.leaf (2,1,8,5,2)) (.leaf (2,1,4,2,4)))) (.node 12785 (.node 12355 (.leaf (2,1,2,7,5)) (.leaf (1,3,9,9,5))) (.node 13165 (.leaf (2,1,5,12,5)) (.leaf (1,3,8,1,6))))) (.node 27200 (.node 25130 (.node 23825 (.leaf (1,3,10,7,7)) (.leaf (2,1,4,1,11))) (.node 26680 (.leaf (2,1,3,9,11)) (.leaf (1,3,7,5,12)))) (.node 35065 (.node 32740 (.leaf (2,1,9,8,12)) (.leaf (1,3,4,3,15))) (.node 39380 (.leaf (1,3,5,4,16)) (.leaf (2,1,7,4,18))))))

set_option maxRecDepth 100000 in
private def t17 : Tree :=
  (.leaf (1,3,8,7,1))

set_option maxRecDepth 100000 in
private def t18 : Tree :=
  (.node 22190 (.leaf (1,3,5,1,7)) (.node 26585 (.leaf (2,1,5,4,10)) (.leaf (2,1,1,5,12))))

set_option maxRecDepth 100000 in
private def t19 : Tree :=
  (.leaf (1,3,3,2,14))

set_option maxRecDepth 100000 in
private def t20 : Tree :=
  (.node 22355 (.node 11260 (.node 6670 (.node 4615 (.node 3595 (.node 2935 (.node 2635 (.node 2410 (.leaf (1,3,4,1,1)) (.leaf (1,3,6,1,1))) (.node 2680 (.leaf (1,3,10,2,1)) (.node 2695 (.leaf (1,3,2,3,1)) (.leaf (1,3,3,3,1))))) (.node 3085 (.node 2965 (.leaf (1,3,8,4,1)) (.node 3035 (.leaf (1,3,10,4,1)) (.leaf (2,1,4,5,1)))) (.node 3385 (.leaf (1,3,7,5,1)) (.node 3505 (.leaf (1,3,5,7,1)) (.leaf (1,3,2,8,1)))))) (.node 3925 (.node 3820 (.node 3695 (.leaf (1,3,8,8,1)) (.node 3745 (.leaf (2,1,4,9,1)) (.leaf (1,3,7,9,1)))) (.node 3865 (.leaf (1,3,1,10,1)) (.node 3910 (.leaf (1,3,4,10,1)) (.leaf (1,3,7,10,1))))) (.node 4510 (.node 4105 (.leaf (1,3,8,10,1)) (.node 4180 (.leaf (1,3,9,11,1)) (.leaf (1,3,3,12,1)))) (.node 4525 (.leaf (1,3,3,1,2)) (.node 4555 (.leaf (1,3,4,1,2)) (.leaf (1,3,6,1,2))))))) (.node 5605 (.node 5005 (.node 4780 (.node 4745 (.leaf (1,3,10,1,2)) (.leaf (2,1,8,2,2))) (.node 4865 (.leaf (1,3,10,2,2)) (.node 4975 (.leaf (2,1,5,3,2)) (.leaf (1,3,1,4,2))))) (.node 5180 (.node 5080 (.leaf (1,3,3,4,2)) (.node 5110 (.leaf (1,3,8,4,2)) (.leaf (1,3,10,4,2)))) (.node 5230 (.leaf (2,1,4,5,2)) (.node 5545 (.leaf (1,3,7,5,2)) (.leaf (1,3,6,7,2)))))) (.node 5935 (.node 5840 (.node 5650 (.leaf (1,3,10,7,2)) (.node 5815 (.leaf (1,3,2,8,2)) (.leaf (1,3,2,9,2)))) (.node 5845 (.leaf (2,1,4,9,2)) (.node 5890 (.leaf (1,3,4,9,2)) (.leaf (1,3,7,9,2))))) (.node 6250 (.node 5965 (.leaf (1,3,10,9,2)) (.node 6070 (.leaf (1,3,1,10,2)) (.leaf (1,3,8,10,2)))) (.node 6295 (.leaf (1,3,9,11,2)) (.node 6355 (.leaf (1,3,1,12,2)) (.leaf (1,3,5,12,2)))))))) (.node 8845 (.node 7960 (.node 6985 (.node 6760 (.node 6700 (.leaf (1,3,4,1,3)) (.leaf (1,3,6,1,3))) (.node 6890 (.leaf (1,3,10,1,3)) (.node 6970 (.leaf (2,1,8,2,3)) (.leaf (1,3,2,3,3))))) (.node 7340 (.node 7010 (.leaf (1,3,3,3,3)) (.node 7150 (.leaf (2,1,5,3,3)) (.leaf (1,3,3,4,3)))) (.node 7690 (.leaf (2,1,5,5,3)) (.node 7780 (.leaf (1,3,6,7,3)) (.leaf (1,3,1,8,3)))))) (.node 8215 (.node 8125 (.node 8080 (.leaf (1,3,2,9,3)) (.node 8110 (.leaf (1,3,10,9,3)) (.leaf (1,3,1,10,3)))) (.node 8155 (.leaf (1,3,2,10,3)) (.node 8200 (.leaf (1,3,4,10,3)) (.leaf (1,3,7,10,3))))) (.node 8470 (.node 8395 (.leaf (1,3,8,10,3)) (.node 8440 (.leaf (1,3,9,11,3)) (.leaf (1,3,1,12,3)))) (.node 8500 (.leaf (1,3,3,12,3)) (.node 8800 (.leaf (1,3,5,12,3)) (.leaf (1,3,3,1,4))))))) (.node 10030 (.node 9470 (.node 9265 (.node 8905 (.leaf (1,3,6,1,4)) (.node 9070 (.leaf (1,3,10,1,4)) (.leaf (1,3,10,2,4)))) (.node 9295 (.leaf (1,3,1,4,4)) (.node 9400 (.leaf (1,3,3,4,4)) (.leaf (1,3,10,4,4))))) (.node 9520 (.node 9485 (.leaf (2,1,4,5,4)) (.node 9505 (.leaf (2,1,5,5,4)) (.leaf (1,3,6,5,4)))) (.node 9820 (.leaf (1,3,7,5,4)) (.node 9940 (.leaf (1,3,5,7,4)) (.leaf (1,3,2,8,4)))))) (.node 10540 (.node 10180 (.node 10105 (.leaf (1,3,8,8,4)) (.node 10135 (.leaf (1,3,2,9,4)) (.leaf (1,3,4,9,4)))) (.node 10225 (.leaf (1,3,7,9,4)) (.node 10345 (.leaf (1,3,10,9,4)) (.leaf (1,3,7,10,4))))) (.node 10990 (.node 10585 (.leaf (1,3,9,11,4)) (.node 10645 (.leaf (1,3,1,12,4)) (.leaf (1,3,5,12,4)))) (.node 11050 (.leaf (1,3,6,1,5)) (.node 11180 (.leaf (1,3,10,1,5)) (.leaf (2,1,8,2,5))))))))) (.node 15505 (.node 13420 (.node 12070 (.node 11615 (.node 11300 (.node 11275 (.leaf (1,3,2,3,5)) (.leaf (1,3,3,3,5))) (.node 11440 (.leaf (2,1,5,3,5)) (.node 11515 (.leaf (1,3,3,4,5)) (.leaf (1,3,8,4,5))))) (.node 11965 (.node 11650 (.leaf (2,1,4,5,5)) (.node 11665 (.leaf (1,3,6,5,5)) (.leaf (1,3,7,5,5)))) (.node 11980 (.leaf (1,3,5,7,5)) (.node 12040 (.leaf (1,3,6,7,5)) (.leaf (1,3,10,7,5)))))) (.node 12490 (.node 12370 (.node 12175 (.leaf (1,3,1,8,5)) (.node 12275 (.leaf (1,3,8,8,5)) (.leaf (2,1,4,9,5)))) (.node 12415 (.leaf (1,3,10,9,5)) (.node 12445 (.leaf (1,3,2,10,5)) (.leaf (1,3,4,10,5))))) (.node 12730 (.node 12505 (.leaf (1,3,7,10,5)) (.node 12685 (.leaf (1,3,8,10,5)) (.leaf (1,3,9,11,5)))) (.node 12790 (.leaf (1,3,1,12,5)) (.node 13135 (.leaf (1,3,5,12,5)) (.leaf (1,3,6,1,6))))))) (.node 14395 (.node 13775 (.node 13660 (.node 13585 (.leaf (1,3,3,3,6)) (.leaf (1,3,3,4,6))) (.node 13690 (.leaf (1,3,8,4,6)) (.node 13760 (.leaf (1,3,10,4,6)) (.leaf (2,1,4,5,6))))) (.node 14125 (.node 13795 (.leaf (2,1,5,5,6)) (.node 14110 (.leaf (1,3,6,5,6)) (.leaf (1,3,5,7,6)))) (.node 14185 (.leaf (1,3,6,7,6)) (.node 14230 (.leaf (1,3,10,7,6)) (.leaf (1,3,2,8,6)))))) (.node 14635 (.node 14470 (.node 14420 (.leaf (1,3,2,9,6)) (.node 14425 (.leaf (2,1,4,9,6)) (.leaf (1,3,4,9,6)))) (.node 14545 (.leaf (1,3,7,9,6)) (.node 14590 (.leaf (1,3,1,10,6)) (.leaf (1,3,4,10,6))))) (.node 14935 (.node 14650 (.leaf (1,3,7,10,6)) (.node 14830 (.leaf (1,3,8,10,6)) (.leaf (1,3,9,11,6)))) (.node 15340 (.leaf (1,3,5,12,6)) (.node 15470 (.leaf (1,3,10,1,7)) (.leaf (2,1,8,2,7)))))))) (.node 17650 (.node 16465 (.node 15920 (.node 15590 (.node 15550 (.leaf (1,3,10,2,7)) (.leaf (1,3,2,3,7))) (.node 15730 (.leaf (2,1,5,3,7)) (.node 15805 (.leaf (1,3,3,4,7)) (.leaf (1,3,8,4,7))))) (.node 16270 (.node 15940 (.leaf (2,1,5,5,7)) (.node 15955 (.leaf (1,3,6,5,7)) (.leaf (1,3,7,5,7)))) (.node 16360 (.leaf (1,3,6,7,7)) (.node 16375 (.leaf (1,3,1,8,7)) (.leaf (1,3,2,8,7)))))) (.node 17020 (.node 16735 (.node 16600 (.leaf (1,3,8,8,7)) (.node 16705 (.leaf (1,3,6,9,7)) (.leaf (1,3,2,10,7)))) (.node 16795 (.leaf (1,3,4,10,7)) (.node 16975 (.leaf (1,3,8,10,7)) (.leaf (1,3,9,11,7))))) (.node 17395 (.node 17080 (.leaf (1,3,1,12,7)) (.node 17380 (.leaf (1,3,5,12,7)) (.leaf (1,3,3,1,8)))) (.node 17425 (.leaf (1,3,4,1,8)) (.node 17615 (.leaf (1,3,6,1,8)) (.leaf (2,1,8,2,8))))))) (.node 18745 (.node 18050 (.node 17845 (.node 17710 (.leaf (1,3,10,2,8)) (.node 17735 (.leaf (1,3,3,3,8)) (.leaf (2,1,5,3,8)))) (.node 17875 (.leaf (1,3,1,4,8)) (.node 17980 (.leaf (1,3,3,4,8)) (.leaf (1,3,10,4,8))))) (.node 18520 (.node 18065 (.leaf (2,1,4,5,8)) (.node 18415 (.leaf (2,1,5,5,8)) (.leaf (1,3,6,7,8)))) (.node 18710 (.leaf (1,3,2,8,8)) (.node 18715 (.leaf (2,1,4,9,8)) (.leaf (1,3,4,9,8)))))) (.node 21715 (.node 18835 (.node 18760 (.leaf (1,3,6,9,8)) (.node 18805 (.leaf (1,3,7,9,8)) (.leaf (1,3,10,9,8)))) (.node 18940 (.leaf (1,3,1,10,8)) (.node 19120 (.leaf (1,3,8,10,8)) (.leaf (1,3,9,11,8))))) (.node 22135 (.node 21905 (.leaf (1,3,6,1,10)) (.node 22025 (.leaf (2,1,8,2,10)) (.leaf (2,1,5,3,10)))) (.node 22165 (.leaf (1,3,1,4,10)) (.node 22240 (.leaf (1,3,3,4,10)) (.leaf (1,3,8,4,10)))))))))) (.node 31810 (.node 27100 (.node 24520 (.node 23485 (.node 22765 (.node 22390 (.node 22375 (.leaf (2,1,5,5,10)) (.leaf (1,3,6,5,10))) (.node 22690 (.leaf (1,3,7,5,10)) (.node 22705 (.leaf (1,3,5,7,10)) (.leaf (1,3,6,7,10))))) (.node 23170 (.node 22975 (.leaf (1,3,10,7,10)) (.node 23000 (.leaf (1,3,2,9,10)) (.leaf (2,1,4,9,10)))) (.node 23410 (.leaf (1,3,4,10,10)) (.node 23455 (.leaf (1,3,9,11,10)) (.leaf (1,3,1,12,10)))))) (.node 24280 (.node 23860 (.node 23515 (.leaf (1,3,3,12,10)) (.node 23815 (.leaf (1,3,5,12,10)) (.leaf (1,3,3,1,11)))) (.node 23920 (.leaf (1,3,6,1,11)) (.node 24145 (.leaf (1,3,10,1,11)) (.leaf (1,3,3,3,11))))) (.node 24415 (.node 24310 (.leaf (1,3,1,4,11)) (.node 24385 (.leaf (1,3,3,4,11)) (.leaf (1,3,8,4,11)))) (.node 24485 (.leaf (1,3,10,4,11)) (.node 24500 (.leaf (2,1,4,5,11)) (.leaf (2,1,5,5,11))))))) (.node 25270 (.node 24955 (.node 24835 (.node 24535 (.leaf (1,3,6,5,11)) (.leaf (1,3,7,5,11))) (.node 24850 (.leaf (1,3,5,7,11)) (.node 24910 (.leaf (1,3,6,7,11)) (.leaf (1,3,10,7,11))))) (.node 25150 (.node 25045 (.leaf (1,3,2,8,11)) (.node 25120 (.leaf (1,3,8,8,11)) (.leaf (1,3,2,9,11)))) (.node 25180 (.leaf (1,3,4,9,11)) (.node 25195 (.leaf (1,3,6,9,11)) (.leaf (1,3,7,9,11)))))) (.node 26065 (.node 25630 (.node 25315 (.leaf (1,3,1,10,11)) (.node 25555 (.leaf (1,3,4,10,11)) (.leaf (1,3,9,11,11)))) (.node 25960 (.leaf (1,3,3,12,11)) (.node 26005 (.leaf (1,3,3,1,12)) (.leaf (1,3,6,1,12))))) (.node 26455 (.node 26290 (.leaf (1,3,10,1,12)) (.node 26425 (.leaf (1,3,3,3,12)) (.leaf (1,3,1,4,12)))) (.node 26680 (.leaf (1,3,3,4,12)) (.node 27085 (.leaf (1,3,7,5,12)) (.leaf (1,3,1,8,12)))))))) (.node 30295 (.node 27805 (.node 27385 (.node 27265 (.node 27190 (.leaf (1,3,2,8,12)) (.leaf (1,3,8,8,12))) (.node 27290 (.leaf (1,3,2,9,12)) (.node 27325 (.leaf (2,1,4,9,12)) (.leaf (1,3,6,9,12))))) (.node 27700 (.node 27430 (.leaf (1,3,10,9,12)) (.node 27505 (.leaf (1,3,2,10,12)) (.leaf (1,3,7,10,12)))) (.node 27745 (.leaf (1,3,9,11,12)) (.node 27775 (.leaf (1,3,1,12,12)) (.leaf (1,3,3,12,12)))))) (.node 29435 (.node 28570 (.node 28375 (.leaf (1,3,5,12,12)) (.node 28420 (.leaf (1,3,10,2,13)) (.leaf (1,3,2,3,13)))) (.node 28790 (.leaf (1,3,1,4,13)) (.node 29125 (.leaf (2,1,5,5,13)) (.leaf (1,3,5,7,13))))) (.node 29845 (.node 29470 (.leaf (2,1,4,9,13)) (.node 29575 (.leaf (1,3,6,9,13)) (.leaf (1,3,2,10,13)))) (.node 30250 (.leaf (1,3,9,11,13)) (.node 30265 (.leaf (1,3,3,1,14)) (.leaf (1,3,4,1,14))))))) (.node 31285 (.node 30605 (.node 30520 (.node 30355 (.leaf (1,3,6,1,14)) (.node 30485 (.leaf (1,3,10,1,14)) (.leaf (2,1,8,2,14)))) (.node 30565 (.leaf (1,3,10,2,14)) (.node 30580 (.leaf (1,3,2,3,14)) (.leaf (1,3,3,3,14))))) (.node 30920 (.node 30715 (.leaf (2,1,5,3,14)) (.node 30745 (.leaf (1,3,1,4,14)) (.leaf (1,3,3,4,14)))) (.node 30955 (.leaf (2,1,4,5,14)) (.node 31270 (.leaf (1,3,6,5,14)) (.leaf (1,3,5,7,14)))))) (.node 31585 (.node 31390 (.node 31345 (.leaf (1,3,6,7,14)) (.node 31375 (.leaf (1,3,10,7,14)) (.leaf (1,3,1,8,14)))) (.node 31480 (.leaf (1,3,2,8,14)) (.node 31555 (.leaf (1,3,8,8,14)) (.leaf (1,3,2,9,14))))) (.node 31705 (.node 31630 (.leaf (1,3,4,9,14)) (.node 31675 (.leaf (1,3,7,9,14)) (.leaf (1,3,10,9,14)))) (.node 31720 (.leaf (1,3,1,10,14)) (.node 31795 (.leaf (1,3,2,10,14)) (.leaf (1,3,7,10,14))))))))) (.node 37150 (.node 35225 (.node 33775 (.node 32890 (.node 32065 (.node 31990 (.leaf (1,3,8,10,14)) (.leaf (1,3,9,11,14))) (.node 32630 (.leaf (1,3,3,12,14)) (.node 32750 (.leaf (2,1,8,2,15)) (.leaf (2,1,5,3,15))))) (.node 33520 (.node 33065 (.leaf (1,3,3,4,15)) (.node 33415 (.leaf (2,1,4,5,15)) (.leaf (1,3,5,7,15)))) (.node 33725 (.leaf (1,3,1,8,15)) (.node 33760 (.leaf (2,1,4,9,15)) (.leaf (1,3,6,9,15)))))) (.node 34585 (.node 34135 (.node 33865 (.leaf (1,3,7,9,15)) (.node 33895 (.leaf (1,3,2,10,15)) (.leaf (1,3,4,10,15)))) (.node 34210 (.leaf (1,3,9,11,15)) (.node 34240 (.leaf (1,3,3,12,15)) (.leaf (1,3,5,12,15))))) (.node 34855 (.node 34645 (.leaf (1,3,6,1,16)) (.node 34810 (.leaf (1,3,10,1,16)) (.leaf (1,3,10,2,16)))) (.node 35005 (.leaf (1,3,2,3,16)) (.node 35210 (.leaf (1,3,1,4,16)) (.leaf (2,1,4,5,16))))))) (.node 36325 (.node 35920 (.node 35260 (.node 35245 (.leaf (2,1,5,5,16)) (.leaf (1,3,6,5,16))) (.node 35665 (.leaf (1,3,7,5,16)) (.node 35905 (.leaf (1,3,1,8,16)) (.leaf (1,3,6,9,16))))) (.node 36085 (.node 35965 (.leaf (1,3,7,9,16)) (.node 36010 (.leaf (1,3,10,9,16)) (.leaf (1,3,2,10,16)))) (.node 36100 (.leaf (1,3,7,10,16)) (.node 36280 (.leaf (1,3,8,10,16)) (.leaf (1,3,9,11,16)))))) (.node 36790 (.node 36685 (.node 36355 (.leaf (1,3,1,12,16)) (.node 36385 (.leaf (1,3,3,12,16)) (.leaf (1,3,5,12,16)))) (.node 36700 (.leaf (1,3,3,1,17)) (.node 36730 (.leaf (1,3,4,1,17)) (.leaf (1,3,6,1,17))))) (.node 37000 (.node 36920 (.leaf (1,3,10,1,17)) (.node 36955 (.leaf (2,1,8,2,17)) (.leaf (1,3,10,2,17)))) (.node 37015 (.leaf (1,3,2,3,17)) (.node 37040 (.leaf (1,3,3,3,17)) (.leaf (2,1,5,3,17)))))))) (.node 39065 (.node 38065 (.node 37405 (.node 37255 (.node 37180 (.leaf (1,3,1,4,17)) (.leaf (1,3,3,4,17))) (.node 37285 (.leaf (1,3,8,4,17)) (.node 37370 (.leaf (1,3,10,4,17)) (.leaf (2,1,5,5,17))))) (.node 37915 (.node 37705 (.leaf (1,3,7,5,17)) (.node 37720 (.leaf (1,3,5,7,17)) (.leaf (1,3,6,7,17)))) (.node 37990 (.leaf (1,3,8,8,17)) (.node 38050 (.leaf (1,3,2,9,17)) (.leaf (1,3,6,9,17)))))) (.node 38425 (.node 38185 (.node 38110 (.leaf (1,3,7,9,17)) (.node 38155 (.leaf (1,3,10,9,17)) (.leaf (1,3,2,10,17)))) (.node 38230 (.leaf (1,3,4,10,17)) (.node 38245 (.leaf (1,3,7,10,17)) (.leaf (1,3,8,10,17))))) (.node 38830 (.node 38470 (.leaf (1,3,9,11,17)) (.node 38530 (.leaf (1,3,1,12,17)) (.leaf (1,3,5,12,17)))) (.node 38845 (.leaf (1,3,3,1,18)) (.node 38875 (.leaf (1,3,4,1,18)) (.leaf (1,3,6,1,18))))))) (.node 39850 (.node 39325 (.node 39160 (.node 39100 (.leaf (2,1,8,2,18)) (.node 39145 (.leaf (1,3,10,2,18)) (.leaf (1,3,2,3,18)))) (.node 39185 (.leaf (1,3,3,3,18)) (.node 39295 (.leaf (2,1,5,3,18)) (.leaf (1,3,1,4,18))))) (.node 39500 (.node 39400 (.leaf (1,3,3,4,18)) (.node 39430 (.leaf (1,3,8,4,18)) (.leaf (1,3,10,4,18)))) (.node 39515 (.leaf (2,1,4,5,18)) (.node 39535 (.leaf (2,1,5,5,18)) (.leaf (1,3,6,5,18)))))) (.node 40210 (.node 40060 (.node 39925 (.leaf (1,3,5,7,18)) (.node 39955 (.leaf (1,3,10,7,18)) (.leaf (1,3,1,8,18)))) (.node 40160 (.leaf (1,3,8,8,18)) (.node 40165 (.leaf (2,1,4,9,18)) (.leaf (1,3,4,9,18))))) (.node 40330 (.node 40285 (.leaf (1,3,7,9,18)) (.node 40300 (.leaf (1,3,1,10,18)) (.leaf (1,3,2,10,18)))) (.node 40570 (.leaf (1,3,4,10,18)) (.node 40615 (.leaf (1,3,9,11,18)) (.leaf (1,3,1,12,18)))))))))))

set_option maxRecDepth 100000 in
private def t21 : Tree :=
  (.node 24044 (.node 13169 (.node 6719 (.node 4574 (.node 3374 (.node 2759 (.node 2564 (.node 2444 (.leaf (2,4,3,1,1)) (.leaf (2,4,8,1,1))) (.node 2684 (.leaf (2,4,5,2,1)) (.leaf (2,4,2,3,1)))) (.node 3329 (.node 2909 (.leaf (2,4,7,3,1)) (.leaf (2,4,6,4,1))) (.node 3344 (.leaf (2,4,1,7,1)) (.node 3359 (.leaf (2,4,2,7,1)) (.leaf (2,4,3,7,1)))))) (.node 3944 (.node 3689 (.node 3554 (.leaf (2,4,4,7,1)) (.leaf (2,4,5,8,1))) (.node 3839 (.leaf (2,4,3,9,1)) (.leaf (2,4,2,10,1)))) (.node 4064 (.node 4034 (.leaf (2,4,9,10,1)) (.leaf (2,4,4,11,1))) (.node 4289 (.leaf (2,4,6,11,1)) (.node 4559 (.leaf (2,4,10,12,1)) (.leaf (2,4,6,1,2))))))) (.node 5189 (.node 4814 (.node 4739 (.node 4589 (.leaf (2,4,7,1,2)) (.leaf (2,4,8,1,2))) (.node 4769 (.leaf (2,4,7,2,2)) (.leaf (2,4,9,2,2)))) (.node 4889 (.node 4859 (.leaf (2,4,1,3,2)) (.leaf (2,4,4,3,2))) (.node 4979 (.leaf (2,4,6,3,2)) (.node 5054 (.leaf (2,4,1,4,2)) (.leaf (2,4,6,4,2)))))) (.node 6089 (.node 5699 (.node 5594 (.leaf (2,4,4,5,2)) (.leaf (2,4,9,7,2))) (.node 5834 (.leaf (2,4,5,8,2)) (.node 5984 (.leaf (2,4,3,9,2)) (.leaf (2,4,2,10,2))))) (.node 6209 (.node 6179 (.leaf (2,4,9,10,2)) (.leaf (2,4,4,11,2))) (.node 6434 (.leaf (2,4,6,11,2)) (.node 6704 (.leaf (2,4,10,12,2)) (.leaf (2,4,6,1,3)))))))) (.node 9884 (.node 7844 (.node 6884 (.node 6824 (.node 6734 (.leaf (2,4,7,1,3)) (.leaf (2,4,8,1,3))) (.node 6854 (.leaf (2,4,3,2,3)) (.leaf (2,4,5,2,3)))) (.node 6959 (.node 6914 (.leaf (2,4,7,2,3)) (.leaf (2,4,9,2,3))) (.node 7049 (.leaf (2,4,1,3,3)) (.node 7664 (.leaf (2,4,7,3,3)) (.leaf (2,4,4,7,3)))))) (.node 8579 (.node 8129 (.node 7889 (.leaf (2,4,5,8,3)) (.leaf (2,4,8,8,3))) (.node 8234 (.leaf (2,4,2,10,3)) (.leaf (2,4,9,10,3)))) (.node 9149 (.node 8999 (.leaf (2,4,10,12,3)) (.leaf (2,4,5,2,4))) (.node 9344 (.leaf (2,4,4,3,4)) (.node 9479 (.leaf (2,4,6,4,4)) (.leaf (2,4,4,5,4))))))) (.node 11924 (.node 11264 (.node 10724 (.node 10124 (.leaf (2,4,9,7,4)) (.leaf (2,4,3,9,4))) (.node 11009 (.leaf (2,4,10,12,4)) (.leaf (2,4,7,1,5)))) (.node 11324 (.node 11294 (.leaf (2,4,2,3,5)) (.leaf (2,4,4,3,5))) (.node 11414 (.leaf (2,4,6,3,5)) (.node 11624 (.leaf (2,4,1,4,5)) (.leaf (2,4,4,5,5)))))) (.node 12269 (.node 12029 (.node 11939 (.leaf (2,4,2,7,5)) (.leaf (2,4,3,7,5))) (.node 12134 (.leaf (2,4,9,7,5)) (.node 12179 (.leaf (2,4,5,8,5)) (.leaf (2,4,8,8,5))))) (.node 12524 (.node 12419 (.leaf (2,4,3,9,5)) (.leaf (2,4,2,10,5))) (.node 12869 (.leaf (2,4,9,10,5)) (.node 13094 (.leaf (2,4,10,12,5)) (.leaf (2,4,3,1,6))))))))) (.node 17549 (.node 15494 (.node 14054 (.node 13469 (.node 13394 (.node 13259 (.leaf (2,4,8,1,6)) (.leaf (2,4,3,2,6))) (.node 13409 (.leaf (2,4,1,3,6)) (.leaf (2,4,2,3,6)))) (.node 13559 (.node 13484 (.leaf (2,4,6,3,6)) (.leaf (2,4,7,3,6))) (.node 13769 (.leaf (2,4,1,4,6)) (.node 13814 (.leaf (2,4,4,5,6)) (.leaf (2,4,7,5,6)))))) (.node 14324 (.node 14099 (.node 14084 (.leaf (2,4,1,7,6)) (.leaf (2,4,3,7,6))) (.node 14174 (.leaf (2,4,4,7,6)) (.leaf (2,4,9,7,6)))) (.node 14789 (.node 14564 (.leaf (2,4,8,8,6)) (.leaf (2,4,2,10,6))) (.node 15014 (.leaf (2,4,6,11,6)) (.node 15314 (.leaf (2,4,10,12,6)) (.leaf (2,4,8,1,7))))))) (.node 15974 (.node 15614 (.node 15554 (.node 15539 (.leaf (2,4,9,2,7)) (.leaf (2,4,1,3,7))) (.node 15584 (.leaf (2,4,2,3,7)) (.leaf (2,4,4,3,7)))) (.node 15779 (.node 15704 (.leaf (2,4,6,3,7)) (.leaf (2,4,1,4,7))) (.node 15914 (.leaf (2,4,6,4,7)) (.node 15959 (.leaf (2,4,4,5,7)) (.leaf (2,4,7,5,7)))))) (.node 17159 (.node 16244 (.node 16229 (.leaf (2,4,8,5,7)) (.leaf (2,4,3,7,7))) (.node 16424 (.leaf (2,4,4,7,7)) (.node 16469 (.leaf (2,4,5,8,7)) (.leaf (2,4,8,8,7))))) (.node 17429 (.node 17384 (.leaf (2,4,10,12,7)) (.leaf (2,4,3,1,8))) (.node 17444 (.leaf (2,4,6,1,8)) (.node 17459 (.leaf (2,4,7,1,8)) (.leaf (2,4,8,1,8)))))))) (.node 21749 (.node 18104 (.node 17684 (.node 17609 (.node 17579 (.leaf (2,4,3,2,8)) (.leaf (2,4,5,2,8))) (.node 17639 (.leaf (2,4,7,2,8)) (.leaf (2,4,9,2,8)))) (.node 17759 (.node 17699 (.leaf (2,4,1,3,8)) (.leaf (2,4,2,3,8))) (.node 17774 (.leaf (2,4,6,3,8)) (.node 17849 (.leaf (2,4,7,3,8)) (.leaf (2,4,1,4,8)))))) (.node 18569 (.node 18344 (.node 18119 (.leaf (2,4,7,5,8)) (.leaf (2,4,8,5,8))) (.node 18359 (.leaf (2,4,1,7,8)) (.node 18389 (.leaf (2,4,2,7,8)) (.leaf (2,4,4,7,8))))) (.node 19049 (.node 18959 (.leaf (2,4,5,8,8)) (.leaf (2,4,9,10,8))) (.node 19304 (.leaf (2,4,4,11,8)) (.node 21734 (.leaf (2,4,10,12,8)) (.leaf (2,4,7,1,10))))))) (.node 22754 (.node 22139 (.node 21989 (.node 21899 (.leaf (2,4,8,1,10)) (.leaf (2,4,7,2,10))) (.node 22019 (.leaf (2,4,2,3,10)) (.leaf (2,4,4,3,10)))) (.node 22409 (.node 22394 (.leaf (2,4,1,4,10)) (.leaf (2,4,7,5,10))) (.node 22664 (.leaf (2,4,8,5,10)) (.node 22679 (.leaf (2,4,3,7,10)) (.leaf (2,4,4,7,10)))))) (.node 23369 (.node 22904 (.node 22859 (.leaf (2,4,9,7,10)) (.leaf (2,4,5,8,10))) (.node 23144 (.leaf (2,4,8,8,10)) (.node 23339 (.leaf (2,4,2,10,10)) (.leaf (2,4,4,11,10))))) (.node 23879 (.node 23594 (.leaf (2,4,6,11,10)) (.leaf (2,4,10,12,10))) (.node 23894 (.leaf (2,4,7,1,11)) (.node 24014 (.leaf (2,4,8,1,11)) (.leaf (2,4,5,2,11)))))))))) (.node 33134 (.node 29084 (.node 26354 (.node 25739 (.node 24359 (.node 24164 (.node 24119 (.leaf (2,4,7,2,11)) (.leaf (2,4,1,3,11))) (.node 24284 (.leaf (2,4,4,3,11)) (.leaf (2,4,1,4,11)))) (.node 24899 (.node 24794 (.leaf (2,4,6,4,11)) (.leaf (2,4,2,7,11))) (.node 25004 (.leaf (2,4,9,7,11)) (.node 25049 (.leaf (2,4,5,8,11)) (.leaf (2,4,8,8,11)))))) (.node 26129 (.node 26009 (.node 25964 (.leaf (2,4,10,12,11)) (.leaf (2,4,3,1,12))) (.node 26039 (.leaf (2,4,6,1,12)) (.leaf (2,4,8,1,12)))) (.node 26189 (.node 26159 (.leaf (2,4,3,2,12)) (.leaf (2,4,5,2,12))) (.node 26264 (.leaf (2,4,7,2,12)) (.node 26309 (.leaf (2,4,1,3,12)) (.leaf (2,4,4,3,12))))))) (.node 28109 (.node 26939 (.node 26699 (.node 26639 (.leaf (2,4,7,3,12)) (.leaf (2,4,4,5,12))) (.node 26924 (.leaf (2,4,8,5,12)) (.leaf (2,4,1,7,12)))) (.node 27539 (.node 27284 (.leaf (2,4,2,7,12)) (.leaf (2,4,3,9,12))) (.node 27659 (.leaf (2,4,9,10,12)) (.node 27884 (.leaf (2,4,6,11,12)) (.leaf (2,4,10,12,12)))))) (.node 28484 (.node 28184 (.node 28154 (.leaf (2,4,3,1,13)) (.leaf (2,4,6,1,13))) (.node 28274 (.leaf (2,4,8,1,13)) (.node 28364 (.leaf (2,4,3,2,13)) (.leaf (2,4,9,2,13))))) (.node 28649 (.node 28499 (.leaf (2,4,6,3,13)) (.leaf (2,4,7,3,13))) (.node 28829 (.leaf (2,4,6,4,13)) (.node 29069 (.leaf (2,4,7,5,13)) (.leaf (2,4,1,7,13)))))))) (.node 30644 (.node 30314 (.node 29429 (.node 29114 (.node 29099 (.leaf (2,4,2,7,13)) (.leaf (2,4,3,7,13))) (.node 29294 (.leaf (2,4,4,7,13)) (.leaf (2,4,5,8,13)))) (.node 29774 (.node 29579 (.leaf (2,4,3,9,13)) (.leaf (2,4,2,10,13))) (.node 30029 (.leaf (2,4,4,11,13)) (.node 30299 (.leaf (2,4,10,12,13)) (.leaf (2,4,6,1,14)))))) (.node 30509 (.node 30419 (.node 30329 (.leaf (2,4,7,1,14)) (.leaf (2,4,8,1,14))) (.node 30449 (.leaf (2,4,3,2,14)) (.leaf (2,4,5,2,14)))) (.node 30569 (.node 30554 (.leaf (2,4,9,2,14)) (.leaf (2,4,1,3,14))) (.node 30599 (.leaf (2,4,2,3,14)) (.node 30629 (.leaf (2,4,4,3,14)) (.leaf (2,4,6,3,14))))))) (.node 31949 (.node 30989 (.node 30929 (.node 30794 (.leaf (2,4,7,3,14)) (.leaf (2,4,6,4,14))) (.node 30974 (.leaf (2,4,4,5,14)) (.leaf (2,4,7,5,14)))) (.node 31439 (.node 31244 (.leaf (2,4,8,5,14)) (.leaf (2,4,3,7,14))) (.node 31724 (.leaf (2,4,5,8,14)) (.node 31829 (.leaf (2,4,2,10,14)) (.leaf (2,4,9,10,14)))))) (.node 32624 (.node 32399 (.node 32174 (.leaf (2,4,6,11,14)) (.leaf (2,4,10,12,14))) (.node 32459 (.leaf (2,4,3,1,15)) (.node 32474 (.leaf (2,4,7,1,15)) (.leaf (2,4,8,1,15))))) (.node 32774 (.node 32654 (.leaf (2,4,7,2,15)) (.leaf (2,4,9,2,15))) (.node 32864 (.leaf (2,4,6,3,15)) (.node 32939 (.leaf (2,4,1,4,15)) (.leaf (2,4,6,4,15))))))))) (.node 37079 (.node 35264 (.node 34589 (.node 33479 (.node 33374 (.node 33359 (.leaf (2,4,8,5,15)) (.leaf (2,4,1,7,15))) (.node 33389 (.leaf (2,4,2,7,15)) (.leaf (2,4,3,7,15)))) (.node 34064 (.node 33719 (.leaf (2,4,9,7,15)) (.leaf (2,4,3,9,15))) (.node 34319 (.leaf (2,4,4,11,15)) (.node 34544 (.leaf (2,4,10,12,15)) (.leaf (2,4,3,1,16)))))) (.node 34739 (.node 34619 (.node 34604 (.leaf (2,4,6,1,16)) (.leaf (2,4,7,1,16))) (.node 34709 (.leaf (2,4,8,1,16)) (.leaf (2,4,3,2,16)))) (.node 34799 (.node 34769 (.leaf (2,4,5,2,16)) (.leaf (2,4,7,2,16))) (.node 34844 (.leaf (2,4,9,2,16)) (.node 35084 (.leaf (2,4,1,3,16)) (.leaf (2,4,6,4,16))))))) (.node 36209 (.node 35549 (.node 35504 (.node 35279 (.leaf (2,4,7,5,16)) (.leaf (2,4,8,5,16))) (.node 35519 (.leaf (2,4,1,7,16)) (.leaf (2,4,2,7,16)))) (.node 35774 (.node 35624 (.leaf (2,4,4,7,16)) (.leaf (2,4,9,7,16))) (.node 36014 (.leaf (2,4,8,8,16)) (.node 36119 (.leaf (2,4,2,10,16)) (.leaf (2,4,9,10,16)))))) (.node 36884 (.node 36464 (.node 36239 (.leaf (2,4,4,11,16)) (.leaf (2,4,6,11,16))) (.node 36764 (.leaf (2,4,10,12,16)) (.node 36854 (.leaf (2,4,8,1,17)) (.leaf (2,4,3,2,17))))) (.node 37004 (.node 36944 (.leaf (2,4,5,2,17)) (.leaf (2,4,9,2,17))) (.node 37034 (.leaf (2,4,2,3,17)) (.node 37064 (.leaf (2,4,4,3,17)) (.leaf (2,4,6,3,17)))))))) (.node 39059 (.node 38009 (.node 37649 (.node 37409 (.node 37364 (.leaf (2,4,7,3,17)) (.leaf (2,4,4,5,17))) (.node 37424 (.leaf (2,4,7,5,17)) (.leaf (2,4,8,5,17)))) (.node 37679 (.node 37664 (.leaf (2,4,1,7,17)) (.leaf (2,4,2,7,17))) (.node 37694 (.leaf (2,4,3,7,17)) (.node 37919 (.leaf (2,4,4,7,17)) (.leaf (2,4,8,8,17)))))) (.node 38834 (.node 38354 (.node 38264 (.leaf (2,4,3,9,17)) (.leaf (2,4,9,10,17))) (.node 38384 (.leaf (2,4,4,11,17)) (.node 38609 (.leaf (2,4,6,11,17)) (.leaf (2,4,10,12,17))))) (.node 38894 (.node 38879 (.leaf (2,4,3,1,18)) (.leaf (2,4,6,1,18))) (.node 38909 (.leaf (2,4,7,1,18)) (.node 39029 (.leaf (2,4,8,1,18)) (.leaf (2,4,5,2,18))))))) (.node 39569 (.node 39179 (.node 39134 (.node 39089 (.leaf (2,4,7,2,18)) (.leaf (2,4,9,2,18))) (.node 39149 (.leaf (2,4,1,3,18)) (.leaf (2,4,2,3,18)))) (.node 39224 (.node 39209 (.leaf (2,4,4,3,18)) (.leaf (2,4,6,3,18))) (.node 39299 (.leaf (2,4,7,3,18)) (.node 39509 (.leaf (2,4,1,4,18)) (.leaf (2,4,4,5,18)))))) (.node 40019 (.node 39824 (.node 39809 (.leaf (2,4,8,5,18)) (.leaf (2,4,2,7,18))) (.node 39839 (.leaf (2,4,3,7,18)) (.node 39914 (.leaf (2,4,4,7,18)) (.leaf (2,4,9,7,18))))) (.node 40304 (.node 40154 (.leaf (2,4,5,8,18)) (.leaf (2,4,3,9,18))) (.node 40529 (.leaf (2,4,2,10,18)) (.node 40754 (.leaf (2,4,6,11,18)) (.leaf (2,4,10,12,18)))))))))))

set_option maxRecDepth 100000 in
private def t22 : Tree :=
  (.node 22640 (.node 11660 (.node 7370 (.node 3080 (.node 2900 (.leaf (1,3,1,3,1)) (.leaf (2,1,6,4,1))) (.node 5480 (.leaf (2,1,7,5,1)) (.node 7190 (.leaf (2,1,2,7,2)) (.leaf (2,1,6,4,3))))) (.node 9335 (.node 7625 (.leaf (2,1,7,5,3)) (.leaf (2,1,2,7,3))) (.node 11245 (.leaf (2,1,6,4,4)) (.node 11480 (.leaf (1,3,1,3,5)) (.leaf (2,1,6,4,5)))))) (.node 16205 (.node 15535 (.node 13805 (.leaf (2,1,7,5,5)) (.leaf (2,1,7,5,6))) (.node 15770 (.leaf (1,3,1,3,7)) (.node 15950 (.leaf (2,1,6,4,7)) (.leaf (2,1,7,5,7))))) (.node 18095 (.node 17680 (.leaf (2,1,2,7,7)) (.leaf (1,3,1,3,8))) (.node 22205 (.leaf (2,1,7,5,8)) (.node 22385 (.leaf (2,1,6,4,10)) (.leaf (2,1,7,5,10))))))) (.node 29075 (.node 26260 (.node 24350 (.node 24115 (.leaf (2,1,2,7,10)) (.leaf (1,3,1,3,11))) (.node 24530 (.leaf (2,1,6,4,11)) (.node 24785 (.leaf (2,1,7,5,11)) (.leaf (2,1,2,7,11))))) (.node 26675 (.node 26495 (.leaf (1,3,1,3,12)) (.leaf (2,1,6,4,12))) (.node 28405 (.leaf (2,1,7,5,12)) (.node 28640 (.leaf (1,3,1,3,13)) (.leaf (2,1,6,4,13)))))) (.node 35075 (.node 32930 (.node 30550 (.leaf (2,1,2,7,13)) (.leaf (1,3,1,3,14))) (.node 33365 (.leaf (2,1,6,4,15)) (.node 34840 (.leaf (2,1,2,7,15)) (.leaf (1,3,1,3,16))))) (.node 35510 (.node 35255 (.leaf (2,1,6,4,16)) (.leaf (2,1,7,5,16))) (.node 36985 (.leaf (2,1,2,7,16)) (.node 39800 (.leaf (1,3,1,3,17)) (.leaf (2,1,2,7,18))))))))

set_option maxRecDepth 100000 in
private def t23 : Tree :=
  (.node 18565 (.node 11140 (.node 6185 (.node 4535 (.node 2560 (.leaf (2,1,5,1,1)) (.node 2720 (.leaf (1,3,5,2,1)) (.leaf (2,1,5,3,1)))) (.node 4705 (.leaf (2,1,5,1,2)) (.node 5695 (.leaf (1,3,5,2,2)) (.leaf (1,3,5,8,2))))) (.node 8995 (.node 6850 (.leaf (2,1,5,11,2)) (.node 7010 (.leaf (1,3,5,2,3)) (.leaf (2,1,5,3,3)))) (.node 9985 (.leaf (1,3,5,2,4)) (.node 10475 (.leaf (1,3,5,8,4)) (.leaf (2,1,5,11,4)))))) (.node 13445 (.node 12620 (.node 11300 (.leaf (1,3,5,2,5)) (.node 12130 (.leaf (2,1,5,3,5)) (.leaf (1,3,5,8,5)))) (.node 13115 (.leaf (2,1,5,11,5)) (.node 13285 (.leaf (2,1,5,1,6)) (.leaf (1,3,5,2,6))))) (.node 15590 (.node 14275 (.leaf (2,1,5,3,6)) (.node 14765 (.leaf (1,3,5,8,6)) (.leaf (2,1,5,11,6)))) (.node 16910 (.node 16420 (.leaf (2,1,5,3,7)) (.leaf (1,3,5,8,7))) (.node 17735 (.leaf (2,1,5,11,7)) (.leaf (2,1,5,3,8))))))) (.node 30605 (.node 25000 (.node 21865 (.node 19055 (.leaf (1,3,5,8,8)) (.node 21695 (.leaf (2,1,5,11,8)) (.leaf (2,1,5,1,10)))) (.node 22025 (.leaf (1,3,5,2,10)) (.node 22855 (.leaf (2,1,5,3,10)) (.leaf (1,3,5,8,10))))) (.node 29780 (.node 25985 (.leaf (1,3,5,8,11)) (.node 28300 (.leaf (2,1,5,1,12)) (.leaf (1,3,5,2,13)))) (.node 30275 (.leaf (2,1,5,11,13)) (.node 30445 (.leaf (2,1,5,1,14)) (.leaf (1,3,5,2,14)))))) (.node 37040 (.node 34565 (.node 31925 (.leaf (2,1,5,3,14)) (.node 33580 (.leaf (2,1,5,11,14)) (.leaf (1,3,5,8,15)))) (.node 34735 (.leaf (2,1,5,1,16)) (.node 36710 (.leaf (1,3,5,2,16)) (.leaf (2,1,5,1,17))))) (.node 39025 (.node 38360 (.leaf (2,1,5,3,17)) (.node 38855 (.leaf (2,1,5,11,17)) (.leaf (2,1,5,1,18)))) (.node 40015 (.node 39185 (.leaf (1,3,5,2,18)) (.leaf (2,1,5,3,18))) (.node 40505 (.leaf (1,3,5,8,18)) (.leaf (2,1,5,11,18))))))))

set_option maxRecDepth 100000 in
private def t24 : Tree :=
  (.node 27085 (.node 14215 (.node 7330 (.node 5185 (.leaf (1,3,1,8,1)) (.leaf (1,3,4,5,2))) (.node 9475 (.leaf (1,3,4,5,3)) (.node 12070 (.leaf (1,3,4,5,4)) (.leaf (1,3,1,8,5))))) (.node 16360 (.node 15910 (.leaf (1,3,1,8,6)) (.leaf (1,3,4,5,7))) (.node 22795 (.leaf (1,3,1,8,7)) (.node 26635 (.leaf (1,3,1,8,10)) (.leaf (1,3,4,5,12)))))) (.node 35215 (.node 30925 (.node 28780 (.leaf (1,3,1,8,12)) (.leaf (1,3,4,5,13))) (.node 33070 (.leaf (1,3,4,5,14)) (.node 33520 (.leaf (1,3,4,5,15)) (.leaf (1,3,1,8,15))))) (.node 37360 (.node 35665 (.leaf (1,3,4,5,16)) (.leaf (1,3,1,8,16))) (.node 37810 (.leaf (1,3,4,5,17)) (.node 39955 (.leaf (1,3,1,8,17)) (.leaf (1,3,1,8,18)))))))

set_option maxRecDepth 100000 in
private def t25 : Tree :=
  (.node 16694 (.node 10259 (.node 5969 (.leaf (2,4,1,10,1)) (.leaf (2,4,1,10,2))) (.node 12404 (.leaf (2,4,1,10,4)) (.node 14549 (.leaf (2,4,1,10,5)) (.leaf (2,4,1,10,6))))) (.node 29564 (.node 23129 (.leaf (2,4,1,10,7)) (.node 25274 (.leaf (2,4,1,10,10)) (.leaf (2,4,1,10,11)))) (.node 38144 (.leaf (2,4,1,10,13)) (.node 40289 (.leaf (2,4,1,10,17)) (.leaf (2,4,1,10,18))))))

set_option maxRecDepth 100000 in
private def t26 : Tree :=
  (.node 22900 (.node 11440 (.node 6250 (.node 3400 (.node 2720 (.leaf (2,1,8,2,1)) (.leaf (2,1,5,3,1))) (.node 4105 (.leaf (1,3,6,7,1)) (.node 5005 (.leaf (1,3,9,11,1)) (.leaf (1,3,3,4,2))))) (.node 9130 (.node 7375 (.leaf (1,3,9,11,2)) (.node 8395 (.leaf (1,3,7,5,3)) (.leaf (1,3,9,11,3)))) (.node 9925 (.leaf (1,3,3,3,4)) (.node 10540 (.leaf (1,3,1,8,4)) (.leaf (1,3,9,11,4)))))) (.node 15905 (.node 14560 (.node 12685 (.leaf (1,3,3,4,5)) (.node 13555 (.leaf (1,3,9,11,5)) (.leaf (1,3,1,4,6)))) (.node 14830 (.leaf (1,3,2,10,6)) (.node 15235 (.leaf (1,3,9,11,6)) (.leaf (1,3,3,1,7))))) (.node 19120 (.node 16615 (.leaf (2,1,4,5,7)) (.node 16975 (.leaf (1,3,7,9,7)) (.leaf (1,3,9,11,7)))) (.node 19165 (.leaf (1,3,9,11,8)) (.node 19225 (.leaf (1,3,1,12,8)) (.leaf (1,3,5,12,8))))))) (.node 31990 (.node 25555 (.node 23860 (.node 23410 (.leaf (1,3,8,8,10)) (.leaf (1,3,9,11,10))) (.node 25145 (.leaf (1,3,6,1,11)) (.node 25240 (.leaf (2,1,4,9,11)) (.leaf (1,3,10,9,11))))) (.node 27700 (.node 26275 (.leaf (1,3,9,11,11)) (.node 27520 (.leaf (1,3,2,3,12)) (.leaf (1,3,8,10,12)))) (.node 31615 (.leaf (1,3,9,11,12)) (.node 31750 (.leaf (1,3,6,9,14)) (.leaf (1,3,4,10,14)))))) (.node 37780 (.node 35560 (.node 33940 (.leaf (1,3,9,11,14)) (.node 35110 (.leaf (1,3,7,10,15)) (.leaf (1,3,8,4,16)))) (.node 36280 (.leaf (1,3,5,7,16)) (.node 37390 (.leaf (1,3,9,11,16)) (.leaf (1,3,6,5,17))))) (.node 38140 (.node 37825 (.leaf (1,3,10,7,17)) (.node 38020 (.leaf (1,3,2,8,17)) (.leaf (1,3,4,9,17)))) (.node 38500 (.leaf (1,3,1,10,17)) (.node 40570 (.leaf (1,3,3,12,17)) (.leaf (1,3,9,11,18))))))))

set_option maxRecDepth 100000 in
private def t27 : Tree :=
  (.node 27884 (.node 15014 (.node 8579 (.node 5489 (.node 4289 (.leaf (2,4,8,5,1)) (.leaf (2,4,10,12,1))) (.node 6434 (.leaf (2,4,2,7,2)) (.node 8354 (.leaf (2,4,10,12,2)) (.leaf (2,4,6,11,3))))) (.node 11144 (.node 10994 (.leaf (2,4,10,12,3)) (.leaf (2,4,6,1,5))) (.node 12869 (.leaf (2,4,5,2,5)) (.node 14414 (.leaf (2,4,10,12,5)) (.leaf (2,4,3,9,6)))))) (.node 22049 (.node 17159 (.node 16709 (.leaf (2,4,10,12,6)) (.leaf (2,4,2,10,7))) (.node 17729 (.leaf (2,4,10,12,7)) (.node 19304 (.leaf (2,4,4,3,8)) (.leaf (2,4,10,12,8))))) (.node 23594 (.node 22349 (.leaf (2,4,6,3,10)) (.leaf (2,4,4,5,10))) (.node 24134 (.leaf (2,4,10,12,10)) (.node 26429 (.leaf (2,4,2,3,11)) (.leaf (2,4,1,4,12))))))) (.node 36464 (.node 30479 (.node 28184 (.node 28169 (.leaf (2,4,10,12,12)) (.leaf (2,4,7,1,13))) (.node 30029 (.leaf (2,4,8,1,13)) (.node 30329 (.leaf (2,4,10,12,13)) (.leaf (2,4,8,1,14))))) (.node 33584 (.node 32174 (.leaf (2,4,7,2,14)) (.leaf (2,4,10,12,14))) (.node 34319 (.leaf (2,4,5,8,15)) (.node 35534 (.leaf (2,4,10,12,15)) (.leaf (2,4,3,7,16)))))) (.node 39374 (.node 37769 (.node 36989 (.leaf (2,4,10,12,16)) (.leaf (2,4,1,3,17))) (.node 38609 (.leaf (2,4,9,7,17)) (.node 38999 (.leaf (2,4,10,12,17)) (.leaf (2,4,3,2,18))))) (.node 40064 (.node 39554 (.leaf (2,4,6,4,18)) (.node 39794 (.leaf (2,4,7,5,18)) (.leaf (2,4,1,7,18)))) (.node 40409 (.leaf (2,4,8,8,18)) (.node 40499 (.leaf (2,4,9,10,18)) (.leaf (2,4,4,11,18))))))))

set_option maxRecDepth 100000 in
private def t28 : Tree :=
  (.node 28820 (.node 9770 (.leaf (1,3,1,3,2)) (.leaf (2,1,2,7,4))) (.node 37220 (.leaf (2,1,7,5,13)) (.leaf (2,1,6,4,17))))

set_option maxRecDepth 100000 in
private def t29 : Tree :=
  (.node 18880 (.node 9460 (.node 4975 (.node 3790 (.node 2830 (.node 2680 (.leaf (1,3,5,2,1)) (.leaf (1,3,2,3,1))) (.node 3025 (.leaf (1,3,1,4,1)) (.node 3565 (.leaf (1,3,3,5,1)) (.leaf (1,3,6,8,1))))) (.node 4040 (.node 3865 (.leaf (1,3,10,9,1)) (.leaf (1,3,4,10,1))) (.node 4705 (.leaf (2,1,5,11,1)) (.node 4825 (.leaf (1,3,5,2,2)) (.leaf (1,3,2,3,2)))))) (.node 7315 (.node 6400 (.node 5935 (.leaf (1,3,1,4,2)) (.leaf (1,3,10,9,2))) (.node 6850 (.leaf (1,3,8,12,2)) (.node 7120 (.leaf (1,3,5,2,3)) (.leaf (1,3,1,4,3))))) (.node 8545 (.node 7855 (.leaf (1,3,3,5,3)) (.node 8330 (.leaf (1,3,6,8,3)) (.leaf (2,1,5,11,3)))) (.node 8995 (.leaf (1,3,8,12,3)) (.node 9115 (.leaf (1,3,5,2,4)) (.leaf (1,3,2,3,4))))))) (.node 13555 (.node 10690 (.node 10225 (.node 10000 (.leaf (1,3,3,5,4)) (.leaf (1,3,6,8,4))) (.node 10300 (.leaf (1,3,10,9,4)) (.node 10475 (.leaf (1,3,4,10,4)) (.leaf (2,1,5,11,4))))) (.node 11605 (.node 11260 (.leaf (1,3,8,12,4)) (.node 11410 (.leaf (1,3,2,3,5)) (.leaf (1,3,1,4,5)))) (.node 12445 (.leaf (1,3,3,5,5)) (.node 12620 (.leaf (1,3,4,10,5)) (.leaf (2,1,5,11,5)))))) (.node 16435 (.node 14590 (.node 14290 (.leaf (1,3,1,4,6)) (.leaf (1,3,6,8,6))) (.node 14765 (.leaf (1,3,4,10,6)) (.node 15895 (.leaf (2,1,5,11,6)) (.leaf (1,3,3,5,7))))) (.node 17575 (.node 16660 (.leaf (1,3,6,8,7)) (.node 16910 (.leaf (1,3,10,9,7)) (.leaf (2,1,5,11,7)))) (.node 17695 (.leaf (1,3,5,2,8)) (.node 18040 (.leaf (1,3,2,3,8)) (.leaf (1,3,3,5,8)))))))) (.node 30445 (.node 25240 (.node 22870 (.node 19270 (.node 19055 (.leaf (1,3,4,10,8)) (.leaf (2,1,5,11,8))) (.node 21985 (.leaf (1,3,8,12,8)) (.node 22330 (.leaf (1,3,2,3,10)) (.leaf (1,3,3,5,10))))) (.node 23560 (.node 23095 (.leaf (1,3,6,8,10)) (.leaf (1,3,10,9,10))) (.node 24280 (.leaf (1,3,8,12,10)) (.node 25015 (.leaf (1,3,1,4,11)) (.leaf (1,3,6,8,11)))))) (.node 27385 (.node 26155 (.node 25705 (.leaf (1,3,10,9,11)) (.leaf (1,3,8,12,11))) (.node 26275 (.leaf (1,3,5,2,12)) (.node 27160 (.leaf (1,3,2,3,12)) (.leaf (1,3,6,8,12))))) (.node 28300 (.node 27460 (.leaf (1,3,10,9,12)) (.node 27850 (.leaf (1,3,4,10,12)) (.leaf (1,3,8,12,12)))) (.node 28765 (.leaf (1,3,5,2,13)) (.node 29780 (.leaf (1,3,3,5,13)) (.leaf (2,1,5,11,13))))))) (.node 36215 (.node 31750 (.node 30715 (.node 30565 (.leaf (1,3,5,2,14)) (.leaf (1,3,2,3,14))) (.node 30910 (.leaf (1,3,1,4,14)) (.node 31675 (.leaf (1,3,3,5,14)) (.leaf (1,3,10,9,14))))) (.node 34735 (.node 33595 (.leaf (1,3,4,10,14)) (.node 34285 (.leaf (1,3,6,8,15)) (.leaf (1,3,8,12,15)))) (.node 34855 (.leaf (1,3,5,2,16)) (.node 35200 (.leaf (1,3,2,3,16)) (.leaf (1,3,3,5,16)))))) (.node 39025 (.node 37150 (.node 36430 (.leaf (2,1,5,11,16)) (.leaf (1,3,8,12,16))) (.node 38185 (.leaf (1,3,1,4,17)) (.node 38360 (.leaf (1,3,4,10,17)) (.leaf (2,1,5,11,17))))) (.node 40255 (.node 39295 (.leaf (1,3,5,2,18)) (.node 40030 (.leaf (1,3,1,4,18)) (.leaf (1,3,6,8,18)))) (.node 40505 (.leaf (1,3,10,9,18)) (.node 40720 (.leaf (2,1,5,11,18)) (.leaf (1,3,8,12,18)))))))))

set_option maxRecDepth 100000 in
private def t30 : Tree :=
  (.node 19124 (.node 10364 (.node 5504 (.node 3719 (.node 3044 (.node 2669 (.leaf (2,4,7,2,1)) (.leaf (2,4,1,3,1))) (.node 3359 (.leaf (2,4,4,5,1)) (.node 3569 (.leaf (2,4,3,7,1)) (.leaf (2,4,6,8,1))))) (.node 4109 (.node 3929 (.leaf (2,4,5,9,1)) (.leaf (2,4,8,10,1))) (.node 4739 (.leaf (2,4,9,11,1)) (.node 4994 (.leaf (2,4,7,2,2)) (.leaf (2,4,2,4,2)))))) (.node 7649 (.node 6254 (.node 6074 (.leaf (2,4,3,7,2)) (.leaf (2,4,8,10,2))) (.node 7139 (.leaf (2,4,9,11,2)) (.node 7334 (.leaf (2,4,2,4,3)) (.leaf (2,4,4,5,3))))) (.node 8219 (.node 7859 (.leaf (2,4,3,7,3)) (.leaf (2,4,6,8,3))) (.node 8399 (.leaf (2,4,8,10,3)) (.node 10154 (.leaf (2,4,9,11,3)) (.leaf (2,4,5,9,4))))))) (.node 14654 (.node 12509 (.node 11624 (.node 11174 (.leaf (2,4,8,10,4)) (.leaf (2,4,7,2,5))) (.node 12149 (.leaf (2,4,4,5,5)) (.node 12299 (.leaf (2,4,6,8,5)) (.leaf (2,4,5,9,5))))) (.node 13394 (.node 13319 (.leaf (2,4,8,10,5)) (.leaf (2,4,7,2,6))) (.node 13574 (.leaf (2,4,1,3,6)) (.node 14444 (.leaf (2,4,2,4,6)) (.leaf (2,4,5,9,6)))))) (.node 16799 (.node 15719 (.node 15464 (.leaf (2,4,8,10,6)) (.leaf (2,4,7,2,7))) (.node 16439 (.leaf (2,4,2,4,7)) (.node 16589 (.leaf (2,4,6,8,7)) (.leaf (2,4,5,9,7))))) (.node 17609 (.node 16979 (.leaf (2,4,8,10,7)) (.leaf (2,4,9,11,7))) (.node 17684 (.leaf (2,4,7,2,8)) (.node 17864 (.leaf (2,4,1,3,8)) (.leaf (2,4,2,4,8)))))))) (.node 30554 (.node 26444 (.node 23024 (.node 22349 (.node 21974 (.leaf (2,4,9,11,8)) (.leaf (2,4,1,3,10))) (.node 22664 (.leaf (2,4,4,5,10)) (.node 22874 (.leaf (2,4,3,7,10)) (.leaf (2,4,6,8,10))))) (.node 24299 (.node 23414 (.leaf (2,4,5,9,10)) (.leaf (2,4,9,11,10))) (.node 25019 (.leaf (2,4,2,4,11)) (.node 25559 (.leaf (2,4,6,8,11)) (.leaf (2,4,9,11,11)))))) (.node 28784 (.node 27164 (.node 26954 (.leaf (2,4,2,4,12)) (.leaf (2,4,3,7,12))) (.node 27314 (.leaf (2,4,6,8,12)) (.node 27704 (.leaf (2,4,5,9,12)) (.leaf (2,4,9,11,12))))) (.node 29309 (.node 29099 (.leaf (2,4,4,5,13)) (.leaf (2,4,3,7,13))) (.node 29459 (.leaf (2,4,6,8,13)) (.node 30479 (.leaf (2,4,5,9,13)) (.leaf (2,4,7,2,14))))))) (.node 34769 (.node 32879 (.node 30929 (.node 30734 (.leaf (2,4,1,3,14)) (.leaf (2,4,2,4,14))) (.node 31814 (.leaf (2,4,4,5,14)) (.node 32699 (.leaf (2,4,8,10,14)) (.leaf (2,4,1,3,15))))) (.node 33599 (.node 33074 (.leaf (2,4,2,4,15)) (.leaf (2,4,4,5,15))) (.node 33749 (.leaf (2,4,6,8,15)) (.node 33959 (.leaf (2,4,5,9,15)) (.leaf (2,4,8,10,15)))))) (.node 37364 (.node 35744 (.node 35534 (.leaf (2,4,7,2,16)) (.leaf (2,4,3,7,16))) (.node 36284 (.leaf (2,4,6,8,16)) (.node 36989 (.leaf (2,4,9,11,16)) (.leaf (2,4,1,3,17))))) (.node 38039 (.node 37679 (.leaf (2,4,4,5,17)) (.leaf (2,4,3,7,17))) (.node 38249 (.leaf (2,4,5,9,17)) (.node 39134 (.leaf (2,4,8,10,17)) (.leaf (2,4,1,3,18)))))))))

set_option maxRecDepth 100000 in
private def t31 : Tree :=
  (.node 25075 (.node 9095 (.node 4805 (.node 3625 (.leaf (2,1,1,3,1)) (.leaf (1,3,10,8,1))) (.node 5770 (.leaf (2,1,1,3,2)) (.node 7915 (.leaf (1,3,10,8,2)) (.leaf (1,3,10,8,3))))) (.node 14350 (.node 12205 (.leaf (2,1,1,3,4)) (.node 13385 (.leaf (1,3,10,8,5)) (.leaf (2,1,1,3,6)))) (.node 17675 (.leaf (1,3,10,8,6)) (.node 22930 (.leaf (2,1,1,3,8)) (.leaf (1,3,10,8,10)))))) (.node 32690 (.node 27220 (.node 26255 (.leaf (1,3,10,8,11)) (.leaf (2,1,1,3,12))) (.node 28400 (.leaf (1,3,10,8,12)) (.node 30545 (.leaf (2,1,1,3,13)) (.leaf (2,1,1,3,14))))) (.node 37945 (.node 33655 (.leaf (2,1,1,3,15)) (.node 36980 (.leaf (1,3,10,8,15)) (.leaf (2,1,1,3,17)))) (.node 39125 (.leaf (1,3,10,8,17)) (.node 40090 (.leaf (2,1,1,3,18)) (.leaf (1,3,10,8,18)))))))

set_option maxRecDepth 100000 in
private def t32 : Tree :=
  (.node 23345 (.node 15430 (.leaf (2,1,5,1,3)) (.leaf (1,3,5,2,7))) (.node 24170 (.leaf (2,1,5,11,10)) (.node 27145 (.leaf (2,1,5,3,11)) (.leaf (1,3,5,8,12)))))

set_option maxRecDepth 100000 in
private def t33 : Tree :=
  (.node 31375 (.leaf (1,3,4,5,11)) (.leaf (1,3,1,8,14)))

set_option maxRecDepth 100000 in
private def t34 : Tree :=
  (.leaf (2,4,1,10,16))

set_option maxRecDepth 100000 in
private def t35 : Tree :=
  (.node 24995 (.node 12295 (.node 7835 (.node 3715 (.leaf (2,1,5,8,1)) (.leaf (1,3,5,9,1))) (.node 9980 (.leaf (2,1,5,8,3)) (.node 12125 (.leaf (2,1,5,8,4)) (.leaf (2,1,5,8,5))))) (.node 16585 (.node 16415 (.leaf (1,3,5,9,5)) (.leaf (2,1,5,8,7))) (.node 18730 (.leaf (1,3,5,9,7)) (.node 22850 (.leaf (1,3,5,9,8)) (.leaf (2,1,5,8,10)))))) (.node 29455 (.node 27140 (.node 25165 (.leaf (2,1,5,8,11)) (.leaf (1,3,5,9,11))) (.node 27310 (.leaf (2,1,5,8,12)) (.node 29285 (.leaf (1,3,5,9,12)) (.leaf (2,1,5,8,13))))) (.node 35720 (.node 31600 (.leaf (1,3,5,9,13)) (.node 33575 (.leaf (1,3,5,9,14)) (.leaf (2,1,5,8,15)))) (.node 35890 (.leaf (2,1,5,8,16)) (.node 38035 (.leaf (1,3,5,9,16)) (.leaf (1,3,5,9,17)))))))

set_option maxRecDepth 100000 in
private def t36 : Tree :=
  (.node 19120 (.node 8395 (.node 6250 (.leaf (1,3,9,11,1)) (.leaf (1,3,9,11,2))) (.node 10540 (.leaf (1,3,9,11,3)) (.node 14830 (.leaf (1,3,9,11,4)) (.leaf (1,3,9,11,6))))) (.node 25555 (.node 23410 (.leaf (1,3,9,11,8)) (.leaf (1,3,9,11,10))) (.node 31990 (.leaf (1,3,9,11,11)) (.node 40570 (.leaf (1,3,9,11,14)) (.leaf (1,3,9,11,18))))))

set_option maxRecDepth 100000 in
private def t37 : Tree :=
  (.node 27884 (.node 15014 (.node 8579 (.leaf (2,4,10,12,1)) (.leaf (2,4,10,12,3))) (.node 17159 (.leaf (2,4,10,12,6)) (.node 19304 (.leaf (2,4,10,12,7)) (.leaf (2,4,10,12,8))))) (.node 34319 (.node 30029 (.leaf (2,4,10,12,12)) (.leaf (2,4,10,12,13))) (.node 36464 (.leaf (2,4,10,12,15)) (.node 38609 (.leaf (2,4,10,12,16)) (.leaf (2,4,10,12,17))))))

set_option maxRecDepth 100000 in
private def t38 : Tree :=
  (.node 13750 (.node 8155 (.leaf (1,3,6,8,2)) (.node 11140 (.leaf (1,3,4,10,3)) (.leaf (1,3,5,2,5)))) (.node 22135 (.node 18805 (.leaf (1,3,3,5,6)) (.leaf (1,3,10,9,8))) (.node 32140 (.leaf (1,3,1,4,10)) (.leaf (1,3,8,12,14)))))

set_option maxRecDepth 100000 in
private def t39 : Tree :=
  (.node 29849 (.node 18944 (.node 15539 (.leaf (2,4,4,5,6)) (.leaf (2,4,1,3,7))) (.node 26189 (.leaf (2,4,8,10,8)) (.leaf (2,4,7,2,12)))) (.node 33389 (.node 31604 (.leaf (2,4,9,11,13)) (.leaf (2,4,5,9,14))) (.node 35024 (.leaf (2,4,3,7,15)) (.node 37889 (.leaf (2,4,2,4,16)) (.leaf (2,4,6,8,17))))))

set_option maxRecDepth 100000 in
private def t40 : Tree :=
  (.leaf (2,1,1,3,3))

set_option maxRecDepth 100000 in
private def t41 : Tree :=
  (.node 37865 (.leaf (1,3,5,9,2)) (.leaf (2,1,5,8,17)))

set_option maxRecDepth 100000 in
private def t42 : Tree :=
  (.leaf (1,3,9,11,17))

set_option maxRecDepth 100000 in
private def t43 : Tree :=
  (.leaf (2,4,10,12,18))

set_option maxRecDepth 100000 in
private def tree (r : ℕ) : Tree :=
  if r < 247054336699552168887961800292921715571154497761 then
    if r < 255057750006827138352491 then
      if r < 768614336404564651 then
        if r < 331841 then
          if r < 11 then
            if r < 3 then
              .nil
            else
              .nil
          else
            if r < 33 then
              t0
            else
              t1
        else
          if r < 3650251 then
            if r < 995523 then
              t2
            else
              t3
          else
            if r < 10950753 then
              t4
            else
              .nil
      else
        if r < 31347559232075126851 then
          if r < 8454757700450211161 then
            if r < 2305843009213693953 then
              t5
            else
              .nil
          else
            if r < 25364273101350633483 then
              t6
            else
              t7
        else
          if r < 344823151552826395361 then
            if r < 94042677696225380553 then
              t8
            else
              .nil
          else
            if r < 1034469454658479186083 then
              t9
            else
              t10
    else
      if r < 24094183437064207887123437636255544001 then
        if r < 10402405403131042169362691 then
          if r < 2805635250075098521877401 then
            if r < 765173250020481415057473 then
              t11
            else
              t12
          else
            if r < 8416905750225295565632203 then
              t13
            else
              .nil
        else
          if r < 114426459434441463862989601 then
            if r < 31207216209393126508088073 then
              t14
            else
              .nil
          else
            if r < 343279378303324391588968803 then
              t15
            else
              .nil
      else
        if r < 7995437925938823809470928668652675976835841 then
          if r < 265036017807706286758357813998810984011 then
            if r < 72282550311192623661370312908766632003 then
              t16
            else
              .nil
          else
            if r < 795108053423118860275073441996432952033 then
              t17
            else
              .nil
        else
          if r < 87949817185327061904180215355179435745194251 then
            if r < 23986313777816471428412786005958027930507523 then
              t18
            else
              .nil
          else
            if r < 263849451555981185712540646065538307235582753 then
              t19
            else
              .nil
  else
    if r < 63013123248016876341414276261421219012533391023753986768926858088272651 then
      if r < 189889505058196173292071432587959953750541346680349886749759246411 then
        if r < 81982758144716091275950131771003435016847479691508001 then
          if r < 2717597703695073857767579803222138871282699475371 then
            if r < 741163010098656506663885400878765146713463493283 then
              t20
            else
              t21
          else
            if r < 8152793111085221573302739409666416613848098426113 then
              t22
            else
              .nil
        else
          if r < 901810339591877004035451449481037785185322276606588011 then
            if r < 245948274434148273827850395313010305050542439074524003 then
              t23
            else
              .nil
          else
            if r < 2705431018775631012106354348443113355555966829819764033 then
              t24
            else
              t25
      else
        if r < 7744550453230243416431581193994491171070120415266537383403270480611 then
          if r < 2088784555640157906212785758467559491255954813483848754247351710521 then
            if r < 569668515174588519876214297763879861251624040041049660249277739233 then
              t26
            else
              t27
          else
            if r < 6266353666920473718638357275402678473767864440451546262742055131563 then
              t28
            else
              .nil
        else
          if r < 85190054985532677580747393133939402881771324567931911217435975286721 then
            if r < 23233651359690730249294743581983473513210361245799612150209811441833 then
              t29
            else
              t30
          else
            if r < 255570164956598032742242179401818208645313973703795733652307925860163 then
              t31
            else
              .nil
    else
      if r < 5952572507361233949901916519265853330236467628966698456293963929178221953542991481761 then
        if r < 2569959366950377205552072334996325944699079828722463031845924679556434851 then
          if r < 693144355728185639755557038875633409137867301261293854458195438970999161 then
            if r < 189039369744050629024242828784263657037600173071261960306780574264817953 then
              t32
            else
              .nil
          else
            if r < 2079433067184556919266671116626900227413601903783881563374586316912997483 then
              t33
            else
              t34
        else
          if r < 28269553036454149261072795684959585391689878115947093350305171475120783361 then
            if r < 7709878100851131616656217004988977834097239486167389095537774038669304553 then
              t35
            else
              .nil
          else
            if r < 84808659109362447783218387054878756175069634347841280050915514425362350083 then
              t36
            else
              t37
      else
        if r < 1975307613415259235169401879669700034958999654463938182435045284222430351285659836299052001 then
          if r < 65478297580973573448921081711924386632601143918633683019233603220960441488972906299371 then
            if r < 17857717522083701849705749557797559990709402886900095368881891787534665860628974445283 then
              t38
            else
              t39
          else
            if r < 196434892742920720346763245135773159897803431755901049057700809662881324466918718898113 then
              t40
            else
              .nil
        else
          if r < 21728383747567851586863420676366700384548996199103320006785498126446733864142258199289572011 then
            if r < 5925922840245777705508205639009100104876998963391814547305135852667291053856979508897156003 then
              t41
            else
              .nil
          else
            if r < 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716033 then
              t42
            else
              t43

private theorem mem_divisors {ι : Type*} [DecidableEq ι] (pos : Fin primes.length → ι) (i : ι) :
    tokenMultiplier primes pos i ∈ divisors := by
  let flags : Fin 6 → Bool := fun j => decide (pos j = i)
  have enumerated : ∀ b : Fin 6 → Bool,
      (∏ j : Fin 6, if b j then primes[j] else 1) ∈ divisors := by decide +kernel
  simpa [tokenMultiplier, flags] using enumerated flags

set_option maxRecDepth 8192 in
private theorem divisors_quot : ∀ r ∈ divisors, ∀ d ∈ divisors, d ∣ r → r / d ∈ divisors := by
  decide +kernel

/-- A reachable pair: the unused product and the residues.  Once the product is one,
every state other than `base` is allowed. -/
private def allowed (r : ℕ) (s : State) : Prop :=
  r ∈ divisors ∧ (if r = 1 then s ≠ base else s ∈ (tree r).toList)

private def closedRow (r : ℕ) (s : State) : Bool :=
  divisors.all fun d =>
    !(decide (d ∣ r) && live (advance d s)) ||
      (if r / d = 1 then decide (advance d s ≠ base) else (tree (r / d)).mem (advance d s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s2 : ((tree 11).toList).all (closedRow 11) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s3 : ((tree 33).toList).all (closedRow 33) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : ((tree 331841).toList).all (closedRow 331841) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s5 : ((tree 995523).toList).all (closedRow 995523) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : ((tree 3650251).toList).all (closedRow 3650251) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : ((tree 768614336404564651).toList).all (closedRow 768614336404564651) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : ((tree 8454757700450211161).toList).all (closedRow 8454757700450211161) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s11 : ((tree 25364273101350633483).toList).all (closedRow 25364273101350633483) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : ((tree 31347559232075126851).toList).all (closedRow 31347559232075126851) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : ((tree 344823151552826395361).toList).all (closedRow 344823151552826395361) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s15 : ((tree 1034469454658479186083).toList).all (closedRow 1034469454658479186083) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : ((tree 255057750006827138352491).toList).all (closedRow 255057750006827138352491) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s17 : ((tree 765173250020481415057473).toList).all (closedRow 765173250020481415057473) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : ((tree 2805635250075098521877401).toList).all (closedRow 2805635250075098521877401) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : ((tree 10402405403131042169362691).toList).all (closedRow 10402405403131042169362691) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : ((tree 114426459434441463862989601).toList).all (closedRow 114426459434441463862989601) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : ((tree 24094183437064207887123437636255544001).toList).all (closedRow 24094183437064207887123437636255544001) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : ((tree 265036017807706286758357813998810984011).toList).all (closedRow 265036017807706286758357813998810984011) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : ((tree 7995437925938823809470928668652675976835841).toList).all (closedRow 7995437925938823809470928668652675976835841) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : ((tree 87949817185327061904180215355179435745194251).toList).all (closedRow 87949817185327061904180215355179435745194251) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : ((tree 247054336699552168887961800292921715571154497761).toList).all (closedRow 247054336699552168887961800292921715571154497761) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s33 : ((tree 741163010098656506663885400878765146713463493283).toList).all (closedRow 741163010098656506663885400878765146713463493283) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s34 : ((tree 2717597703695073857767579803222138871282699475371).toList).all (closedRow 2717597703695073857767579803222138871282699475371) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : ((tree 81982758144716091275950131771003435016847479691508001).toList).all (closedRow 81982758144716091275950131771003435016847479691508001) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : ((tree 901810339591877004035451449481037785185322276606588011).toList).all (closedRow 901810339591877004035451449481037785185322276606588011) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s39 : ((tree 2705431018775631012106354348443113355555966829819764033).toList).all (closedRow 2705431018775631012106354348443113355555966829819764033) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : ((tree 189889505058196173292071432587959953750541346680349886749759246411).toList).all (closedRow 189889505058196173292071432587959953750541346680349886749759246411) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s41 : ((tree 569668515174588519876214297763879861251624040041049660249277739233).toList).all (closedRow 569668515174588519876214297763879861251624040041049660249277739233) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : ((tree 2088784555640157906212785758467559491255954813483848754247351710521).toList).all (closedRow 2088784555640157906212785758467559491255954813483848754247351710521) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : ((tree 7744550453230243416431581193994491171070120415266537383403270480611).toList).all (closedRow 7744550453230243416431581193994491171070120415266537383403270480611) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s45 : ((tree 23233651359690730249294743581983473513210361245799612150209811441833).toList).all (closedRow 23233651359690730249294743581983473513210361245799612150209811441833) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s46 : ((tree 85190054985532677580747393133939402881771324567931911217435975286721).toList).all (closedRow 85190054985532677580747393133939402881771324567931911217435975286721) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : ((tree 63013123248016876341414276261421219012533391023753986768926858088272651).toList).all (closedRow 63013123248016876341414276261421219012533391023753986768926858088272651) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : ((tree 693144355728185639755557038875633409137867301261293854458195438970999161).toList).all (closedRow 693144355728185639755557038875633409137867301261293854458195438970999161) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s51 : ((tree 2079433067184556919266671116626900227413601903783881563374586316912997483).toList).all (closedRow 2079433067184556919266671116626900227413601903783881563374586316912997483) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s52 : ((tree 2569959366950377205552072334996325944699079828722463031845924679556434851).toList).all (closedRow 2569959366950377205552072334996325944699079828722463031845924679556434851) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s54 : ((tree 28269553036454149261072795684959585391689878115947093350305171475120783361).toList).all (closedRow 28269553036454149261072795684959585391689878115947093350305171475120783361) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s55 : ((tree 84808659109362447783218387054878756175069634347841280050915514425362350083).toList).all (closedRow 84808659109362447783218387054878756175069634347841280050915514425362350083) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : ((tree 5952572507361233949901916519265853330236467628966698456293963929178221953542991481761).toList).all (closedRow 5952572507361233949901916519265853330236467628966698456293963929178221953542991481761) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s57 : ((tree 17857717522083701849705749557797559990709402886900095368881891787534665860628974445283).toList).all (closedRow 17857717522083701849705749557797559990709402886900095368881891787534665860628974445283) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : ((tree 65478297580973573448921081711924386632601143918633683019233603220960441488972906299371).toList).all (closedRow 65478297580973573448921081711924386632601143918633683019233603220960441488972906299371) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : ((tree 1975307613415259235169401879669700034958999654463938182435045284222430351285659836299052001).toList).all (closedRow 1975307613415259235169401879669700034958999654463938182435045284222430351285659836299052001) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s62 : ((tree 21728383747567851586863420676366700384548996199103320006785498126446733864142258199289572011).toList).all (closedRow 21728383747567851586863420676366700384548996199103320006785498126446733864142258199289572011) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : ((tree 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716033).toList).all (closedRow 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716033) = true := by decide +kernel

private theorem closed {r : ℕ} (hr : r ∈ divisors) (h1 : r ≠ 1) :
    ((tree r).toList).all (closedRow r) = true := by
  simp only [divisors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · rfl
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6
  · rfl
  · exact s8
  · rfl
  · exact s10
  · exact s11
  · exact s12
  · rfl
  · exact s14
  · exact s15
  · exact s16
  · exact s17
  · exact s18
  · rfl
  · exact s20
  · rfl
  · exact s22
  · rfl
  · exact s24
  · rfl
  · exact s26
  · rfl
  · exact s28
  · rfl
  · exact s30
  · rfl
  · exact s32
  · exact s33
  · exact s34
  · rfl
  · exact s36
  · rfl
  · exact s38
  · exact s39
  · exact s40
  · exact s41
  · exact s42
  · rfl
  · exact s44
  · exact s45
  · exact s46
  · rfl
  · exact s48
  · rfl
  · exact s50
  · exact s51
  · exact s52
  · rfl
  · exact s54
  · exact s55
  · exact s56
  · exact s57
  · exact s58
  · rfl
  · exact s60
  · rfl
  · exact s62
  · exact s63

private theorem next_mem {r d : ℕ} {s : State} (h : allowed r s)
    (hd : d ∈ divisors) (hdiv : d ∣ r) (hl : live (advance d s) = true) :
    allowed (r / d) (advance d s) := by
  obtain ⟨hr, hs⟩ := h
  refine ⟨divisors_quot r hr d hd hdiv, ?_⟩
  by_cases h1 : r = 1
  · subst h1
    have hd1 : d = 1 := Nat.dvd_one.mp hdiv
    subst hd1
    simp only [if_true] at hs
    simpa using unit_ne s hs
  · simp only [h1, if_false] at hs
    have H := List.all_eq_true.mp (List.all_eq_true.mp (closed hr h1) s hs) d hd
    simp only [hdiv, hl, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at H
    by_cases hq : r / d = 1
    · simp only [hq, if_true, decide_eq_true_eq] at H ⊢
      exact H
    · simp only [hq, if_false] at H ⊢
      exact Tree.mem_toList _ _ H

set_option maxRecDepth 8192 in
private theorem initial : allowed total base := by
  unfold allowed
  decide +kernel

private theorem final_bad : ¬ allowed 1 base := by
  simp [allowed]

private theorem quietBlock (pos : Fin primes.length → Fin 305) :
    ∃ t : ℕ, t < 7 ∧ ∀ j : Fin primes.length, (pos j).val / 17 ≠ t := by
  let used := Finset.univ.image (fun i : Fin primes.length => (pos i).val / 17)
  have size : used.card ≤ 6 := (Finset.card_image_le.trans (by decide))
  by_contra! h
  have sub : Finset.range 7 ⊆ used := by
    intro t ht
    obtain ⟨j,hj⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have := Finset.card_le_card sub
  simp at this
  omega

theorem obstruction (primes_prime : ∀ p ∈ primes, Nat.Prime p) (d : Fin 305 → ℕ) (hprod : (∏ i, d i) = total)
    (xs : ∀ q ∈ ({3,5,11,13,19} : Finset ℕ), ∃ x : Fin 305 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i+1) + 1 = (d i : ZMod q) * x i)) : False := by
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes primes_prime d (hprod.trans (by decide +kernel))
  obtain ⟨t, ht, hquiet⟩ := quietBlock pos
  let s : Fin 305 := ⟨17*t, by omega⟩
  let idx (j : ℕ) : Fin 305 := ⟨(17*t+j)%305, Nat.mod_lt _ (by decide)⟩
  have quiet (j : ℕ) (hj : j < 17) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 17*t+j := by
        change ((17*t+j)%305) = _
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
      change (17*t+(i+1))%305 = ((17*t+i)%305+1)%305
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
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k 305, d (idx j)
  have rzero : rem 0 = total := by
    change (∏ j ∈ Finset.Ico 0 305, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin 305, d (s+j) := by rfl
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  have trace (k : ℕ) (hk : k ≤ 305) : allowed (rem k) (X k) := by
    induction k with
    | zero => simpa [rzero,seed] using initial
    | succ k ih =>
      have hk' : k < 305 := by omega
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
  have last := trace 305 (by omega)
  have endx : X 305 = X 0 := by simp [X,idx]
  have endr : rem 305 = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact final_bad last

end Case305

namespace Case335

private abbrev primes : List ℕ := [3, 11, 93131, 7327657, 6713103182899, 462968972850605487726216422914611666280373111850525667327093865346827818121]
private abbrev total : ℕ := 2^335+1

private def divisors : List ℕ := [1, 3, 11, 33, 93131, 279393, 1024441, 3073323, 7327657, 21982971, 80604227, 241812681, 682432024067, 2047296072201, 6713103182899, 7506752264737, 20139309548697, 22520256794211, 73844135011889, 221532405035667, 625198012526566769, 1875594037579700307, 6877178137792234459, 20631534413376703377, 49191317529892137643, 147573952589676412929, 541104492828813514073, 1623313478486440542219, 4581236592876384670830233, 13743709778629154012490699, 50393602521640231379132563, 151180807564920694137397689, 462968972850605487726216422914611666280373111850525667327093865346827818121, 1388906918551816463178649268743834998841119335551577001981281596040483454363, 5092658701356660364988380652060728329084104230355782340598032518815105999331, 15277976104069981094965141956182184987252312691067347021794097556445317997993, 43116763410549739677430261682460699092357428279751305923839578773615421529426851, 129350290231649219032290785047382097277072284839253917771518736320846264588280553, 474284397516047136451732878507067690015931711077264365162235366509769636823695361, 1422853192548141409355198635521203070047795133231793095486706099529308910471086083, 3392477834691549256375423854885214578701039995663287359869050652065740289249072497, 10177433504074647769126271564655643736103119986989862079607151956197220867747217491, 37317256181607041820129662403737360365711439952296160958559557172723143181739797467, 111951768544821125460388987211212081097134319856888482875678671518169429545219392401, 315944853222658673795499599029314918929006555836117615111964556277534458878055370718107, 947834559667976021386498797087944756787019667508352845335893668832603376634166112154321, 3107958485226880416874219746954605855401330729297061193259809837199526744381000569512779, 3475393385449245411750495589322464108219072114197293766231610119052879047658609077899177, 9323875455680641250622659240863817566203992187891183579779429511598580233143001708538337, 10426180156347736235251486767967392324657216342591881298694830357158637142975827233697531, 34187543337495684585616417216500664409414638022267673125857908209194794188191006264640569, 102562630012487053756849251649501993228243914066803019377573724627584382564573018793921707, 289447281687664600103912959253629397919381332150164605989479349948229125230946964039294621049, 868341845062993800311738877760888193758143996450493817968438049844687375692840892117883863147, 3183920098564310601143042551789923377113194653651810665884272849430520377540416604432240831539, 9551760295692931803429127655369770131339583960955431997652818548291561132621249813296722494617, 22774053749982146874871294448310146278572548927848715532218598372223972545150649490194301628803, 68322161249946440624613883344930438835717646783546146596655795116671917635451948470582904886409, 250514591249803615623584238931411609064298038206335870854404582094463697996657144392137317916833, 751543773749410846870752716794234827192894114619007612563213746283391093989971433176411953750499, 2120970399789587320603638523265572233069740054199478726231050285003590787102425137671285504992052193, 6362911199368761961810915569796716699209220162598436178693150855010772361307275413013856514976156579, 23330674397685460526640023755921294563767140596194265988541553135039498658126676514384140554912574123, 69992023193056381579920071267763883691301421788582797965624659405118495974380029543152421664737722369]

set_option maxRecDepth 100000 in
private def t0 : Tree :=
  (.node 15476 (.node 9223 (.node 7655 (.node 3755 (.leaf (1,1,9,7,1)) (.leaf (2,1,8,9,1))) (.node 7730 (.leaf (2,1,4,7,3)) (.leaf (2,1,9,7,3)))) (.node 13154 (.node 9545 (.leaf (1,4,9,3,4)) (.leaf (2,1,9,5,4))) (.node 14560 (.leaf (2,4,7,1,6)) (.leaf (1,3,2,10,6))))) (.node 28454 (.node 18464 (.node 17345 (.leaf (2,3,8,2,7)) (.leaf (2,1,1,1,8))) (.node 23126 (.leaf (2,4,9,7,8)) (.leaf (2,3,1,10,10)))) (.node 35249 (.node 31889 (.leaf (2,4,4,3,13)) (.leaf (2,4,2,11,14))) (.node 36929 (.leaf (2,4,6,5,16)) (.leaf (2,4,8,2,17))))))

set_option maxRecDepth 100000 in
private def t1 : Tree :=
  (.node 17729 (.node 8411 (.leaf (2,1,10,5,1)) (.leaf (2,3,10,11,3))) (.node 28169 (.leaf (2,4,4,3,8)) (.leaf (2,4,7,1,13))))

set_option maxRecDepth 100000 in
private def t2 : Tree :=
  (.node 26219 (.node 14293 (.node 6659 (.node 4819 (.node 4541 (.leaf (1,4,8,11,1)) (.leaf (2,3,5,1,2))) (.node 5090 (.leaf (1,1,2,3,2)) (.node 6149 (.leaf (2,1,9,4,2)) (.leaf (2,4,2,11,2))))) (.node 8135 (.node 7285 (.leaf (2,4,3,1,3)) (.leaf (1,3,1,5,3))) (.node 12464 (.leaf (2,1,3,10,3)) (.node 13829 (.leaf (2,4,5,10,5)) (.leaf (2,4,8,5,6)))))) (.node 18470 (.node 16550 (.node 15629 (.leaf (1,4,6,8,6)) (.leaf (2,4,7,3,7))) (.node 17444 (.leaf (2,1,3,9,7)) (.node 17650 (.leaf (2,4,7,1,8)) (.leaf (1,3,10,2,8))))) (.node 22379 (.node 19000 (.leaf (2,1,10,7,8)) (.node 19034 (.leaf (1,3,1,11,8)) (.leaf (2,4,3,11,8)))) (.node 23455 (.leaf (2,4,6,5,10)) (.node 24325 (.leaf (1,3,1,12,10)) (.leaf (1,3,4,4,11))))))) (.node 35173 (.node 30220 (.node 28739 (.node 28106 (.leaf (2,4,9,2,12)) (.leaf (2,3,3,1,13))) (.node 29165 (.leaf (2,4,1,5,13)) (.node 29804 (.leaf (2,1,8,7,13)) (.leaf (2,4,6,11,13))))) (.node 31541 (.node 30494 (.leaf (1,3,1,1,14)) (.leaf (2,4,8,2,14))) (.node 33404 (.leaf (2,3,1,9,14)) (.node 33860 (.leaf (2,4,4,7,15)) (.leaf (2,1,2,10,15)))))) (.node 38234 (.node 35624 (.node 35300 (.leaf (1,4,1,5,16)) (.leaf (2,1,10,5,16))) (.node 35714 (.leaf (2,4,9,7,16)) (.node 37034 (.leaf (2,4,4,8,16)) (.leaf (2,4,4,3,17))))) (.node 39155 (.node 38810 (.leaf (2,4,7,10,17)) (.node 38899 (.leaf (2,1,2,1,18)) (.leaf (1,1,8,1,18)))) (.node 39881 (.leaf (2,1,3,3,18)) (.node 40495 (.leaf (2,3,7,7,18)) (.leaf (1,3,4,11,18))))))))

set_option maxRecDepth 100000 in
private def t3 : Tree :=
  (.node 27749 (.node 15704 (.node 13070 (.leaf (2,3,2,12,1)) (.node 14909 (.leaf (2,1,2,1,6)) (.leaf (2,4,3,12,6)))) (.node 19115 (.leaf (2,4,1,4,7)) (.node 24941 (.leaf (2,1,9,11,8)) (.leaf (2,3,1,8,11))))) (.node 33719 (.node 28466 (.leaf (2,4,1,12,12)) (.node 29984 (.leaf (2,3,5,3,13)) (.leaf (2,4,7,12,13)))) (.node 34514 (.leaf (2,4,3,9,15)) (.node 38246 (.leaf (2,4,1,1,16)) (.leaf (2,3,8,10,17))))))

set_option maxRecDepth 100000 in
private def t4 : Tree :=
  (.node 28604 (.node 18764 (.leaf (2,4,1,8,6)) (.node 23546 (.leaf (2,4,7,9,8)) (.leaf (2,3,7,12,10)))) (.node 35036 (.node 32060 (.leaf (2,4,3,4,13)) (.leaf (2,1,3,12,14))) (.node 37805 (.leaf (2,3,3,4,16)) (.leaf (2,1,1,8,17)))))

set_option maxRecDepth 100000 in
private def t5 : Tree :=
  (.node 22709 (.node 12671 (.node 5255 (.node 4664 (.node 3989 (.leaf (2,4,5,5,1)) (.node 4079 (.leaf (2,4,1,11,1)) (.leaf (2,4,7,11,1)))) (.node 4919 (.node 4814 (.leaf (2,4,2,2,2)) (.leaf (2,4,1,3,2))) (.node 5204 (.leaf (2,4,8,3,2)) (.leaf (2,4,5,5,2))))) (.node 9494 (.node 8159 (.node 8144 (.leaf (2,1,9,5,2)) (.leaf (2,4,3,10,3))) (.node 8210 (.leaf (2,4,4,10,3)) (.leaf (2,1,8,10,3)))) (.node 11939 (.node 11639 (.leaf (2,4,5,5,4)) (.leaf (2,4,5,5,5))) (.node 11984 (.leaf (2,4,3,7,5)) (.leaf (2,4,6,7,5)))))) (.node 17474 (.node 14549 (.node 13424 (.leaf (2,3,8,11,5)) (.node 13676 (.leaf (2,4,3,3,6)) (.leaf (2,3,9,4,6)))) (.node 16454 (.node 16436 (.leaf (2,4,1,10,6)) (.leaf (2,3,6,8,7))) (.node 16484 (.leaf (2,4,7,8,7)) (.leaf (2,4,9,8,7))))) (.node 21764 (.node 17939 (.node 17564 (.leaf (2,4,9,1,8)) (.leaf (2,4,4,2,8))) (.node 19099 (.leaf (2,4,7,4,8)) (.leaf (1,1,8,11,8)))) (.node 22309 (.node 21824 (.leaf (2,4,9,1,10)) (.leaf (2,4,2,2,10))) (.node 22364 (.leaf (1,1,2,5,10)) (.leaf (2,4,5,5,10))))))) (.node 34514 (.node 29264 (.node 25160 (.node 22814 (.leaf (2,4,6,7,10)) (.node 23969 (.leaf (2,4,2,8,10)) (.leaf (2,4,2,2,11)))) (.node 27125 (.node 25934 (.leaf (2,1,5,9,11)) (.leaf (2,4,1,1,12))) (.node 29159 (.leaf (2,1,4,8,12)) (.leaf (2,4,7,7,13))))) (.node 31784 (.node 30659 (.node 30404 (.leaf (2,4,3,8,13)) (.leaf (2,4,2,2,14))) (.node 31289 (.leaf (2,4,8,3,14)) (.leaf (2,4,6,7,14)))) (.node 32909 (.node 32149 (.leaf (2,4,6,10,14)) (.leaf (1,1,9,12,14))) (.node 33754 (.leaf (2,4,4,4,15)) (.leaf (1,1,6,9,15)))))) (.node 37439 (.node 36269 (.node 34949 (.node 34634 (.leaf (2,4,1,1,16)) (.leaf (2,4,9,1,16))) (.node 35579 (.leaf (2,4,8,3,16)) (.leaf (2,4,6,7,16)))) (.node 36779 (.node 36710 (.leaf (2,4,8,11,16)) (.leaf (2,1,5,1,17))) (.node 37094 (.leaf (2,4,9,1,17)) (.leaf (2,4,8,3,17))))) (.node 39269 (.node 39065 (.node 38939 (.leaf (2,4,9,5,17)) (.leaf (2,4,10,1,18))) (.node 39104 (.leaf (2,1,8,2,18)) (.leaf (2,4,10,2,18)))) (.node 39929 (.node 39599 (.leaf (2,4,10,3,18)) (.leaf (2,4,10,5,18))) (.node 40589 (.leaf (2,4,10,7,18)) (.leaf (2,4,10,11,18))))))))

set_option maxRecDepth 100000 in
private def t6 : Tree :=
  (.node 15974 (.node 7159 (.node 6914 (.leaf (2,4,4,7,1)) (.leaf (2,4,9,2,3))) (.node 12110 (.leaf (1,1,4,4,3)) (.leaf (2,1,4,8,5)))) (.node 34094 (.node 24401 (.leaf (2,4,8,5,7)) (.leaf (2,3,9,4,11))) (.node 36686 (.leaf (2,4,6,11,15)) (.leaf (2,3,3,1,17)))))

set_option maxRecDepth 100000 in
private def t7 : Tree :=
  (.node 27614 (.node 14639 (.node 9524 (.leaf (1,1,10,1,1)) (.node 11909 (.leaf (2,4,7,5,4)) (.leaf (2,4,1,7,5)))) (.node 17969 (.leaf (2,4,7,10,6)) (.node 23984 (.leaf (2,4,9,4,8)) (.leaf (2,4,3,2,11))))) (.node 30446 (.node 28294 (.leaf (2,4,3,11,12)) (.node 29279 (.leaf (1,1,5,2,13)) (.leaf (2,4,4,8,13)))) (.node 33029 (.leaf (2,3,5,2,14)) (.node 35510 (.leaf (2,4,1,5,15)) (.leaf (2,1,2,7,16))))))

set_option maxRecDepth 100000 in
private def t8 : Tree :=
  (.node 17096 (.node 7289 (.node 5534 (.node 3064 (.node 2711 (.leaf (2,4,10,1,1)) (.leaf (2,3,4,3,1))) (.node 4589 (.leaf (1,1,6,5,1)) (.leaf (2,4,8,1,2)))) (.node 6431 (.node 5609 (.leaf (2,4,5,7,2)) (.leaf (2,4,10,7,2))) (.node 6959 (.leaf (2,3,10,12,2)) (.node 7069 (.leaf (2,4,1,3,3)) (.leaf (1,1,9,3,3)))))) (.node 14269 (.node 9956 (.node 8540 (.leaf (2,4,1,5,3)) (.leaf (2,1,8,12,3))) (.node 11219 (.leaf (2,3,3,8,4)) (.node 11324 (.leaf (2,4,10,2,5)) (.leaf (2,4,6,3,5))))) (.node 15703 (.node 14959 (.leaf (1,1,5,8,6)) (.leaf (1,1,7,12,6))) (.node 16229 (.leaf (1,4,1,4,7)) (.node 16889 (.leaf (2,4,3,7,7)) (.leaf (2,4,3,11,7))))))) (.node 26639 (.node 22693 (.node 21989 (.node 17861 (.leaf (2,3,6,12,7)) (.leaf (2,3,2,4,8))) (.node 22109 (.leaf (2,4,2,3,10)) (.node 22174 (.leaf (2,4,10,3,10)) (.leaf (1,1,4,4,10))))) (.node 24794 (.node 23585 (.leaf (1,4,5,7,10)) (.leaf (2,1,10,12,10))) (.node 25228 (.leaf (2,4,2,7,11)) (.node 25265 (.leaf (1,4,9,9,11)) (.leaf (2,1,1,10,11)))))) (.node 35999 (.node 30299 (.node 29300 (.leaf (2,4,4,5,12)) (.leaf (2,1,6,8,13))) (.node 30359 (.leaf (2,4,6,1,14)) (.node 32624 (.leaf (2,4,10,1,14)) (.leaf (2,4,7,2,15))))) (.node 39305 (.node 38150 (.leaf (2,4,1,10,16)) (.leaf (2,1,2,10,17))) (.node 40129 (.leaf (2,1,2,4,18)) (.node 40181 (.leaf (1,1,2,9,18)) (.leaf (2,3,5,9,18))))))))

set_option maxRecDepth 100000 in
private def t9 : Tree :=
  (.node 32831 (.node 19169 (.leaf (2,1,10,1,7)) (.node 32084 (.leaf (2,4,1,12,8)) (.leaf (2,4,4,12,14)))) (.node 38504 (.node 36419 (.leaf (2,3,10,3,15)) (.leaf (2,4,7,12,16))) (.node 40039 (.leaf (2,4,3,12,17)) (.leaf (1,1,7,8,18)))))

set_option maxRecDepth 100000 in
private def t10 : Tree :=
  (.node 15904 (.node 11579 (.leaf (2,4,7,10,4)) (.leaf (2,4,1,5,5))) (.node 25469 (.leaf (1,1,4,5,7)) (.node 36463 (.leaf (2,4,3,11,11)) (.leaf (1,4,10,12,16)))))

set_option maxRecDepth 100000 in
private def t11 : Tree :=
  (.leaf (2,1,3,8,5))

set_option maxRecDepth 100000 in
private def t12 : Tree :=
  (.node 27103 (.node 13498 (.node 8465 (.leaf (1,1,3,7,2)) (.leaf (2,1,3,12,3))) (.node 17111 (.leaf (1,4,8,3,6)) (.node 21853 (.leaf (2,3,7,12,7)) (.leaf (1,4,4,2,10))))) (.node 37894 (.node 29728 (.leaf (1,4,2,8,12)) (.node 37378 (.leaf (1,4,1,11,13)) (.leaf (1,4,5,5,17)))) (.node 39395 (.leaf (1,1,7,8,17)) (.node 40196 (.leaf (2,1,8,4,18)) (.leaf (2,3,6,9,18))))))

set_option maxRecDepth 100000 in
private def t13 : Tree :=
  (.node 23330 (.node 18080 (.leaf (2,1,1,9,3)) (.leaf (2,1,6,5,8))) (.node 40340 (.leaf (2,1,4,11,10)) (.leaf (2,1,5,10,18))))

set_option maxRecDepth 100000 in
private def t14 : Tree :=
  (.node 17375 (.node 7940 (.node 7345 (.leaf (1,3,6,8,2)) (.leaf (1,3,5,5,3))) (.node 10970 (.leaf (2,1,1,9,3)) (.node 14845 (.leaf (2,1,5,1,5)) (.leaf (1,3,10,11,6))))) (.node 28360 (.node 26510 (.leaf (2,1,3,1,8)) (.leaf (2,1,7,4,12))) (.node 32150 (.leaf (1,3,9,2,13)) (.node 34885 (.leaf (2,1,9,12,14)) (.leaf (1,3,4,3,16))))))

set_option maxRecDepth 100000 in
private def t15 : Tree :=
  (.leaf (2,1,8,4,8))

set_option maxRecDepth 100000 in
private def t16 : Tree :=
  (.node 14105 (.node 8845 (.leaf (1,3,8,10,3)) (.node 11045 (.leaf (1,3,6,1,4)) (.leaf (2,1,10,1,5)))) (.node 22165 (.node 18760 (.leaf (2,1,5,7,6)) (.leaf (1,3,7,9,8))) (.node 39850 (.leaf (1,3,3,4,10)) (.leaf (1,3,5,7,18)))))

set_option maxRecDepth 100000 in
private def t17 : Tree :=
  (.node 26159 (.node 15614 (.leaf (2,4,8,1,3)) (.leaf (2,4,6,3,7))) (.node 33374 (.leaf (2,4,5,2,12)) (.leaf (2,4,2,7,15))))

set_option maxRecDepth 100000 in
private def t18 : Tree :=
  (.node 34195 (.leaf (2,1,3,10,13)) (.leaf (1,3,2,12,15)))

set_option maxRecDepth 100000 in
private def t19 : Tree :=
  (.node 17051 (.node 12400 (.node 4010 (.node 2801 (.leaf (2,1,8,3,1)) (.leaf (2,3,10,3,1))) (.node 8435 (.leaf (2,1,3,11,1)) (.node 10220 (.leaf (2,1,1,12,3)) (.leaf (2,1,10,9,4))))) (.node 13724 (.node 13064 (.leaf (1,3,1,10,5)) (.node 13184 (.leaf (2,4,1,1,6)) (.leaf (2,4,9,1,6)))) (.node 14644 (.leaf (2,4,1,5,6)) (.node 16330 (.leaf (1,1,8,10,6)) (.leaf (1,3,10,7,7)))))) (.node 31633 (.node 23204 (.node 18341 (.leaf (2,3,3,12,7)) (.node 18434 (.leaf (2,3,1,7,8)) (.leaf (2,4,7,7,8)))) (.node 27295 (.leaf (2,4,6,10,10)) (.node 28439 (.leaf (1,3,4,9,12)) (.leaf (2,4,3,3,13))))) (.node 36869 (.node 31979 (.leaf (1,4,7,9,14)) (.node 35294 (.leaf (2,4,8,11,14)) (.leaf (2,4,9,5,16)))) (.node 39011 (.leaf (2,4,4,2,17)) (.node 39875 (.leaf (2,3,4,2,18)) (.leaf (2,1,7,7,18)))))))

set_option maxRecDepth 100000 in
private def t20 : Tree :=
  (.node 22634 (.node 11669 (.leaf (2,4,3,2,2)) (.leaf (2,4,7,5,5))) (.node 34736 (.leaf (2,4,1,7,10)) (.node 37655 (.leaf (2,3,5,2,16)) (.leaf (2,1,2,7,17)))))

set_option maxRecDepth 100000 in
private def t21 : Tree :=
  (.node 16004 (.node 6929 (.leaf (2,4,10,7,1)) (.leaf (2,4,10,2,3))) (.node 27554 (.leaf (2,4,10,5,7)) (.node 34154 (.leaf (2,4,10,10,12)) (.leaf (2,4,10,11,15)))))

set_option maxRecDepth 100000 in
private def t22 : Tree :=
  (.node 24770 (.node 12401 (.node 8966 (.leaf (2,1,10,12,2)) (.node 9491 (.leaf (2,3,3,2,4)) (.leaf (2,3,5,5,4)))) (.node 15269 (.node 14720 (.leaf (2,3,1,10,5)) (.leaf (2,1,2,11,6))) (.node 23960 (.leaf (2,4,5,1,7)) (.leaf (2,1,2,2,11))))) (.node 39074 (.node 31640 (.leaf (2,1,1,7,11)) (.node 38894 (.leaf (2,1,8,9,14)) (.leaf (2,4,7,1,18)))) (.node 39539 (.node 39179 (.leaf (2,4,8,2,18)) (.leaf (2,4,4,3,18))) (.node 39914 (.leaf (2,4,6,5,18)) (.leaf (2,4,9,7,18))))))

set_option maxRecDepth 100000 in
private def t23 : Tree :=
  (.node 27590 (.node 14606 (.leaf (2,4,1,3,1)) (.node 19046 (.leaf (2,3,5,10,6)) (.leaf (2,3,4,11,8)))) (.node 28820 (.leaf (2,1,2,11,12)) (.node 35224 (.leaf (2,1,7,5,13)) (.leaf (1,1,5,5,16)))))

set_option maxRecDepth 100000 in
private def t24 : Tree :=
  (.leaf (2,3,1,2,10))

set_option maxRecDepth 100000 in
private def t25 : Tree :=
  (.node 18394 (.node 17384 (.leaf (2,3,5,11,2)) (.leaf (2,4,3,1,8))) (.node 22310 (.leaf (1,1,5,7,8)) (.node 37079 (.leaf (2,1,2,5,10)) (.leaf (2,4,7,3,17)))))

set_option maxRecDepth 100000 in
private def t26 : Tree :=
  (.node 38834 (.node 26126 (.node 10153 (.leaf (1,1,7,10,1)) (.node 23201 (.leaf (1,4,5,9,4)) (.leaf (2,3,6,10,10)))) (.node 31970 (.node 29729 (.leaf (2,3,3,2,12)) (.leaf (2,4,1,11,13))) (.node 33350 (.leaf (2,1,8,11,14)) (.leaf (2,1,1,7,15))))) (.node 39839 (.node 39224 (.node 39089 (.leaf (2,4,3,1,18)) (.leaf (2,4,9,2,18))) (.node 39569 (.leaf (2,4,7,3,18)) (.leaf (2,4,8,5,18)))) (.node 40304 (.node 40019 (.leaf (2,4,4,7,18)) (.leaf (2,4,5,8,18))) (.node 40529 (.leaf (2,4,2,10,18)) (.leaf (2,4,6,11,18))))))

set_option maxRecDepth 100000 in
private def t27 : Tree :=
  (.leaf (1,1,6,12,2))

set_option maxRecDepth 100000 in
private def t28 : Tree :=
  (.leaf (2,1,5,7,1))

set_option maxRecDepth 100000 in
private def t29 : Tree :=
  (.leaf (1,4,2,11,12))

set_option maxRecDepth 100000 in
private def t30 : Tree :=
  (.node 15598 (.leaf (2,3,6,2,6)) (.node 27020 (.leaf (1,4,5,3,7)) (.leaf (2,1,8,7,12))))

set_option maxRecDepth 100000 in
private def t31 : Tree :=
  (.node 5630 (.leaf (1,3,5,3,1)) (.node 15920 (.leaf (2,1,1,8,2)) (.leaf (2,1,5,5,7))))

set_option maxRecDepth 100000 in
private def t32 : Tree :=
  (.leaf (1,3,3,1,10))

set_option maxRecDepth 100000 in
private def t33 : Tree :=
  (.node 37865 (.leaf (1,3,5,9,2)) (.leaf (2,1,5,8,17)))

set_option maxRecDepth 100000 in
private def t34 : Tree :=
  (.leaf (1,3,9,11,17))

set_option maxRecDepth 100000 in
private def t35 : Tree :=
  (.leaf (2,4,10,12,18))

set_option maxRecDepth 100000 in
private def tree (r : ℕ) : Tree :=
  if r < 462968972850605487726216422914611666280373111850525667327093865346827818121 then
    if r < 20139309548697 then
      if r < 7327657 then
        if r < 93131 then
          if r < 11 then
            if r < 3 then
              .nil
            else
              .nil
          else
            if r < 33 then
              t0
            else
              t1
        else
          if r < 1024441 then
            if r < 279393 then
              t2
            else
              t3
          else
            if r < 3073323 then
              t4
            else
              .nil
      else
        if r < 682432024067 then
          if r < 80604227 then
            if r < 21982971 then
              t5
            else
              .nil
          else
            if r < 241812681 then
              t6
            else
              .nil
        else
          if r < 6713103182899 then
            if r < 2047296072201 then
              t7
            else
              .nil
          else
            if r < 7506752264737 then
              t8
            else
              t9
    else
      if r < 49191317529892137643 then
        if r < 625198012526566769 then
          if r < 73844135011889 then
            if r < 22520256794211 then
              .nil
            else
              .nil
          else
            if r < 221532405035667 then
              t10
            else
              t11
        else
          if r < 6877178137792234459 then
            if r < 1875594037579700307 then
              t12
            else
              t13
          else
            if r < 20631534413376703377 then
              .nil
            else
              .nil
      else
        if r < 4581236592876384670830233 then
          if r < 541104492828813514073 then
            if r < 147573952589676412929 then
              t14
            else
              .nil
          else
            if r < 1623313478486440542219 then
              t15
            else
              .nil
        else
          if r < 50393602521640231379132563 then
            if r < 13743709778629154012490699 then
              t16
            else
              t17
          else
            if r < 151180807564920694137397689 then
              t18
            else
              .nil
  else
    if r < 9323875455680641250622659240863817566203992187891183579779429511598580233143001708538337 then
      if r < 3392477834691549256375423854885214578701039995663287359869050652065740289249072497 then
        if r < 43116763410549739677430261682460699092357428279751305923839578773615421529426851 then
          if r < 5092658701356660364988380652060728329084104230355782340598032518815105999331 then
            if r < 1388906918551816463178649268743834998841119335551577001981281596040483454363 then
              t19
            else
              t20
          else
            if r < 15277976104069981094965141956182184987252312691067347021794097556445317997993 then
              t21
            else
              .nil
        else
          if r < 474284397516047136451732878507067690015931711077264365162235366509769636823695361 then
            if r < 129350290231649219032290785047382097277072284839253917771518736320846264588280553 then
              t22
            else
              .nil
          else
            if r < 1422853192548141409355198635521203070047795133231793095486706099529308910471086083 then
              .nil
            else
              .nil
      else
        if r < 315944853222658673795499599029314918929006555836117615111964556277534458878055370718107 then
          if r < 37317256181607041820129662403737360365711439952296160958559557172723143181739797467 then
            if r < 10177433504074647769126271564655643736103119986989862079607151956197220867747217491 then
              t23
            else
              .nil
          else
            if r < 111951768544821125460388987211212081097134319856888482875678671518169429545219392401 then
              t24
            else
              .nil
        else
          if r < 3107958485226880416874219746954605855401330729297061193259809837199526744381000569512779 then
            if r < 947834559667976021386498797087944756787019667508352845335893668832603376634166112154321 then
              t25
            else
              .nil
          else
            if r < 3475393385449245411750495589322464108219072114197293766231610119052879047658609077899177 then
              t26
            else
              t27
    else
      if r < 22774053749982146874871294448310146278572548927848715532218598372223972545150649490194301628803 then
        if r < 289447281687664600103912959253629397919381332150164605989479349948229125230946964039294621049 then
          if r < 34187543337495684585616417216500664409414638022267673125857908209194794188191006264640569 then
            if r < 10426180156347736235251486767967392324657216342591881298694830357158637142975827233697531 then
              t28
            else
              .nil
          else
            if r < 102562630012487053756849251649501993228243914066803019377573724627584382564573018793921707 then
              t29
            else
              .nil
        else
          if r < 3183920098564310601143042551789923377113194653651810665884272849430520377540416604432240831539 then
            if r < 868341845062993800311738877760888193758143996450493817968438049844687375692840892117883863147 then
              t30
            else
              .nil
          else
            if r < 9551760295692931803429127655369770131339583960955431997652818548291561132621249813296722494617 then
              .nil
            else
              .nil
      else
        if r < 2120970399789587320603638523265572233069740054199478726231050285003590787102425137671285504992052193 then
          if r < 250514591249803615623584238931411609064298038206335870854404582094463697996657144392137317916833 then
            if r < 68322161249946440624613883344930438835717646783546146596655795116671917635451948470582904886409 then
              t31
            else
              .nil
          else
            if r < 751543773749410846870752716794234827192894114619007612563213746283391093989971433176411953750499 then
              t32
            else
              .nil
        else
          if r < 23330674397685460526640023755921294563767140596194265988541553135039498658126676514384140554912574123 then
            if r < 6362911199368761961810915569796716699209220162598436178693150855010772361307275413013856514976156579 then
              t33
            else
              .nil
          else
            if r < 69992023193056381579920071267763883691301421788582797965624659405118495974380029543152421664737722369 then
              t34
            else
              t35

private theorem mem_divisors {ι : Type*} [DecidableEq ι] (pos : Fin primes.length → ι) (i : ι) :
    tokenMultiplier primes pos i ∈ divisors := by
  let flags : Fin 6 → Bool := fun j => decide (pos j = i)
  have enumerated : ∀ b : Fin 6 → Bool,
      (∏ j : Fin 6, if b j then primes[j] else 1) ∈ divisors := by decide +kernel
  simpa [tokenMultiplier, flags] using enumerated flags

set_option maxRecDepth 8192 in
private theorem divisors_quot : ∀ r ∈ divisors, ∀ d ∈ divisors, d ∣ r → r / d ∈ divisors := by
  decide +kernel

/-- A reachable pair: the unused product and the residues.  Once the product is one,
every state other than `base` is allowed. -/
private def allowed (r : ℕ) (s : State) : Prop :=
  r ∈ divisors ∧ (if r = 1 then s ≠ base else s ∈ (tree r).toList)

private def closedRow (r : ℕ) (s : State) : Bool :=
  divisors.all fun d =>
    !(decide (d ∣ r) && live (advance d s)) ||
      (if r / d = 1 then decide (advance d s ≠ base) else (tree (r / d)).mem (advance d s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s2 : ((tree 11).toList).all (closedRow 11) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s3 : ((tree 33).toList).all (closedRow 33) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : ((tree 93131).toList).all (closedRow 93131) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s5 : ((tree 279393).toList).all (closedRow 279393) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : ((tree 1024441).toList).all (closedRow 1024441) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : ((tree 7327657).toList).all (closedRow 7327657) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : ((tree 80604227).toList).all (closedRow 80604227) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : ((tree 682432024067).toList).all (closedRow 682432024067) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : ((tree 6713103182899).toList).all (closedRow 6713103182899) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s15 : ((tree 7506752264737).toList).all (closedRow 7506752264737) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : ((tree 73844135011889).toList).all (closedRow 73844135011889) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s19 : ((tree 221532405035667).toList).all (closedRow 221532405035667) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : ((tree 625198012526566769).toList).all (closedRow 625198012526566769) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s21 : ((tree 1875594037579700307).toList).all (closedRow 1875594037579700307) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : ((tree 49191317529892137643).toList).all (closedRow 49191317529892137643) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : ((tree 541104492828813514073).toList).all (closedRow 541104492828813514073) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : ((tree 4581236592876384670830233).toList).all (closedRow 4581236592876384670830233) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s29 : ((tree 13743709778629154012490699).toList).all (closedRow 13743709778629154012490699) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : ((tree 50393602521640231379132563).toList).all (closedRow 50393602521640231379132563) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : ((tree 462968972850605487726216422914611666280373111850525667327093865346827818121).toList).all (closedRow 462968972850605487726216422914611666280373111850525667327093865346827818121) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s33 : ((tree 1388906918551816463178649268743834998841119335551577001981281596040483454363).toList).all (closedRow 1388906918551816463178649268743834998841119335551577001981281596040483454363) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s34 : ((tree 5092658701356660364988380652060728329084104230355782340598032518815105999331).toList).all (closedRow 5092658701356660364988380652060728329084104230355782340598032518815105999331) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : ((tree 43116763410549739677430261682460699092357428279751305923839578773615421529426851).toList).all (closedRow 43116763410549739677430261682460699092357428279751305923839578773615421529426851) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : ((tree 3392477834691549256375423854885214578701039995663287359869050652065740289249072497).toList).all (closedRow 3392477834691549256375423854885214578701039995663287359869050652065740289249072497) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : ((tree 37317256181607041820129662403737360365711439952296160958559557172723143181739797467).toList).all (closedRow 37317256181607041820129662403737360365711439952296160958559557172723143181739797467) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : ((tree 315944853222658673795499599029314918929006555836117615111964556277534458878055370718107).toList).all (closedRow 315944853222658673795499599029314918929006555836117615111964556277534458878055370718107) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s46 : ((tree 3107958485226880416874219746954605855401330729297061193259809837199526744381000569512779).toList).all (closedRow 3107958485226880416874219746954605855401330729297061193259809837199526744381000569512779) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s47 : ((tree 3475393385449245411750495589322464108219072114197293766231610119052879047658609077899177).toList).all (closedRow 3475393385449245411750495589322464108219072114197293766231610119052879047658609077899177) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : ((tree 9323875455680641250622659240863817566203992187891183579779429511598580233143001708538337).toList).all (closedRow 9323875455680641250622659240863817566203992187891183579779429511598580233143001708538337) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : ((tree 34187543337495684585616417216500664409414638022267673125857908209194794188191006264640569).toList).all (closedRow 34187543337495684585616417216500664409414638022267673125857908209194794188191006264640569) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s52 : ((tree 289447281687664600103912959253629397919381332150164605989479349948229125230946964039294621049).toList).all (closedRow 289447281687664600103912959253629397919381332150164605989479349948229125230946964039294621049) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : ((tree 22774053749982146874871294448310146278572548927848715532218598372223972545150649490194301628803).toList).all (closedRow 22774053749982146874871294448310146278572548927848715532218598372223972545150649490194301628803) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : ((tree 250514591249803615623584238931411609064298038206335870854404582094463697996657144392137317916833).toList).all (closedRow 250514591249803615623584238931411609064298038206335870854404582094463697996657144392137317916833) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : ((tree 2120970399789587320603638523265572233069740054199478726231050285003590787102425137671285504992052193).toList).all (closedRow 2120970399789587320603638523265572233069740054199478726231050285003590787102425137671285504992052193) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s62 : ((tree 23330674397685460526640023755921294563767140596194265988541553135039498658126676514384140554912574123).toList).all (closedRow 23330674397685460526640023755921294563767140596194265988541553135039498658126676514384140554912574123) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : ((tree 69992023193056381579920071267763883691301421788582797965624659405118495974380029543152421664737722369).toList).all (closedRow 69992023193056381579920071267763883691301421788582797965624659405118495974380029543152421664737722369) = true := by decide +kernel

private theorem closed {r : ℕ} (hr : r ∈ divisors) (h1 : r ≠ 1) :
    ((tree r).toList).all (closedRow r) = true := by
  simp only [divisors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · rfl
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6
  · rfl
  · exact s8
  · rfl
  · exact s10
  · rfl
  · exact s12
  · rfl
  · exact s14
  · exact s15
  · rfl
  · rfl
  · exact s18
  · exact s19
  · exact s20
  · exact s21
  · rfl
  · rfl
  · exact s24
  · rfl
  · exact s26
  · rfl
  · exact s28
  · exact s29
  · exact s30
  · rfl
  · exact s32
  · exact s33
  · exact s34
  · rfl
  · exact s36
  · rfl
  · rfl
  · rfl
  · exact s40
  · rfl
  · exact s42
  · rfl
  · exact s44
  · rfl
  · exact s46
  · exact s47
  · exact s48
  · rfl
  · exact s50
  · rfl
  · exact s52
  · rfl
  · rfl
  · rfl
  · exact s56
  · rfl
  · exact s58
  · rfl
  · exact s60
  · rfl
  · exact s62
  · exact s63

private theorem next_mem {r d : ℕ} {s : State} (h : allowed r s)
    (hd : d ∈ divisors) (hdiv : d ∣ r) (hl : live (advance d s) = true) :
    allowed (r / d) (advance d s) := by
  obtain ⟨hr, hs⟩ := h
  refine ⟨divisors_quot r hr d hd hdiv, ?_⟩
  by_cases h1 : r = 1
  · subst h1
    have hd1 : d = 1 := Nat.dvd_one.mp hdiv
    subst hd1
    simp only [if_true] at hs
    simpa using unit_ne s hs
  · simp only [h1, if_false] at hs
    have H := List.all_eq_true.mp (List.all_eq_true.mp (closed hr h1) s hs) d hd
    simp only [hdiv, hl, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at H
    by_cases hq : r / d = 1
    · simp only [hq, if_true, decide_eq_true_eq] at H ⊢
      exact H
    · simp only [hq, if_false] at H ⊢
      exact Tree.mem_toList _ _ H

set_option maxRecDepth 8192 in
private theorem initial : allowed total base := by
  unfold allowed
  decide +kernel

private theorem final_bad : ¬ allowed 1 base := by
  simp [allowed]

private theorem quietBlock (pos : Fin primes.length → Fin 335) :
    ∃ t : ℕ, t < 7 ∧ ∀ j : Fin primes.length, (pos j).val / 17 ≠ t := by
  let used := Finset.univ.image (fun i : Fin primes.length => (pos i).val / 17)
  have size : used.card ≤ 6 := (Finset.card_image_le.trans (by decide))
  by_contra! h
  have sub : Finset.range 7 ⊆ used := by
    intro t ht
    obtain ⟨j,hj⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have := Finset.card_le_card sub
  simp at this
  omega

theorem obstruction (primes_prime : ∀ p ∈ primes, Nat.Prime p) (d : Fin 335 → ℕ) (hprod : (∏ i, d i) = total)
    (xs : ∀ q ∈ ({3,5,11,13,19} : Finset ℕ), ∃ x : Fin 335 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i+1) + 1 = (d i : ZMod q) * x i)) : False := by
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes primes_prime d (hprod.trans (by decide +kernel))
  obtain ⟨t, ht, hquiet⟩ := quietBlock pos
  let s : Fin 335 := ⟨17*t, by omega⟩
  let idx (j : ℕ) : Fin 335 := ⟨(17*t+j)%335, Nat.mod_lt _ (by decide)⟩
  have quiet (j : ℕ) (hj : j < 17) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 17*t+j := by
        change ((17*t+j)%335) = _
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
      change (17*t+(i+1))%335 = ((17*t+i)%335+1)%335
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
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k 335, d (idx j)
  have rzero : rem 0 = total := by
    change (∏ j ∈ Finset.Ico 0 335, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin 335, d (s+j) := by rfl
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  have trace (k : ℕ) (hk : k ≤ 335) : allowed (rem k) (X k) := by
    induction k with
    | zero => simpa [rzero,seed] using initial
    | succ k ih =>
      have hk' : k < 335 := by omega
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
  have last := trace 335 (by omega)
  have endx : X 335 = X 0 := by simp [X,idx]
  have endr : rem 335 = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact final_bad last

end Case335

namespace Case355

private abbrev primes : List ℕ := [3, 11, 56409643, 13952598148481, 15524635883992211, 182013944029916253984850599290949064721089587458906809918552581277361]
private abbrev total : ℕ := 2^355+1

private def divisors : List ℕ := [1, 3, 11, 33, 56409643, 169228929, 620506073, 1861518219, 13952598148481, 41857794445443, 153478579633291, 460435738899873, 15524635883992211, 46573907651976633, 170770994723914321, 512312984171742963, 787061080478274202283, 2361183241434822606849, 8657671885261016225113, 25973015655783048675339, 875739167920990037290673, 2627217503762970111872019, 9633130847130890410197403, 28899392541392671230592209, 216609005890831415905225481491, 649827017672494247715676444473, 2382699064799145574957480296401, 7148097194397436724872440889203, 12218836692886697144398291245410417713, 36656510078660091433194873736231253139, 134407203621753668588381203699514594843, 403221610865261005765143611098543784529, 182013944029916253984850599290949064721089587458906809918552581277361, 546041832089748761954551797872847194163268762376720429755657743832083, 2002153384329078793833356592200439711931985462047974909104078394050971, 6006460152987236381500069776601319135795956386143924727312235182152913, 10267341603749557207182749714338489872100558199574210317774410186584417992123, 30802024811248671621548249143015469616301674598722630953323230559753253976369, 112940757641245129279010246857723388593106140195316313495518512052428597913353, 338822272923735387837030740573170165779318420585948940486555536157285793740059, 2539567418469533889022513809890299171848753214652071273741918951941950354521838641, 7618702255408601667067541429670897515546259643956213821225756855825851063565515923, 27935241603164872779247651908793290890336285361172784011161108471361453899740225051, 83805724809494618337742955726379872671008856083518352033483325414084361699220675153, 2825700206873787739518020588428884805267388658778188469876811095496889531366554635171, 8477100620621363218554061765286654415802165976334565409630433286490668594099663905513, 31082702275611665134698226472717732857941275246560073168644922050465784845032100986881, 93248106826834995404094679418153198573823825739680219505934766151397354535096302960643, 143256091450298013056161622978481645447183818833625709762336922213979576222300353442415163, 429768274350894039168484868935444936341551456500877129287010766641938728666901060327245489, 1575817005953278143617777852763298099919022007169882807385706144353775338445303887866566793, 4727451017859834430853333558289894299757066021509648422157118433061326015335911663599700379, 159396739894776512443988533459923322753257913783926427772467167875418446074824649109991353953, 478190219684329537331965600379769968259773741351779283317401503626255338224473947329974061859, 1753364138842541636883873868059156550285837051623190705497138846629602906823071140209904893483, 5260092416527624910651621604177469650857511154869572116491416539888808720469213420629714680449, 39425859474589589483650532377446896266713401236598370332470456933186498152039581976415023042825251, 118277578423768768450951597132340688800140203709795110997411370799559494456118745929245069128475753, 433684454220485484320155856151915858933847413602582073657175026265051479672435401740565253471077761, 1301053362661456452960467568455747576801542240807746220971525078795154439017306205221695760413233283, 2223998657929766314289280868171720669863335747072272604836449783647925213176712541158805869682546120295393, 6671995973789298942867842604515162009590007241216817814509349350943775639530137623476417609047638360886179, 24463985237227429457182089549888927368496693217794998653200947620127177344943837952746864566508007323249323, 73391955711682288371546268649666782105490079653384995959602842860381532034831513858240593699524021969747969]

set_option maxRecDepth 100000 in
private def t0 : Tree :=
  (.node 23285 (.node 11915 (.node 6725 (.node 4286 (.node 2795 (.node 2465 (.node 2441 (.leaf (2,3,5,1,1)) (.node 2456 (.leaf (2,3,8,1,1)) (.leaf (2,3,9,1,1)))) (.node 2510 (.leaf (2,1,10,1,1)) (.node 2621 (.leaf (2,1,2,2,1)) (.leaf (2,3,9,2,1))))) (.node 3356 (.node 2840 (.leaf (2,1,10,3,1)) (.node 3341 (.leaf (2,1,2,4,1)) (.leaf (2,3,2,7,1)))) (.node 4025 (.node 3710 (.leaf (2,3,3,7,1)) (.leaf (2,1,5,9,1))) (.node 4046 (.leaf (2,1,4,11,1)) (.leaf (2,3,5,11,1)))))) (.node 5471 (.node 4721 (.node 4565 (.leaf (2,3,10,12,1)) (.node 4646 (.leaf (2,1,7,1,2)) (.leaf (2,3,1,2,2)))) (.node 5036 (.node 4766 (.leaf (2,3,6,2,2)) (.leaf (2,3,9,2,2))) (.node 5195 (.leaf (2,3,5,4,2)) (.leaf (2,1,5,5,2))))) (.node 5996 (.node 5660 (.leaf (2,3,1,7,2)) (.node 5855 (.leaf (2,1,3,8,2)) (.leaf (2,1,5,9,2)))) (.node 6656 (.node 6095 (.leaf (2,3,3,10,2)) (.leaf (2,1,10,10,2))) (.node 6680 (.leaf (2,3,3,1,3)) (.leaf (2,1,5,1,3))))))) (.node 9401 (.node 7610 (.node 7205 (.node 7091 (.leaf (2,1,8,1,3)) (.node 7130 (.leaf (2,3,10,3,3)) (.leaf (2,1,2,4,3)))) (.node 7220 (.leaf (2,1,7,4,3)) (.node 7346 (.leaf (2,1,8,4,3)) (.leaf (2,3,5,5,3))))) (.node 8231 (.node 7820 (.leaf (2,1,1,7,3)) (.node 8006 (.leaf (2,1,4,8,3)) (.leaf (2,3,5,9,3)))) (.node 8555 (.node 8435 (.leaf (2,3,9,10,3)) (.leaf (2,1,1,12,3))) (.node 8831 (.leaf (2,1,9,12,3)) (.leaf (2,3,5,1,4)))))) (.node 10676 (.node 9866 (.node 9791 (.leaf (2,3,10,4,4)) (.node 9806 (.leaf (2,3,3,7,4)) (.leaf (2,3,4,7,4)))) (.node 10586 (.node 10196 (.leaf (2,3,8,7,4)) (.leaf (2,3,8,9,4))) (.node 10601 (.leaf (2,3,1,12,4)) (.leaf (2,3,2,12,4))))) (.node 11150 (.node 10691 (.leaf (2,3,7,12,4)) (.node 11075 (.leaf (2,3,8,12,4)) (.leaf (2,1,1,2,5)))) (.node 11480 (.node 11291 (.leaf (2,1,6,2,5)) (.leaf (2,3,4,3,5))) (.node 11501 (.leaf (2,1,6,4,5)) (.leaf (2,3,7,4,5)))))))) (.node 16970 (.node 14591 (.node 13316 (.node 12401 (.node 12125 (.leaf (2,1,2,7,5)) (.node 12206 (.leaf (2,1,5,8,5)) (.leaf (2,3,10,8,5)))) (.node 13130 (.leaf (2,3,1,10,5)) (.node 13235 (.leaf (2,1,6,1,6)) (.leaf (2,1,2,2,6))))) (.node 13805 (.node 13571 (.leaf (2,3,7,2,6)) (.node 13655 (.leaf (2,3,2,4,6)) (.leaf (2,1,8,4,6)))) (.node 14291 (.node 14246 (.leaf (2,1,7,5,6)) (.leaf (2,3,3,8,6))) (.node 14306 (.leaf (2,3,6,8,6)) (.leaf (2,3,7,8,6)))))) (.node 16361 (.node 15251 (.node 14825 (.leaf (2,3,4,10,6)) (.node 14900 (.leaf (2,1,9,11,6)) (.leaf (2,1,3,12,6)))) (.node 15410 (.node 15401 (.leaf (2,3,4,1,7)) (.leaf (2,3,3,2,7))) (.node 15611 (.leaf (2,1,4,2,7)) (.leaf (2,3,6,3,7))))) (.node 16586 (.node 16400 (.leaf (2,3,1,8,7)) (.node 16571 (.leaf (2,1,4,8,7)) (.leaf (2,3,4,9,7)))) (.node 16805 (.node 16601 (.leaf (2,3,5,9,7)) (.leaf (2,3,6,9,7))) (.node 16955 (.leaf (2,1,9,10,7)) (.leaf (2,1,8,11,7))))))) (.node 18701 (.node 17450 (.node 17051 (.node 16985 (.leaf (2,1,9,11,7)) (.node 17015 (.leaf (2,1,10,11,7)) (.leaf (2,1,1,12,7)))) (.node 17126 (.node 17105 (.leaf (2,3,3,12,7)) (.leaf (2,1,7,12,7))) (.node 17420 (.leaf (2,3,8,12,7)) (.leaf (2,1,6,1,8))))) (.node 17690 (.node 17480 (.leaf (2,1,8,1,8)) (.node 17675 (.leaf (2,1,10,1,8)) (.leaf (2,1,1,3,8)))) (.node 18470 (.node 18416 (.leaf (2,1,2,3,8)) (.leaf (2,3,6,7,8))) (.node 18590 (.leaf (2,1,10,7,8)) (.leaf (2,1,7,8,8)))))) (.node 22001 (.node 18845 (.node 18761 (.leaf (2,3,3,9,8)) (.node 18836 (.leaf (2,3,7,9,8)) (.leaf (2,3,1,10,8)))) (.node 19046 (.node 18866 (.leaf (2,1,2,10,8)) (.leaf (2,3,3,10,8))) (.node 19235 (.leaf (2,3,4,11,8)) (.leaf (2,1,6,12,8))))) (.node 22805 (.node 22670 (.leaf (2,3,3,3,10)) (.node 22730 (.leaf (2,1,4,7,10)) (.leaf (2,1,8,7,10)))) (.node 23081 (.node 22826 (.leaf (2,1,2,8,10)) (.leaf (2,3,3,8,10))) (.node 23261 (.leaf (2,3,9,9,10)) (.leaf (2,3,10,10,10))))))))) (.node 32696 (.node 28421 (.node 25715 (.node 24461 (.node 24200 (.node 24011 (.leaf (2,1,1,11,10)) (.node 24110 (.leaf (2,3,5,2,11)) (.leaf (2,1,1,3,11)))) (.node 24230 (.leaf (2,1,7,3,11)) (.node 24395 (.leaf (2,1,9,3,11)) (.leaf (2,1,9,4,11))))) (.node 25070 (.node 24476 (.leaf (2,3,2,5,11)) (.node 24950 (.leaf (2,3,3,5,11)) (.leaf (2,1,2,8,11)))) (.node 25625 (.node 25475 (.leaf (2,1,10,8,11)) (.leaf (2,1,4,11,11))) (.node 25670 (.leaf (2,1,3,12,11)) (.leaf (2,1,6,12,11)))))) (.node 27440 (.node 26690 (.node 26306 (.leaf (2,1,9,12,11)) (.node 26480 (.leaf (2,3,4,3,12)) (.leaf (2,1,5,4,12)))) (.node 27155 (.node 26945 (.leaf (2,1,8,5,12)) (.leaf (2,1,3,7,12))) (.node 27410 (.leaf (2,1,6,8,12)) (.leaf (2,1,1,10,12))))) (.node 27665 (.node 27515 (.leaf (2,1,3,10,12)) (.node 27611 (.leaf (2,1,8,10,12)) (.leaf (2,3,3,11,12)))) (.node 28196 (.node 27686 (.leaf (2,1,7,11,12)) (.leaf (2,3,8,11,12))) (.node 28241 (.leaf (2,3,9,1,13)) (.leaf (2,3,1,2,13))))))) (.node 30476 (.node 29471 (.node 28595 (.node 28505 (.leaf (2,3,2,3,13)) (.node 28565 (.leaf (2,1,8,3,13)) (.leaf (2,1,1,4,13)))) (.node 28796 (.leaf (2,1,3,4,13)) (.node 28820 (.leaf (2,3,5,5,13)) (.leaf (2,1,7,5,13))))) (.node 29771 (.node 29666 (.leaf (2,3,6,9,13)) (.node 29720 (.leaf (2,3,8,10,13)) (.leaf (2,1,1,11,13)))) (.node 30215 (.node 29981 (.leaf (2,3,4,11,13)) (.leaf (2,3,7,12,13))) (.node 30236 (.leaf (2,1,1,1,14)) (.leaf (2,3,2,1,14)))))) (.node 31496 (.node 31211 (.node 30755 (.leaf (2,3,7,2,14)) (.node 30791 (.leaf (2,1,4,4,14)) (.leaf (2,3,6,4,14)))) (.node 31346 (.node 31226 (.leaf (2,3,1,7,14)) (.leaf (2,3,2,7,14))) (.node 31406 (.leaf (2,3,10,7,14)) (.leaf (2,3,3,8,14))))) (.node 31766 (.node 31700 (.leaf (2,3,9,8,14)) (.node 31721 (.leaf (2,1,1,10,14)) (.leaf (2,3,2,10,14)))) (.node 32150 (.node 32000 (.leaf (2,3,5,10,14)) (.leaf (2,1,10,11,14))) (.node 32450 (.leaf (2,1,9,12,14)) (.leaf (2,1,7,1,15)))))))) (.node 36875 (.node 34235 (.node 33905 (.node 33140 (.node 32981 (.leaf (2,3,1,3,15)) (.node 33020 (.leaf (2,3,9,4,15)) (.leaf (2,1,1,5,15)))) (.node 33626 (.leaf (2,1,9,5,15)) (.node 33851 (.leaf (2,3,8,8,15)) (.leaf (2,3,1,10,15))))) (.node 33986 (.node 33926 (.leaf (2,1,5,10,15)) (.node 33956 (.leaf (2,3,6,10,15)) (.leaf (2,3,8,10,15)))) (.node 34211 (.node 34016 (.leaf (2,3,10,10,15)) (.leaf (2,3,1,11,15))) (.node 34226 (.leaf (2,3,3,12,15)) (.leaf (2,3,4,12,15)))))) (.node 35765 (.node 34970 (.node 34736 (.leaf (2,1,5,12,15)) (.node 34910 (.leaf (2,3,5,2,16)) (.leaf (2,1,6,3,16)))) (.node 35525 (.node 34976 (.leaf (2,1,10,3,16)) (.leaf (2,3,10,3,16))) (.node 35756 (.leaf (2,1,3,7,16)) (.leaf (2,3,7,8,16))))) (.node 36170 (.node 35990 (.leaf (2,1,8,8,16)) (.node 36035 (.leaf (2,1,1,10,16)) (.leaf (2,1,4,10,16)))) (.node 36401 (.node 36230 (.leaf (2,1,2,11,16)) (.leaf (2,1,6,11,16))) (.node 36785 (.leaf (2,3,6,12,16)) (.leaf (2,1,10,1,17))))))) (.node 39071 (.node 37676 (.node 37061 (.node 36956 (.leaf (2,1,5,2,17)) (.node 37001 (.leaf (2,3,10,2,17)) (.leaf (2,3,2,3,17)))) (.node 37196 (.node 37121 (.leaf (2,3,6,3,17)) (.leaf (2,3,10,3,17))) (.node 37655 (.leaf (2,3,4,4,17)) (.leaf (2,1,2,7,17))))) (.node 38165 (.node 37706 (.leaf (2,3,3,7,17)) (.node 37871 (.leaf (2,3,5,7,17)) (.leaf (2,3,5,8,17)))) (.node 38570 (.node 38486 (.leaf (2,1,3,10,17)) (.leaf (2,3,2,12,17))) (.node 38810 (.leaf (2,1,8,12,17)) (.leaf (2,1,2,1,18)))))) (.node 40166 (.node 39380 (.node 39191 (.leaf (2,3,8,2,18)) (.node 39296 (.leaf (2,3,5,3,18)) (.leaf (2,3,1,4,18)))) (.node 39971 (.node 39905 (.leaf (2,1,7,4,18)) (.leaf (2,1,9,7,18))) (.node 40061 (.leaf (2,3,2,8,18)) (.leaf (2,3,8,8,18))))) (.node 40610 (.node 40355 (.leaf (2,3,4,9,18)) (.node 40400 (.leaf (2,1,6,10,18)) (.leaf (2,1,9,10,18)))) (.node 40655 (.node 40646 (.leaf (2,1,1,12,18)) (.leaf (2,3,3,12,18))) (.node 40736 (.leaf (2,1,4,12,18)) (.leaf (2,3,9,12,18))))))))))

set_option maxRecDepth 100000 in
private def t1 : Tree :=
  (.node 22844 (.node 12469 (.node 6884 (.node 4154 (.node 2954 (.node 2639 (.node 2459 (.leaf (1,1,3,1,1)) (.leaf (2,4,9,1,1))) (.node 2698 (.leaf (2,4,10,2,1)) (.leaf (1,4,3,3,1)))) (.node 3419 (.node 3359 (.leaf (2,4,9,4,1)) (.leaf (2,4,3,7,1))) (.node 4079 (.leaf (2,4,7,7,1)) (.leaf (2,4,7,11,1))))) (.node 6224 (.node 5969 (.node 4679 (.leaf (2,4,1,12,1)) (.leaf (2,4,3,2,2))) (.node 5983 (.leaf (2,4,1,10,2)) (.leaf (1,4,2,10,2)))) (.node 6269 (.node 6254 (.leaf (2,4,7,11,2)) (.leaf (2,4,9,11,2))) (.node 6839 (.leaf (2,4,10,11,2)) (.leaf (2,4,4,2,3)))))) (.node 9185 (.node 7424 (.node 7084 (.node 7064 (.leaf (2,4,7,2,3)) (.leaf (2,4,8,3,3))) (.node 7289 (.leaf (1,1,10,3,3)) (.leaf (2,4,1,5,3)))) (.node 8159 (.node 7700 (.leaf (2,4,10,5,3)) (.leaf (2,1,7,7,3))) (.node 8474 (.leaf (2,4,4,10,3)) (.leaf (2,4,3,12,3))))) (.node 11194 (.node 10349 (.node 9374 (.leaf (2,1,7,3,4)) (.leaf (2,4,8,4,4))) (.node 10535 (.leaf (2,4,7,10,4)) (.leaf (2,1,9,11,4)))) (.node 11669 (.node 11579 (.leaf (1,1,9,2,5)) (.leaf (2,4,1,5,5))) (.node 12104 (.leaf (2,4,7,5,5)) (.node 12449 (.leaf (2,4,3,8,5)) (.leaf (2,4,4,10,5)))))))) (.node 16484 (.node 14309 (.node 13694 (.node 13154 (.node 12509 (.leaf (1,1,6,10,5)) (.leaf (2,4,8,10,5))) (.node 13679 (.leaf (2,4,7,1,6)) (.leaf (2,4,9,4,6)))) (.node 14264 (.node 14234 (.leaf (2,4,10,4,6)) (.leaf (2,4,2,8,6))) (.node 14294 (.leaf (2,4,4,8,6)) (.leaf (2,4,6,8,6))))) (.node 14998 (.node 14555 (.node 14479 (.leaf (2,4,7,8,6)) (.leaf (1,1,8,9,6))) (.node 14984 (.leaf (2,1,2,10,6)) (.leaf (2,4,8,12,6)))) (.node 15869 (.node 15344 (.leaf (1,4,9,12,6)) (.leaf (2,4,10,1,7))) (.node 15914 (.leaf (2,4,1,5,7)) (.node 15989 (.leaf (2,4,4,5,7)) (.leaf (2,4,9,5,7))))))) (.node 18860 (.node 17354 (.node 16994 (.node 16889 (.leaf (2,4,9,8,7)) (.leaf (2,4,3,11,7))) (.node 17114 (.leaf (2,4,10,11,7)) (.leaf (2,4,7,12,7)))) (.node 17684 (.node 17489 (.leaf (2,4,1,1,8)) (.leaf (2,4,10,1,8))) (.node 18464 (.leaf (2,4,1,3,8)) (.leaf (2,4,9,7,8))))) (.node 22334 (.node 22004 (.node 21973 (.leaf (2,1,3,10,8)) (.leaf (1,4,1,3,10))) (.node 22079 (.leaf (2,4,3,3,10)) (.leaf (2,4,8,3,10)))) (.node 22394 (.node 22349 (.leaf (2,4,3,5,10)) (.leaf (2,4,4,5,10))) (.node 22439 (.leaf (2,4,7,5,10)) (.node 22634 (.leaf (2,4,10,5,10)) (.leaf (2,4,1,7,10))))))))) (.node 31799 (.node 27524 (.node 27059 (.node 25019 (.node 23315 (.node 22969 (.leaf (2,4,4,8,10)) (.leaf (1,1,2,9,10))) (.node 24028 (.leaf (2,1,3,11,10)) (.leaf (1,4,6,2,11)))) (.node 25469 (.node 25064 (.leaf (2,4,6,8,11)) (.leaf (2,4,9,8,11))) (.node 25484 (.leaf (2,4,3,11,11)) (.leaf (2,4,4,11,11))))) (.node 27329 (.node 27134 (.node 27118 (.leaf (2,4,10,7,12)) (.leaf (1,4,3,8,12))) (.node 27224 (.leaf (2,4,4,8,12)) (.leaf (2,4,10,8,12)))) (.node 27494 (.node 27449 (.leaf (2,4,6,9,12)) (.leaf (2,4,3,10,12))) (.node 27509 (.leaf (2,4,6,10,12)) (.leaf (2,4,7,10,12)))))) (.node 30358 (.node 29504 (.node 28454 (.node 27869 (.leaf (2,4,8,10,12)) (.leaf (2,4,9,12,12))) (.node 29360 (.leaf (2,4,4,3,13)) (.leaf (2,1,10,8,13)))) (.node 30224 (.node 29969 (.leaf (2,4,8,9,13)) (.leaf (2,4,6,12,13))) (.node 30344 (.leaf (2,4,1,1,14)) (.leaf (2,4,9,1,14))))) (.node 30479 (.node 30419 (.node 30389 (.leaf (1,4,10,1,14)) (.leaf (2,4,1,2,14))) (.node 30434 (.leaf (2,4,3,2,14)) (.leaf (2,4,4,2,14)))) (.node 30829 (.node 30524 (.leaf (2,4,7,2,14)) (.leaf (2,4,10,2,14))) (.node 30929 (.leaf (1,1,9,4,14)) (.node 31453 (.leaf (2,4,4,5,14)) (.leaf (1,4,6,8,14)))))))) (.node 35534 (.node 34049 (.node 33823 (.node 32834 (.node 32599 (.leaf (2,4,7,10,14)) (.leaf (1,1,6,2,15))) (.node 32969 (.leaf (2,4,10,3,15)) (.leaf (2,4,8,4,15)))) (.node 33989 (.node 33944 (.leaf (1,4,10,9,15)) (.leaf (2,4,7,10,15))) (.node 34019 (.leaf (2,4,10,10,15)) (.leaf (2,4,1,11,15))))) (.node 34559 (.node 34139 (.node 34124 (.leaf (2,4,3,11,15)) (.leaf (2,4,8,11,15))) (.node 34229 (.leaf (2,4,9,11,15)) (.leaf (2,4,4,12,15)))) (.node 34783 (.node 34769 (.leaf (2,4,4,1,16)) (.leaf (2,4,7,2,16))) (.node 35135 (.leaf (1,4,8,2,16)) (.node 35504 (.leaf (2,1,10,4,16)) (.leaf (2,4,1,7,16))))))) (.node 37019 (.node 36194 (.node 35638 (.node 35594 (.leaf (2,4,3,7,16)) (.leaf (2,4,7,7,16))) (.node 35639 (.leaf (1,4,10,7,16)) (.leaf (2,4,10,7,16)))) (.node 36929 (.node 36650 (.leaf (2,4,3,11,16)) (.leaf (2,1,1,1,17))) (.node 36989 (.leaf (2,4,8,2,17)) (.leaf (2,4,1,3,17))))) (.node 38924 (.node 37319 (.node 37124 (.leaf (2,4,3,3,17)) (.leaf (2,4,10,3,17))) (.node 37679 (.leaf (2,4,1,5,17)) (.leaf (2,4,3,7,17)))) (.node 39134 (.node 38984 (.leaf (2,4,9,1,18)) (.leaf (2,4,2,2,18))) (.node 39239 (.leaf (2,4,1,3,18)) (.node 39869 (.leaf (2,4,8,3,18)) (.leaf (2,4,6,7,18))))))))))

set_option maxRecDepth 100000 in
private def t2 : Tree :=
  (.node 22960 (.node 11545 (.node 6655 (.node 5065 (.node 3875 (.node 3415 (.node 3335 (.leaf (1,3,6,1,1)) (.leaf (2,1,2,7,1))) (.node 3670 (.leaf (1,3,7,7,1)) (.leaf (1,3,2,9,1)))) (.node 4615 (.node 3985 (.leaf (2,1,5,10,1)) (.leaf (1,3,1,11,1))) (.node 4760 (.leaf (1,3,10,1,2)) (.leaf (2,1,9,2,2))))) (.node 5830 (.node 5485 (.node 5095 (.leaf (1,3,7,4,2)) (.leaf (1,3,9,4,2))) (.node 5815 (.leaf (1,3,2,7,2)) (.leaf (1,3,2,9,2)))) (.node 5935 (.node 5875 (.leaf (1,3,3,9,2)) (.leaf (1,3,6,9,2))) (.node 6235 (.leaf (1,3,10,9,2)) (.node 6625 (.leaf (1,3,8,11,2)) (.leaf (1,3,1,1,3))))))) (.node 8770 (.node 7010 (.node 6745 (.node 6670 (.leaf (1,3,3,1,3)) (.leaf (1,3,4,1,3))) (.node 6955 (.leaf (1,3,9,1,3)) (.leaf (1,3,1,3,3)))) (.node 7885 (.node 7660 (.leaf (2,1,5,3,3)) (.leaf (1,3,4,7,3))) (.node 8035 (.leaf (1,3,8,8,3)) (.node 8165 (.leaf (1,3,7,9,3)) (.leaf (2,1,5,10,3)))))) (.node 10145 (.node 9295 (.node 9160 (.leaf (1,3,1,1,4)) (.leaf (1,3,5,3,4))) (.node 9835 (.leaf (1,3,3,4,4)) (.leaf (1,3,6,7,4)))) (.node 10930 (.node 10465 (.leaf (2,1,5,9,4)) (.leaf (1,3,4,11,4))) (.node 11365 (.leaf (1,3,2,1,5)) (.node 11530 (.leaf (1,3,9,3,5)) (.leaf (1,3,9,4,5)))))))) (.node 15865 (.node 13445 (.node 11665 (.node 11620 (.node 11605 (.leaf (1,3,10,4,5)) (.leaf (1,3,3,5,5))) (.node 11635 (.leaf (1,3,4,5,5)) (.leaf (1,3,5,5,5)))) (.node 12620 (.node 11935 (.leaf (1,3,7,5,5)) (.leaf (1,3,3,7,5))) (.node 12820 (.leaf (2,1,5,11,5)) (.node 13120 (.leaf (1,3,7,12,5)) (.leaf (1,3,5,1,6)))))) (.node 14125 (.node 13475 (.node 13465 (.leaf (2,1,5,3,6)) (.leaf (1,3,6,3,6))) (.node 14080 (.leaf (2,1,7,3,6)) (.leaf (1,3,3,7,6)))) (.node 14665 (.node 14605 (.leaf (1,3,6,7,6)) (.leaf (1,3,5,10,6))) (.node 14800 (.leaf (1,3,9,10,6)) (.node 15605 (.leaf (1,3,7,11,6)) (.leaf (2,1,6,3,7))))))) (.node 17815 (.node 16540 (.node 15985 (.node 15910 (.leaf (1,3,1,5,7)) (.leaf (1,3,4,5,7))) (.node 16450 (.leaf (1,3,9,5,7)) (.leaf (1,3,7,8,7)))) (.node 16720 (.node 16645 (.leaf (1,3,2,9,7)) (.leaf (1,3,9,9,7))) (.node 17395 (.leaf (1,3,3,10,7)) (.node 17485 (.leaf (1,3,4,1,8)) (.leaf (1,3,10,1,8)))))) (.node 18100 (.node 17950 (.node 17890 (.leaf (1,3,10,3,8)) (.leaf (1,3,4,4,8))) (.node 17965 (.leaf (1,3,8,4,8)) (.leaf (1,3,9,4,8)))) (.node 18550 (.node 18400 (.leaf (1,3,7,5,8)) (.leaf (1,3,5,7,8))) (.node 19015 (.leaf (1,3,4,8,8)) (.node 22000 (.leaf (1,3,2,11,8)) (.leaf (1,3,3,3,10))))))))) (.node 33445 (.node 27425 (.node 25015 (.node 23905 (.node 23425 (.node 23230 (.leaf (1,3,1,9,10)) (.leaf (1,3,8,10,10))) (.node 23830 (.leaf (1,3,10,11,10)) (.leaf (1,3,4,1,11)))) (.node 24815 (.node 24550 (.leaf (1,3,9,1,11)) (.leaf (1,3,8,5,11))) (.node 24895 (.leaf (2,1,4,7,11)) (.node 24940 (.leaf (1,3,9,7,11)) (.leaf (1,3,1,8,11)))))) (.node 26365 (.node 25045 (.node 25030 (.leaf (1,3,6,8,11)) (.leaf (1,3,7,8,11))) (.node 25180 (.leaf (1,3,8,8,11)) (.leaf (1,3,6,9,11)))) (.node 26975 (.node 26500 (.leaf (1,3,8,3,12)) (.leaf (1,3,6,4,12))) (.node 27085 (.leaf (2,1,5,7,12)) (.node 27205 (.leaf (1,3,1,8,12)) (.leaf (1,3,9,8,12))))))) (.node 28790 (.node 27850 (.node 27620 (.node 27535 (.leaf (2,1,2,10,12)) (.leaf (1,3,9,10,12))) (.node 27805 (.leaf (2,1,4,11,12)) (.leaf (1,3,5,12,12)))) (.node 28360 (.node 27880 (.leaf (1,3,8,12,12)) (.leaf (1,3,10,12,12))) (.node 28465 (.leaf (1,3,9,2,13)) (.node 28655 (.leaf (1,3,5,3,13)) (.leaf (2,1,7,4,13)))))) (.node 30655 (.node 30565 (.node 29300 (.leaf (2,1,5,5,13)) (.leaf (2,1,6,8,13))) (.node 30580 (.leaf (1,3,2,3,14)) (.leaf (1,3,3,3,14)))) (.node 31660 (.node 31405 (.leaf (1,3,8,3,14)) (.leaf (1,3,3,8,14))) (.node 31720 (.leaf (1,3,9,9,14)) (.node 31930 (.leaf (1,3,2,10,14)) (.leaf (1,3,5,11,14)))))))) (.node 37885 (.node 35870 (.node 34735 (.node 34070 (.node 33965 (.leaf (1,3,7,7,15)) (.leaf (2,1,9,10,15))) (.node 34100 (.leaf (2,1,5,11,15)) (.leaf (2,1,7,11,15)))) (.node 35230 (.node 35210 (.leaf (1,3,5,2,16)) (.leaf (2,1,4,5,16))) (.node 35575 (.leaf (1,3,5,5,16)) (.node 35720 (.leaf (1,3,6,7,16)) (.leaf (2,1,5,8,16)))))) (.node 36880 (.node 36370 (.node 35935 (.leaf (2,1,4,9,16)) (.leaf (1,3,8,9,16))) (.node 36445 (.leaf (1,3,4,12,16)) (.leaf (1,3,9,12,16)))) (.node 37100 (.node 37000 (.leaf (1,3,5,2,17)) (.leaf (1,3,2,3,17))) (.node 37150 (.leaf (2,1,9,3,17)) (.node 37345 (.leaf (1,3,1,4,17)) (.leaf (1,3,3,5,17))))))) (.node 39310 (.node 38575 (.node 38185 (.node 38110 (.leaf (1,3,6,8,17)) (.leaf (1,3,10,9,17))) (.node 38465 (.leaf (1,3,4,10,17)) (.leaf (2,1,1,12,17)))) (.node 39170 (.node 38885 (.leaf (1,3,8,12,17)) (.leaf (2,1,7,1,18))) (.node 39215 (.leaf (2,1,4,3,18)) (.node 39295 (.leaf (2,1,7,3,18)) (.leaf (1,3,1,4,18)))))) (.node 40375 (.node 39515 (.node 39430 (.leaf (1,3,2,4,18)) (.leaf (1,3,10,4,18))) (.node 39595 (.leaf (2,1,5,5,18)) (.leaf (1,3,10,5,18)))) (.node 40420 (.node 40405 (.leaf (1,3,7,10,18)) (.leaf (1,3,9,10,18))) (.node 40525 (.leaf (1,3,10,10,18)) (.node 40675 (.leaf (1,3,6,11,18)) (.leaf (1,3,5,12,18))))))))))

set_option maxRecDepth 100000 in
private def t3 : Tree :=
  (.node 25979 (.node 14144 (.node 9494 (.node 5609 (.node 4154 (.node 2624 (.leaf (2,4,8,1,1)) (.node 3059 (.leaf (2,4,9,2,1)) (.leaf (2,4,5,5,1)))) (.node 4994 (.node 4919 (.leaf (2,4,1,12,1)) (.leaf (2,4,8,3,2))) (.node 5519 (.leaf (2,4,2,4,2)) (.leaf (2,4,4,7,2))))) (.node 6149 (.node 5969 (.leaf (2,4,10,7,2)) (.node 6104 (.leaf (2,4,1,10,2)) (.leaf (2,4,10,10,2)))) (.node 7394 (.node 7034 (.leaf (2,4,2,11,2)) (.leaf (2,4,6,3,3))) (.node 8474 (.leaf (2,4,8,5,3)) (.leaf (2,4,3,12,3)))))) (.node 12299 (.node 11204 (.node 10184 (.leaf (2,4,5,5,4)) (.node 10229 (.leaf (2,4,7,9,4)) (.leaf (2,4,10,9,4)))) (.node 12074 (.node 11984 (.leaf (2,4,9,2,5)) (.leaf (2,4,6,7,5))) (.node 12209 (.leaf (2,4,1,8,5)) (.leaf (2,4,10,8,5))))) (.node 13439 (.node 12464 (.leaf (2,4,5,9,5)) (.node 13394 (.leaf (2,4,5,10,5)) (.leaf (2,4,1,3,6)))) (.node 13514 (.node 13484 (.leaf (2,4,4,3,6)) (.leaf (2,4,7,3,6))) (.node 14114 (.leaf (2,4,9,3,6)) (.leaf (2,4,5,7,6))))))) (.node 19184 (.node 17444 (.node 15374 (.node 14309 (.leaf (2,4,7,7,6)) (.node 14984 (.leaf (2,4,7,8,6)) (.leaf (2,4,8,12,6)))) (.node 16934 (.node 16214 (.leaf (2,4,1,2,7)) (.leaf (2,4,2,7,7))) (.node 17114 (.leaf (2,4,6,11,7)) (.leaf (2,4,7,12,7))))) (.node 17639 (.node 17609 (.leaf (2,4,7,1,8)) (.node 17624 (.leaf (2,4,7,2,8)) (.leaf (2,4,8,2,8)))) (.node 17819 (.node 17744 (.leaf (2,4,9,2,8)) (.leaf (2,4,5,3,8))) (.node 18134 (.leaf (2,4,10,3,8)) (.leaf (2,4,9,5,8)))))) (.node 22859 (.node 22109 (.node 21764 (.leaf (2,4,2,12,8)) (.node 22064 (.leaf (2,4,9,1,10)) (.leaf (2,4,7,3,10)))) (.node 22379 (.node 22199 (.leaf (2,4,10,3,10)) (.leaf (2,4,5,4,10))) (.node 22829 (.leaf (2,4,6,5,10)) (.leaf (2,4,3,8,10))))) (.node 23969 (.node 22874 (.leaf (2,4,5,8,10)) (.node 23429 (.leaf (2,4,6,8,10)) (.leaf (2,4,10,11,10)))) (.node 24419 (.node 24314 (.leaf (2,4,2,2,11)) (.leaf (2,4,3,4,11))) (.node 25964 (.leaf (2,4,10,4,11)) (.leaf (2,4,3,1,12)))))))) (.node 32504 (.node 29174 (.node 27869 (.node 26294 (.node 26024 (.leaf (2,4,4,1,12)) (.node 26279 (.leaf (2,4,7,1,12)) (.leaf (2,4,2,3,12)))) (.node 27149 (.node 26399 (.leaf (2,4,3,3,12)) (.leaf (2,4,10,3,12))) (.node 27449 (.leaf (2,4,5,8,12)) (.leaf (2,4,3,10,12))))) (.node 28289 (.node 28094 (.leaf (2,4,9,12,12)) (.node 28214 (.leaf (2,4,2,1,13)) (.leaf (2,4,10,1,13)))) (.node 29099 (.node 28619 (.leaf (2,4,4,2,13)) (.leaf (2,4,4,4,13))) (.node 29114 (.leaf (2,4,3,7,13)) (.leaf (2,4,4,7,13)))))) (.node 31394 (.node 30254 (.node 29189 (.leaf (2,4,8,7,13)) (.node 29969 (.leaf (2,4,9,7,13)) (.leaf (2,4,6,12,13)))) (.node 30494 (.node 30359 (.leaf (2,4,3,1,14)) (.leaf (2,4,10,1,14))) (.node 31019 (.leaf (2,4,8,2,14)) (.leaf (2,4,10,5,14))))) (.node 31769 (.node 31709 (.leaf (2,4,2,8,14)) (.node 31724 (.leaf (2,4,1,10,14)) (.leaf (2,4,2,10,14)))) (.node 32369 (.node 31814 (.leaf (2,4,5,10,14)) (.leaf (2,4,8,10,14))) (.node 32444 (.leaf (2,4,1,1,15)) (.leaf (2,4,6,1,15))))))) (.node 37394 (.node 35624 (.node 33869 (.node 32594 (.leaf (2,4,10,1,15)) (.node 33059 (.leaf (2,4,5,2,15)) (.leaf (2,4,3,5,15)))) (.node 34229 (.node 34019 (.leaf (2,4,2,10,15)) (.leaf (2,4,1,11,15))) (.node 34814 (.leaf (2,4,4,12,15)) (.leaf (2,4,10,2,16))))) (.node 36239 (.node 36074 (.leaf (2,4,9,7,16)) (.node 36179 (.leaf (2,4,6,10,16)) (.leaf (2,4,2,11,16)))) (.node 37034 (.node 36284 (.leaf (2,4,6,11,16)) (.leaf (2,4,9,11,16))) (.node 37364 (.leaf (2,4,4,3,17)) (.leaf (2,4,4,5,17)))))) (.node 39314 (.node 38414 (.node 37424 (.leaf (2,4,6,5,17)) (.node 37784 (.leaf (2,4,8,5,17)) (.leaf (2,4,10,7,17)))) (.node 39059 (.node 38534 (.leaf (2,4,8,11,17)) (.leaf (2,4,5,12,17))) (.node 39134 (.leaf (2,4,7,2,18)) (.leaf (2,4,1,3,18))))) (.node 40034 (.node 39509 (.leaf (2,4,2,4,18)) (.node 39824 (.leaf (2,4,4,5,18)) (.leaf (2,4,3,7,18)))) (.node 40394 (.node 40184 (.leaf (2,4,6,8,18)) (.leaf (2,4,5,9,18))) (.node 40574 (.leaf (2,4,8,10,18)) (.leaf (2,4,9,11,18)))))))))

set_option maxRecDepth 100000 in
private def t4 : Tree :=
  (.node 24770 (.node 15445 (.node 13715 (.node 8395 (.leaf (1,3,2,8,1)) (.leaf (1,3,9,11,3))) (.node 14390 (.leaf (2,1,1,5,6)) (.node 14680 (.leaf (2,1,2,9,6)) (.leaf (1,3,10,10,6))))) (.node 18035 (.node 15700 (.leaf (1,3,6,2,7)) (.leaf (1,3,1,4,7))) (.node 18535 (.leaf (2,1,3,5,8)) (.node 24220 (.leaf (1,3,3,8,8)) (.leaf (1,3,8,3,11)))))) (.node 32785 (.node 26035 (.node 25195 (.leaf (2,1,1,7,11)) (.leaf (1,3,7,9,11))) (.node 27770 (.leaf (1,3,8,1,12)) (.node 32570 (.leaf (2,1,3,12,12)) (.leaf (2,1,4,2,15))))) (.node 37265 (.node 34700 (.leaf (1,3,7,3,15)) (.leaf (2,1,3,2,16))) (.node 38845 (.leaf (2,1,9,4,17)) (.node 38900 (.leaf (1,3,4,1,18)) (.leaf (2,1,8,1,18)))))))

set_option maxRecDepth 100000 in
private def t5 : Tree :=
  (.node 24794 (.node 11324 (.node 7094 (.node 4064 (.node 2549 (.node 2474 (.leaf (2,4,7,1,1)) (.node 2519 (.leaf (2,4,10,1,1)) (.leaf (2,4,2,2,1)))) (.node 2570 (.leaf (2,4,4,2,1)) (.node 3869 (.leaf (2,1,6,2,1)) (.leaf (2,4,4,10,1))))) (.node 6074 (.node 4259 (.leaf (2,4,6,11,1)) (.node 4589 (.leaf (2,4,8,12,1)) (.leaf (2,4,8,1,2)))) (.node 6719 (.node 6704 (.leaf (2,4,8,10,2)) (.leaf (2,4,6,1,3))) (.node 7004 (.leaf (2,4,7,1,3)) (.leaf (2,4,4,3,3)))))) (.node 8519 (.node 7904 (.node 7349 (.leaf (2,4,10,3,3)) (.node 7409 (.leaf (2,4,5,5,3)) (.leaf (2,4,9,5,3)))) (.node 8450 (.node 8129 (.leaf (2,4,9,8,3)) (.leaf (2,4,2,10,3))) (.node 8494 (.leaf (2,1,2,12,3)) (.leaf (1,1,5,12,3))))) (.node 9169 (.node 8998 (.leaf (2,4,6,12,3)) (.node 8999 (.leaf (1,4,5,2,4)) (.leaf (2,4,5,2,4)))) (.node 10309 (.node 10154 (.leaf (1,1,6,3,4)) (.leaf (2,4,5,9,4))) (.node 11240 (.leaf (1,1,5,10,4)) (.leaf (2,1,1,3,5))))))) (.node 16334 (.node 13799 (.node 13229 (.node 12149 (.leaf (2,4,6,3,5)) (.node 13079 (.leaf (2,4,6,8,5)) (.leaf (2,4,2,1,6)))) (.node 13499 (.node 13265 (.leaf (2,4,1,2,6)) (.leaf (2,1,4,2,6))) (.node 13619 (.leaf (2,4,8,3,6)) (.leaf (2,4,5,4,6))))) (.node 15554 (.node 14729 (.leaf (2,4,6,5,6)) (.node 14773 (.leaf (2,4,2,11,6)) (.leaf (1,4,5,11,6)))) (.node 15809 (.node 15584 (.leaf (2,4,2,3,7)) (.leaf (2,4,4,3,7))) (.node 16319 (.leaf (2,4,8,4,7)) (.leaf (2,4,9,7,7)))))) (.node 18718 (.node 17534 (.node 16964 (.leaf (2,4,10,7,7)) (.node 17039 (.leaf (2,4,8,11,7)) (.leaf (2,4,2,12,7)))) (.node 17819 (.node 17684 (.leaf (2,4,2,2,8)) (.leaf (2,4,1,3,8))) (.node 18440 (.leaf (2,4,10,3,8)) (.leaf (2,1,8,7,8))))) (.node 19094 (.node 18899 (.leaf (1,4,4,9,8)) (.node 19040 (.leaf (2,4,5,10,8)) (.leaf (2,1,4,11,8)))) (.node 23414 (.node 22684 (.leaf (2,4,7,11,8)) (.leaf (1,1,5,7,10))) (.node 24299 (.leaf (2,4,9,11,10)) (.leaf (2,4,2,4,11)))))))) (.node 33479 (.node 28769 (.node 26669 (.node 26143 (.node 25348 (.leaf (2,4,2,7,11)) (.node 26054 (.leaf (1,4,6,10,11)) (.leaf (2,4,9,1,12)))) (.node 26204 (.leaf (1,4,4,2,12)) (.node 26323 (.leaf (2,4,8,2,12)) (.leaf (1,4,5,3,12))))) (.node 27104 (.node 26729 (.leaf (2,4,6,5,12)) (.node 26924 (.leaf (2,4,10,5,12)) (.leaf (2,4,1,7,12)))) (.node 28214 (.node 27800 (.leaf (2,4,2,8,12)) (.leaf (2,1,5,12,12))) (.node 28469 (.leaf (2,4,10,1,13)) (.leaf (2,4,5,3,13)))))) (.node 31415 (.node 29744 (.node 29144 (.leaf (2,4,3,5,13)) (.node 29624 (.leaf (2,4,6,7,13)) (.leaf (2,4,5,10,13)))) (.node 30929 (.node 30824 (.leaf (2,4,2,11,13)) (.leaf (2,4,8,4,14))) (.node 31265 (.leaf (2,4,4,5,14)) (.leaf (2,1,5,7,14))))) (.node 32639 (.node 31924 (.leaf (2,1,4,8,14)) (.node 31964 (.leaf (1,1,5,11,14)) (.leaf (2,4,7,11,14)))) (.node 32864 (.node 32669 (.leaf (2,4,8,2,15)) (.leaf (2,4,10,2,15))) (.node 33419 (.leaf (2,4,1,4,15)) (.leaf (2,4,5,7,15))))))) (.node 37784 (.node 35204 (.node 34244 (.node 33764 (.leaf (2,4,9,7,15)) (.node 33929 (.leaf (2,4,6,9,15)) (.leaf (2,4,6,10,15)))) (.node 34814 (.node 34769 (.leaf (2,4,5,12,15)) (.leaf (2,4,7,2,16))) (.node 35173 (.leaf (2,4,10,2,16)) (.leaf (1,4,1,5,16))))) (.node 35690 (.node 35209 (.leaf (2,4,3,5,16)) (.node 35614 (.leaf (1,1,4,5,16)) (.leaf (1,1,9,7,16)))) (.node 36824 (.node 35789 (.leaf (2,1,3,8,16)) (.leaf (2,4,9,8,16))) (.node 37679 (.leaf (2,4,1,2,17)) (.leaf (2,4,3,7,17)))))) (.node 39523 (.node 38804 (.node 38189 (.leaf (2,4,10,7,17)) (.node 38359 (.leaf (2,4,4,10,17)) (.leaf (1,1,5,11,17)))) (.node 39164 (.node 39014 (.leaf (2,4,1,1,18)) (.leaf (2,4,4,2,18))) (.node 39359 (.leaf (2,4,3,3,18)) (.leaf (2,4,5,4,18))))) (.node 39974 (.node 39584 (.leaf (1,4,5,5,18)) (.node 39884 (.leaf (2,4,9,5,18)) (.leaf (2,4,7,7,18)))) (.node 40454 (.node 40364 (.leaf (2,4,2,8,18)) (.leaf (2,4,6,10,18))) (.node 40559 (.leaf (2,4,1,11,18)) (.leaf (2,4,8,11,18)))))))))

set_option maxRecDepth 100000 in
private def t6 : Tree :=
  (.node 24164 (.node 14629 (.node 11374 (.node 11009 (.leaf (2,4,9,7,4)) (.leaf (2,4,7,1,5))) (.node 14570 (.leaf (1,1,10,3,5)) (.leaf (2,1,3,10,6)))) (.node 18859 (.node 16828 (.leaf (1,1,7,10,6)) (.leaf (1,4,10,10,7))) (.node 23818 (.leaf (1,1,3,10,8)) (.leaf (1,4,3,1,11))))) (.node 38939 (.node 36439 (.node 26464 (.leaf (2,4,4,3,11)) (.leaf (1,1,4,4,12))) (.node 38804 (.leaf (1,1,9,12,16)) (.leaf (2,4,1,1,18)))) (.node 40228 (.node 39164 (.leaf (2,4,10,1,18)) (.leaf (2,4,3,3,18))) (.node 40685 (.leaf (1,4,8,9,18)) (.leaf (2,1,6,12,18))))))

set_option maxRecDepth 100000 in
private def t7 : Tree :=
  (.node 23375 (.node 11996 (.node 10226 (.leaf (2,1,3,3,2)) (.leaf (2,3,10,9,4))) (.node 13241 (.leaf (2,3,7,7,5)) (.leaf (2,3,2,2,6)))) (.node 26990 (.node 24410 (.leaf (2,1,7,11,10)) (.leaf (2,1,10,4,11))) (.node 30296 (.leaf (2,1,6,7,12)) (.leaf (2,3,6,1,14)))))

set_option maxRecDepth 100000 in
private def t8 : Tree :=
  (.node 22679 (.node 13334 (.node 6719 (.node 4738 (.node 2894 (.node 2624 (.node 2534 (.leaf (2,4,8,1,1)) (.leaf (2,4,3,2,1))) (.node 2744 (.leaf (2,4,9,2,1)) (.leaf (2,4,6,3,1)))) (.node 3839 (.node 3509 (.leaf (2,4,5,4,1)) (.leaf (2,4,2,8,1))) (.node 3874 (.leaf (2,4,2,10,1)) (.leaf (1,1,5,10,1))))) (.node 5045 (.node 4804 (.node 4769 (.leaf (1,4,7,2,2)) (.leaf (2,4,9,2,2))) (.node 4904 (.leaf (1,1,1,3,2)) (.leaf (2,4,7,3,2)))) (.node 5714 (.node 5579 (.leaf (2,1,6,4,2)) (.leaf (2,4,8,7,2))) (.node 6208 (.leaf (2,4,6,8,2)) (.leaf (1,4,6,11,2)))))) (.node 9335 (.node 7184 (.node 7009 (.node 6959 (.leaf (2,4,7,1,3)) (.leaf (2,4,1,3,3))) (.node 7034 (.leaf (1,1,5,3,3)) (.leaf (2,4,6,3,3)))) (.node 7394 (.node 7379 (.leaf (2,4,5,4,3)) (.leaf (2,4,7,5,3))) (.node 7844 (.leaf (2,4,8,5,3)) (.leaf (2,4,5,8,3))))) (.node 11159 (.node 10318 (.node 9794 (.leaf (2,1,6,4,4)) (.leaf (2,4,3,7,4))) (.node 10484 (.leaf (1,4,5,10,4)) (.leaf (2,4,5,11,4)))) (.node 11429 (.node 11165 (.leaf (2,4,6,2,5)) (.leaf (2,1,7,2,5))) (.node 11684 (.leaf (2,4,2,4,5)) (.leaf (2,4,8,5,5))))))) (.node 16904 (.node 15425 (.node 14054 (.node 13634 (.node 13354 (.leaf (2,4,8,2,6)) (.leaf (1,1,10,2,6))) (.node 13799 (.leaf (2,4,6,4,6)) (.leaf (2,4,6,5,6)))) (.node 14834 (.node 14714 (.leaf (2,4,1,7,6)) (.leaf (2,4,1,11,6))) (.node 15299 (.leaf (2,4,9,11,6)) (.leaf (2,4,7,1,7))))) (.node 16229 (.node 15740 (.node 15584 (.leaf (2,1,5,2,7)) (.leaf (2,4,4,3,7))) (.node 16214 (.leaf (2,1,4,4,7)) (.leaf (2,4,2,7,7)))) (.node 16783 (.node 16579 (.leaf (2,4,3,7,7)) (.leaf (1,1,5,9,7))) (.node 16820 (.leaf (1,4,7,10,7)) (.leaf (2,1,10,10,7)))))) (.node 18599 (.node 18014 (.node 17074 (.node 16934 (.leaf (2,4,4,11,7)) (.leaf (2,4,6,11,7))) (.node 17885 (.leaf (1,1,5,12,7)) (.leaf (2,1,4,4,8)))) (.node 18374 (.node 18104 (.leaf (2,4,1,5,8)) (.leaf (2,4,7,5,8))) (.node 18584 (.leaf (2,4,3,7,8)) (.leaf (2,4,6,8,8))))) (.node 21719 (.node 19034 (.node 18899 (.leaf (2,4,7,8,8)) (.leaf (2,4,5,10,8))) (.node 21674 (.leaf (2,4,3,11,8)) (.leaf (2,4,3,1,10)))) (.node 22094 (.node 21943 (.leaf (2,4,6,1,10)) (.leaf (1,4,10,2,10))) (.node 22259 (.leaf (2,4,9,3,10)) (.leaf (2,4,9,4,10)))))))) (.node 30719 (.node 27313 (.node 25168 (.node 23840 (.node 23119 (.node 22994 (.leaf (2,4,4,7,10)) (.leaf (2,4,3,9,10))) (.node 23234 (.leaf (1,1,1,10,10)) (.leaf (2,4,8,10,10)))) (.node 24464 (.node 24119 (.leaf (2,1,5,1,11)) (.leaf (2,4,1,3,11))) (.node 24944 (.leaf (2,4,2,5,11)) (.leaf (2,4,1,8,11))))) (.node 26639 (.node 26195 (.node 25169 (.leaf (1,4,5,9,11)) (.leaf (2,4,5,9,11))) (.node 26204 (.leaf (2,1,8,2,12)) (.leaf (2,4,8,2,12)))) (.node 27149 (.node 27044 (.leaf (2,4,4,5,12)) (.leaf (2,4,9,7,12))) (.node 27194 (.leaf (2,4,5,8,12)) (.leaf (2,4,8,8,12)))))) (.node 29594 (.node 28409 (.node 28139 (.node 27634 (.leaf (1,4,5,9,12)) (.leaf (1,1,5,11,12))) (.node 28274 (.leaf (2,4,5,1,13)) (.leaf (2,4,3,2,13)))) (.node 29399 (.node 28739 (.leaf (2,4,1,3,13)) (.leaf (2,4,1,5,13))) (.node 29414 (.leaf (2,4,1,9,13)) (.leaf (2,4,2,9,13))))) (.node 30269 (.node 29744 (.node 29669 (.leaf (2,4,3,10,13)) (.leaf (2,4,8,10,13))) (.node 29989 (.leaf (2,4,2,11,13)) (.leaf (1,1,8,12,13)))) (.node 30590 (.node 30448 (.leaf (2,4,4,1,14)) (.leaf (1,4,5,2,14))) (.node 30644 (.leaf (2,1,4,3,14)) (.leaf (2,4,7,3,14))))))) (.node 35894 (.node 33479 (.node 32570 (.node 31424 (.node 30839 (.leaf (2,4,1,4,14)) (.leaf (2,4,9,4,14))) (.node 31994 (.leaf (2,4,4,8,14)) (.leaf (2,4,9,11,14)))) (.node 32624 (.node 32594 (.leaf (2,1,4,2,15)) (.leaf (2,4,5,2,15))) (.node 32744 (.leaf (2,4,7,2,15)) (.leaf (2,4,4,3,15))))) (.node 34544 (.node 33869 (.node 33553 (.leaf (2,4,9,7,15)) (.leaf (1,4,3,8,15))) (.node 33974 (.leaf (2,4,2,10,15)) (.leaf (2,4,9,10,15)))) (.node 35714 (.node 35219 (.leaf (2,4,3,1,16)) (.leaf (2,4,4,5,16))) (.node 35884 (.leaf (2,4,4,8,16)) (.leaf (1,1,5,9,16)))))) (.node 38339 (.node 37169 (.node 36365 (.node 36089 (.leaf (2,4,5,9,16)) (.leaf (2,4,7,10,16))) (.node 36914 (.leaf (2,1,4,12,16)) (.leaf (2,4,7,2,17)))) (.node 38023 (.node 37648 (.leaf (2,4,2,4,17)) (.leaf (1,4,1,7,17))) (.node 38234 (.leaf (1,4,4,9,17)) (.leaf (2,4,7,10,17))))) (.node 39209 (.node 38909 (.node 38354 (.leaf (2,4,3,11,17)) (.leaf (2,4,4,11,17))) (.node 39029 (.leaf (2,4,8,1,18)) (.leaf (2,4,5,2,18)))) (.node 40564 (.node 39809 (.leaf (2,4,6,3,18)) (.leaf (2,4,2,7,18))) (.node 40640 (.leaf (1,1,9,11,18)) (.leaf (2,1,3,12,18)))))))))

set_option maxRecDepth 100000 in
private def t9 : Tree :=
  (.node 22159 (.node 13349 (.node 8549 (.node 4274 (.leaf (1,1,8,11,1)) (.node 8218 (.leaf (2,4,9,12,1)) (.leaf (1,4,8,10,3)))) (.node 11029 (.node 10513 (.leaf (2,4,8,12,3)) (.leaf (1,4,7,11,4))) (.node 12268 (.leaf (1,1,9,1,5)) (.leaf (1,4,3,9,5))))) (.node 15239 (.node 14218 (.node 13724 (.leaf (2,4,9,2,6)) (.leaf (2,4,1,5,6))) (.node 14594 (.leaf (1,4,1,8,6)) (.leaf (2,4,4,10,6)))) (.node 17954 (.node 15374 (.leaf (2,4,3,1,7)) (.leaf (2,4,1,2,7))) (.node 18929 (.leaf (2,4,8,4,8)) (.leaf (2,4,7,10,8)))))) (.node 29759 (.node 26969 (.node 25513 (.node 25339 (.leaf (1,1,3,4,10)) (.leaf (1,1,6,10,11))) (.node 26548 (.leaf (1,4,6,11,11)) (.leaf (1,4,9,4,12)))) (.node 28844 (.node 27674 (.leaf (2,4,4,7,12)) (.leaf (2,4,7,11,12))) (.node 29354 (.leaf (2,4,8,5,13)) (.leaf (2,4,9,8,13))))) (.node 32789 (.node 31649 (.node 30559 (.leaf (2,4,3,11,13)) (.leaf (1,1,2,3,14))) (.node 31879 (.leaf (2,4,8,9,14)) (.leaf (1,1,2,11,14)))) (.node 35129 (.node 33059 (.leaf (2,4,7,3,15)) (.leaf (2,4,3,5,15))) (.node 37859 (.leaf (2,4,9,4,16)) (.leaf (2,4,4,8,17)))))))

set_option maxRecDepth 100000 in
private def t10 : Tree :=
  (.node 31310 (.node 15605 (.node 4946 (.leaf (2,1,2,12,1)) (.leaf (2,3,10,3,2))) (.node 21770 (.leaf (2,1,6,3,7)) (.node 21881 (.leaf (2,1,10,1,10)) (.leaf (2,3,6,2,10))))) (.node 33371 (.node 32141 (.leaf (2,1,8,7,14)) (.leaf (2,3,8,12,14))) (.node 36440 (.leaf (2,3,2,7,15)) (.node 38141 (.leaf (2,1,9,12,16)) (.leaf (2,3,1,10,17))))))

set_option maxRecDepth 100000 in
private def t11 : Tree :=
  (.node 17075 (.node 11965 (.node 6200 (.node 3110 (.leaf (1,3,5,4,1)) (.leaf (2,1,9,5,1))) (.node 6755 (.leaf (2,1,6,11,2)) (.node 7255 (.leaf (2,1,10,1,3)) (.leaf (1,3,10,4,3))))) (.node 14900 (.node 11990 (.leaf (1,3,5,7,5)) (.node 12290 (.leaf (2,1,7,7,5)) (.leaf (2,1,5,9,5)))) (.node 15805 (.leaf (2,1,3,12,6)) (.node 16955 (.leaf (1,3,8,4,7)) (.leaf (2,1,8,11,7)))))) (.node 29660 (.node 27470 (.node 22300 (.leaf (2,1,5,12,7)) (.node 24155 (.leaf (1,3,1,5,10)) (.leaf (2,1,4,3,11)))) (.node 28130 (.leaf (2,1,5,10,12)) (.node 29290 (.leaf (2,1,5,1,13)) (.leaf (1,3,5,8,13))))) (.node 36880 (.node 34070 (.leaf (2,1,8,10,13)) (.node 36220 (.leaf (2,1,5,11,15)) (.leaf (1,3,5,11,16)))) (.node 38605 (.leaf (1,3,5,2,17)) (.node 38995 (.leaf (1,3,10,12,17)) (.leaf (1,3,3,2,18)))))))

set_option maxRecDepth 100000 in
private def t12 : Tree :=
  (.node 22765 (.node 10135 (.leaf (1,3,1,10,1)) (.node 18520 (.leaf (1,3,4,9,4)) (.leaf (1,3,2,8,8)))) (.node 32660 (.node 26330 (.leaf (1,3,10,7,10)) (.leaf (2,1,6,3,12))) (.node 39535 (.leaf (2,1,10,2,15)) (.leaf (1,3,6,5,18)))))

set_option maxRecDepth 100000 in
private def t13 : Tree :=
  (.node 15959 (.node 6824 (.leaf (2,4,1,7,1)) (.node 14324 (.leaf (2,4,3,2,3)) (.leaf (2,4,8,8,6)))) (.node 27539 (.leaf (2,4,7,5,7)) (.node 34064 (.leaf (2,4,9,10,12)) (.leaf (2,4,4,11,15)))))

set_option maxRecDepth 100000 in
private def t14 : Tree :=
  (.node 19060 (.node 12785 (.node 10310 (.node 7010 (.leaf (1,3,5,2,3)) (.leaf (2,1,5,3,3))) (.node 10505 (.leaf (2,1,5,10,4)) (.node 12460 (.leaf (2,1,7,11,4)) (.leaf (1,3,5,10,5))))) (.node 15760 (.node 13390 (.leaf (2,1,5,12,5)) (.node 14945 (.leaf (1,3,1,3,6)) (.leaf (2,1,6,12,6)))) (.node 17875 (.leaf (1,3,5,4,7)) (.node 19055 (.leaf (1,3,3,4,8)) (.leaf (2,1,5,11,8)))))) (.node 28790 (.node 26390 (.node 21905 (.leaf (1,3,5,11,8)) (.node 23510 (.leaf (2,1,8,2,10)) (.leaf (2,1,5,12,10)))) (.node 27805 (.leaf (2,1,10,3,12)) (.node 28465 (.leaf (1,3,5,12,12)) (.leaf (1,3,5,3,13))))) (.node 36125 (.node 31975 (.leaf (2,1,5,5,13)) (.node 33940 (.leaf (1,3,8,11,14)) (.leaf (1,3,7,10,15)))) (.node 36395 (.leaf (2,1,10,10,16)) (.node 40325 (.leaf (2,1,6,12,16)) (.leaf (2,1,4,10,18)))))))

set_option maxRecDepth 100000 in
private def t15 : Tree :=
  (.node 24145 (.node 12175 (.leaf (2,1,3,1,5)) (.node 14395 (.leaf (1,3,8,8,5)) (.leaf (1,3,2,9,6)))) (.node 38845 (.node 31285 (.leaf (1,3,3,3,11)) (.leaf (1,3,6,7,14))) (.node 40145 (.leaf (1,3,4,1,18)) (.leaf (2,1,3,9,18)))))

set_option maxRecDepth 100000 in
private def t16 : Tree :=
  (.node 31949 (.node 18389 (.leaf (2,4,3,1,6)) (.node 28499 (.leaf (2,4,4,7,8)) (.leaf (2,4,7,3,13)))) (.node 35279 (.leaf (2,4,6,11,14)) (.node 36944 (.leaf (2,4,8,5,16)) (.leaf (2,4,9,2,17)))))

set_option maxRecDepth 100000 in
private def t17 : Tree :=
  (.node 27839 (.node 15914 (.node 6884 (.node 5819 (.leaf (2,4,3,7,1)) (.node 6844 (.leaf (2,4,2,9,2)) (.leaf (1,1,5,2,3)))) (.node 14294 (.node 14054 (.leaf (2,4,7,2,3)) (.leaf (2,4,1,7,6))) (.node 14924 (.leaf (2,4,6,8,6)) (.leaf (2,4,4,12,6))))) (.node 19274 (.node 18104 (.node 17024 (.leaf (2,4,4,5,7)) (.leaf (2,4,1,12,7))) (.node 18734 (.leaf (2,4,7,5,8)) (.leaf (2,4,5,9,8)))) (.node 23549 (.node 22214 (.leaf (2,4,8,12,8)) (.leaf (2,4,6,4,10))) (.node 27524 (.leaf (2,4,7,12,10)) (.leaf (2,4,8,10,12)))))) (.node 34139 (.node 31484 (.node 28589 (.node 28274 (.leaf (2,4,7,12,12)) (.leaf (2,4,3,2,13))) (.node 30014 (.leaf (2,4,2,4,13)) (.leaf (2,4,9,12,13)))) (.node 32099 (.node 32069 (.leaf (2,4,8,8,14)) (.leaf (2,4,3,12,14))) (.node 32923 (.leaf (2,4,5,12,14)) (.leaf (1,4,5,4,15))))) (.node 36329 (.node 34594 (.node 34214 (.leaf (2,4,9,11,15)) (.leaf (2,4,3,12,15))) (.node 36119 (.leaf (1,1,7,1,16)) (.leaf (2,4,9,10,16)))) (.node 38354 (.node 36344 (.leaf (2,4,1,12,16)) (.leaf (2,4,2,12,16))) (.node 38549 (.leaf (2,4,4,11,17)) (.leaf (2,4,6,12,17)))))))

set_option maxRecDepth 100000 in
private def t18 : Tree :=
  (.node 23840 (.node 12356 (.leaf (2,1,4,4,2)) (.leaf (2,3,9,9,5))) (.node 34556 (.leaf (2,1,5,1,11)) (.leaf (2,3,4,1,16))))

set_option maxRecDepth 100000 in
private def t19 : Tree :=
  (.node 29083 (.node 12350 (.leaf (1,1,4,8,5)) (.leaf (2,1,9,9,5))) (.node 34559 (.leaf (1,4,2,7,13)) (.leaf (2,4,4,1,16))))

set_option maxRecDepth 100000 in
private def t20 : Tree :=
  (.node 10675 (.node 6020 (.leaf (1,3,8,5,1)) (.leaf (2,1,5,10,2))) (.node 38225 (.leaf (1,3,7,12,4)) (.leaf (2,1,7,10,17))))

set_option maxRecDepth 100000 in
private def t21 : Tree :=
  (.node 7184 (.leaf (2,4,2,8,1)) (.leaf (2,4,5,4,3)))

set_option maxRecDepth 100000 in
private def t22 : Tree :=
  (.node 35905 (.leaf (2,1,2,8,1)) (.leaf (1,3,6,9,16)))

set_option maxRecDepth 100000 in
private def t23 : Tree :=
  (.node 24809 (.node 12299 (.node 6733 (.node 4858 (.node 3934 (.node 2624 (.node 2564 (.leaf (2,4,3,1,1)) (.leaf (2,4,5,2,1))) (.node 3854 (.leaf (2,4,9,2,1)) (.leaf (2,4,3,10,1)))) (.node 4784 (.node 4559 (.leaf (1,1,9,10,1)) (.leaf (2,4,6,1,2))) (.node 4804 (.leaf (2,4,10,2,2)) (.leaf (1,1,1,3,2))))) (.node 5969 (.node 5030 (.node 4994 (.leaf (1,4,4,3,2)) (.leaf (2,4,2,4,2))) (.node 5279 (.leaf (2,1,5,4,2)) (.leaf (2,4,10,5,2)))) (.node 6089 (.node 6014 (.leaf (2,4,1,10,2)) (.leaf (2,4,4,10,2))) (.node 6659 (.leaf (2,4,9,10,2)) (.node 6719 (.leaf (2,4,3,1,3)) (.leaf (2,4,7,1,3))))))) (.node 10109 (.node 7394 (.node 7049 (.node 6844 (.leaf (1,4,8,1,3)) (.leaf (1,1,5,2,3))) (.node 7289 (.leaf (2,4,7,3,3)) (.leaf (2,4,1,5,3)))) (.node 8008 (.node 7984 (.leaf (2,4,8,5,3)) (.leaf (1,1,4,9,3))) (.node 9988 (.leaf (1,4,5,9,3)) (.leaf (1,4,5,8,4))))) (.node 11263 (.node 10934 (.node 10550 (.leaf (2,4,2,9,4)) (.leaf (2,1,10,11,4))) (.node 11249 (.leaf (2,4,2,1,5)) (.leaf (2,4,1,3,5)))) (.node 12074 (.node 11264 (.leaf (1,4,2,3,5)) (.leaf (2,4,2,3,5))) (.node 12179 (.leaf (2,4,1,8,5)) (.node 12194 (.leaf (2,4,8,8,5)) (.leaf (2,4,9,8,5)))))))) (.node 17714 (.node 14879 (.node 13693 (.node 13439 (.node 13394 (.leaf (2,4,5,9,5)) (.leaf (2,4,1,3,6))) (.node 13679 (.leaf (2,4,4,3,6)) (.leaf (2,4,9,4,6)))) (.node 14579 (.node 14114 (.leaf (1,4,10,4,6)) (.leaf (2,4,5,7,6))) (.node 14789 (.leaf (2,4,3,10,6)) (.leaf (2,4,6,11,6))))) (.node 16244 (.node 15584 (.node 15575 (.leaf (2,4,1,12,6)) (.leaf (2,1,4,3,7))) (.node 15629 (.leaf (2,4,4,3,7)) (.leaf (2,4,7,3,7)))) (.node 16934 (.node 16889 (.leaf (2,4,4,7,7)) (.leaf (2,4,3,11,7))) (.node 17609 (.leaf (2,4,6,11,7)) (.node 17624 (.leaf (2,4,7,2,8)) (.leaf (2,4,8,2,8))))))) (.node 21944 (.node 17894 (.node 17743 (.node 17729 (.leaf (2,4,3,3,8)) (.leaf (2,4,4,3,8))) (.node 17744 (.leaf (1,4,5,3,8)) (.leaf (2,4,5,3,8)))) (.node 18569 (.node 18409 (.leaf (2,4,4,4,8)) (.leaf (1,1,6,7,8))) (.node 19055 (.leaf (2,4,5,8,8)) (.node 19259 (.leaf (2,1,5,11,8)) (.leaf (2,4,7,12,8)))))) (.node 23339 (.node 22874 (.node 22769 (.leaf (2,4,10,2,10)) (.leaf (2,4,10,7,10))) (.node 23240 (.leaf (2,4,6,8,10)) (.leaf (2,1,9,10,10)))) (.node 23399 (.node 23384 (.leaf (2,4,4,11,10)) (.leaf (2,4,7,11,10))) (.node 24314 (.leaf (2,4,8,11,10)) (.node 24359 (.leaf (2,4,3,4,11)) (.leaf (2,4,6,4,11))))))))) (.node 34649 (.node 29579 (.node 27584 (.node 26699 (.node 26279 (.node 26024 (.leaf (2,4,3,7,11)) (.leaf (2,4,7,1,12))) (.node 26450 (.leaf (2,4,2,3,12)) (.leaf (2,1,3,4,12)))) (.node 27149 (.node 27134 (.leaf (2,4,8,5,12)) (.leaf (2,4,4,8,12))) (.node 27304 (.leaf (2,4,5,8,12)) (.leaf (1,1,5,9,12))))) (.node 28169 (.node 28079 (.node 27770 (.leaf (2,4,1,11,12)) (.leaf (2,1,3,12,12))) (.node 28094 (.leaf (2,4,1,1,13)) (.leaf (2,4,2,1,13)))) (.node 29189 (.node 29099 (.leaf (2,4,7,1,13)) (.leaf (2,4,3,7,13))) (.node 29324 (.leaf (2,4,9,7,13)) (.node 29504 (.leaf (2,4,7,8,13)) (.leaf (2,4,8,9,13))))))) (.node 31004 (.node 30689 (.node 29938 (.node 29924 (.leaf (2,4,2,10,13)) (.leaf (2,4,3,12,13))) (.node 30289 (.leaf (1,4,4,12,13)) (.leaf (1,1,6,1,14)))) (.node 30959 (.node 30914 (.leaf (2,4,10,3,14)) (.leaf (2,4,3,5,14))) (.node 30974 (.leaf (2,4,6,5,14)) (.leaf (2,4,7,5,14))))) (.node 31874 (.node 31769 (.node 31349 (.leaf (2,4,9,5,14)) (.leaf (2,4,10,7,14))) (.node 31814 (.leaf (2,4,5,10,14)) (.leaf (2,4,8,10,14)))) (.node 32654 (.node 32444 (.leaf (2,4,1,11,14)) (.leaf (2,4,6,1,15))) (.node 33869 (.leaf (2,4,9,2,15)) (.node 33944 (.leaf (2,4,2,10,15)) (.leaf (2,4,7,10,15)))))))) (.node 38300 (.node 36284 (.node 34784 (.node 34709 (.node 34679 (.leaf (2,4,10,1,16)) (.leaf (2,4,1,2,16))) (.node 34724 (.leaf (2,4,3,2,16)) (.leaf (2,4,4,2,16)))) (.node 36035 (.node 34979 (.leaf (2,4,8,2,16)) (.leaf (2,4,10,3,16))) (.node 36179 (.leaf (2,1,4,10,16)) (.leaf (2,4,2,11,16))))) (.node 37649 (.node 37364 (.node 36794 (.leaf (2,4,9,11,16)) (.leaf (2,4,10,1,17))) (.node 37394 (.leaf (2,4,4,5,17)) (.leaf (2,4,6,5,17)))) (.node 37739 (.node 37655 (.leaf (2,4,1,7,17)) (.leaf (2,1,2,7,17))) (.node 37769 (.leaf (2,4,7,7,17)) (.node 38053 (.leaf (2,4,9,7,17)) (.leaf (1,4,6,9,17))))))) (.node 39584 (.node 39014 (.node 38864 (.node 38804 (.leaf (2,1,1,11,17)) (.leaf (2,4,1,1,18))) (.node 38968 (.leaf (2,4,5,1,18)) (.leaf (1,4,1,2,18)))) (.node 39134 (.node 39059 (.leaf (2,4,4,2,18)) (.leaf (2,4,7,2,18))) (.node 39164 (.leaf (2,4,1,3,18)) (.node 39509 (.leaf (2,4,3,3,18)) (.leaf (2,4,4,5,18)))))) (.node 40394 (.node 39884 (.node 39824 (.leaf (2,4,9,5,18)) (.leaf (2,4,3,7,18))) (.node 40034 (.leaf (2,4,7,7,18)) (.leaf (2,4,6,8,18)))) (.node 40408 (.node 40399 (.leaf (2,4,8,10,18)) (.leaf (1,1,9,10,18))) (.node 40559 (.leaf (1,4,9,10,18)) (.node 40574 (.leaf (2,4,8,11,18)) (.leaf (2,4,9,11,18))))))))))

set_option maxRecDepth 100000 in
private def t24 : Tree :=
  (.node 18959 (.node 12184 (.node 6815 (.node 4289 (.leaf (2,1,6,7,1)) (.leaf (2,4,10,12,1))) (.node 8579 (.leaf (2,1,3,2,3)) (.leaf (2,4,10,12,3)))) (.node 13814 (.node 12598 (.leaf (1,1,9,8,5)) (.leaf (1,4,3,11,5))) (.node 17159 (.leaf (2,4,7,5,6)) (.leaf (2,4,10,12,7))))) (.node 29774 (.node 26129 (.node 25504 (.leaf (2,4,9,10,8)) (.leaf (1,1,6,11,11))) (.node 26713 (.leaf (2,4,3,2,12)) (.leaf (1,4,9,5,12)))) (.node 34874 (.node 33359 (.leaf (2,4,4,11,13)) (.leaf (2,4,1,7,15))) (.node 35914 (.leaf (2,4,3,3,16)) (.node 36659 (.leaf (1,1,7,9,16)) (.leaf (2,4,1,1,17)))))))

set_option maxRecDepth 100000 in
private def t25 : Tree :=
  (.node 23531 (.node 23255 (.leaf (2,3,10,8,2)) (.leaf (2,1,10,10,10))) (.node 32135 (.leaf (2,3,6,12,10)) (.leaf (2,1,8,12,14))))

set_option maxRecDepth 100000 in
private def t26 : Tree :=
  (.node 22355 (.node 9230 (.node 6845 (.node 4090 (.leaf (1,3,4,9,1)) (.leaf (1,3,8,11,1))) (.node 7255 (.leaf (2,1,5,2,3)) (.leaf (1,3,10,4,3)))) (.node 14480 (.node 10715 (.leaf (2,1,10,3,4)) (.leaf (2,1,10,12,4))) (.node 15565 (.leaf (2,1,8,9,6)) (.node 15595 (.leaf (1,3,3,3,7)) (.leaf (1,3,5,3,7)))))) (.node 35030 (.node 27500 (.node 27475 (.leaf (2,1,5,5,10)) (.leaf (1,3,5,10,12))) (.node 30395 (.leaf (2,1,7,10,12)) (.node 34540 (.leaf (2,1,2,2,14)) (.leaf (1,3,3,1,16))))) (.node 38090 (.node 37685 (.leaf (2,1,3,4,16)) (.leaf (2,1,4,7,17))) (.node 38590 (.leaf (2,1,9,9,17)) (.node 40310 (.leaf (1,3,9,12,17)) (.leaf (2,1,3,10,18)))))))

set_option maxRecDepth 100000 in
private def t27 : Tree :=
  (.node 25565 (.node 24310 (.leaf (2,1,6,7,2)) (.leaf (1,3,3,4,11))) (.node 30295 (.leaf (2,1,10,11,11)) (.leaf (1,3,6,1,14))))

set_option maxRecDepth 100000 in
private def t28 : Tree :=
  (.leaf (2,4,8,1,16))

set_option maxRecDepth 100000 in
private def t29 : Tree :=
  (.node 27469 (.node 10625 (.node 4894 (.leaf (2,4,3,1,1)) (.node 7049 (.leaf (1,1,7,3,2)) (.leaf (2,4,7,3,3)))) (.node 14278 (.node 13174 (.leaf (2,1,4,12,4)) (.leaf (1,1,9,1,6))) (.node 16363 (.leaf (1,4,5,8,6)) (.leaf (1,4,1,8,7))))) (.node 32458 (.node 30838 (.leaf (1,1,5,10,12)) (.node 31274 (.leaf (1,4,9,4,14)) (.leaf (2,4,5,7,14)))) (.node 36734 (.node 34859 (.leaf (1,4,7,1,15)) (.leaf (2,4,2,3,16))) (.node 38599 (.leaf (2,4,6,1,17)) (.leaf (1,1,10,12,17))))))

set_option maxRecDepth 100000 in
private def t30 : Tree :=
  (.node 34976 (.node 12401 (.leaf (2,3,5,1,4)) (.node 19055 (.leaf (2,3,1,10,5)) (.leaf (2,1,5,11,8)))) (.node 39380 (.node 36785 (.leaf (2,3,10,3,16)) (.leaf (2,1,10,1,17))) (.node 40166 (.leaf (2,1,7,4,18)) (.leaf (2,3,4,9,18)))))

set_option maxRecDepth 100000 in
private def t31 : Tree :=
  (.node 15958 (.node 6899 (.leaf (2,4,9,7,1)) (.node 15944 (.leaf (2,4,8,2,3)) (.leaf (2,4,6,5,7)))) (.node 30320 (.node 24289 (.leaf (1,4,7,5,7)) (.leaf (1,1,2,4,11))) (.node 34034 (.leaf (2,1,8,1,14)) (.leaf (2,4,2,11,15)))))

set_option maxRecDepth 100000 in
private def t32 : Tree :=
  (.node 17684 (.node 9283 (.node 6074 (.node 4259 (.leaf (1,4,9,10,1)) (.node 5668 (.leaf (2,4,8,12,1)) (.leaf (1,4,3,8,2)))) (.node 8519 (.node 8239 (.leaf (2,4,8,10,2)) (.leaf (1,1,10,10,3))) (.node 9154 (.leaf (2,4,6,12,3)) (.leaf (1,1,5,3,4))))) (.node 12149 (.node 10154 (.leaf (1,4,2,4,4)) (.node 11683 (.leaf (2,4,5,9,4)) (.leaf (1,4,8,5,5)))) (.node 14794 (.node 14249 (.leaf (2,4,6,8,5)) (.leaf (2,4,3,8,6))) (.node 17039 (.leaf (1,1,7,11,6)) (.leaf (2,4,2,12,7)))))) (.node 30929 (.node 24299 (.node 23293 (.leaf (2,4,1,3,8)) (.node 23414 (.leaf (1,4,1,11,10)) (.leaf (2,4,9,11,10)))) (.node 27419 (.node 24964 (.leaf (2,4,2,4,11)) (.leaf (1,1,3,8,11))) (.node 28664 (.leaf (2,4,1,10,12)) (.leaf (2,4,7,4,13))))) (.node 34244 (.node 31415 (.leaf (2,4,4,5,14)) (.node 31933 (.leaf (2,1,4,8,14)) (.leaf (1,4,5,11,14)))) (.node 36260 (.node 34769 (.leaf (2,4,5,12,15)) (.leaf (2,4,7,2,16))) (.node 37679 (.leaf (2,1,8,11,16)) (.leaf (2,4,3,7,17)))))))

set_option maxRecDepth 100000 in
private def t33 : Tree :=
  (.node 22811 (.node 7076 (.node 3461 (.leaf (2,1,4,1,1)) (.leaf (2,3,10,7,1))) (.node 17021 (.leaf (2,3,9,3,3)) (.node 18911 (.leaf (2,3,1,12,7)) (.leaf (2,3,6,10,8))))) (.node 31775 (.node 26141 (.leaf (2,3,2,8,10)) (.node 29825 (.leaf (2,3,4,2,12)) (.leaf (2,1,8,11,13)))) (.node 33440 (.leaf (2,1,6,10,14)) (.node 38525 (.leaf (2,1,7,7,15)) (.leaf (2,1,5,12,17))))))

set_option maxRecDepth 100000 in
private def t34 : Tree :=
  (.node 40619 (.node 14563 (.leaf (2,1,9,8,6)) (.node 25969 (.leaf (1,4,2,10,6)) (.leaf (1,1,4,1,12)))) (.node 40664 (.node 40649 (.leaf (2,4,1,12,18)) (.leaf (2,4,3,12,18))) (.node 40709 (.leaf (2,4,4,12,18)) (.leaf (2,4,7,12,18)))))

set_option maxRecDepth 100000 in
private def t35 : Tree :=
  (.node 13445 (.node 7885 (.leaf (1,3,2,9,1)) (.node 9835 (.leaf (1,3,8,8,3)) (.leaf (1,3,6,7,4)))) (.node 22000 (.node 18100 (.leaf (2,1,5,3,6)) (.leaf (1,3,7,5,8))) (.node 40675 (.leaf (1,3,3,3,10)) (.leaf (1,3,5,12,18)))))

set_option maxRecDepth 100000 in
private def t36 : Tree :=
  (.node 16934 (.node 7394 (.leaf (2,4,9,2,1)) (.leaf (2,4,8,5,3))) (.node 27149 (.leaf (2,4,6,11,7)) (.node 33869 (.leaf (2,4,5,8,12)) (.leaf (2,4,2,10,15)))))

set_option maxRecDepth 100000 in
private def t37 : Tree :=
  (.node 32800 (.leaf (2,1,7,4,13)) (.leaf (1,3,8,3,15)))

set_option maxRecDepth 100000 in
private def t38 : Tree :=
  (.node 28130 (.node 16555 (.node 11425 (.leaf (2,1,7,9,3)) (.leaf (1,3,2,4,5))) (.node 27490 (.leaf (1,3,3,9,7)) (.leaf (1,3,6,10,12)))) (.node 32785 (.node 29290 (.leaf (2,1,5,1,13)) (.leaf (1,3,5,8,13))) (.node 35605 (.leaf (1,3,7,3,15)) (.leaf (1,3,8,7,16)))))

set_option maxRecDepth 100000 in
private def t39 : Tree :=
  (.node 22094 (.node 10484 (.leaf (2,4,8,7,2)) (.node 11159 (.leaf (2,4,5,11,4)) (.leaf (2,4,6,2,5)))) (.node 24464 (.leaf (2,4,9,3,10)) (.node 30269 (.leaf (2,4,2,5,11)) (.leaf (2,4,4,1,14)))))

set_option maxRecDepth 100000 in
private def t40 : Tree :=
  (.node 39535 (.leaf (2,1,2,1,15)) (.leaf (1,3,6,5,18)))

set_option maxRecDepth 100000 in
private def t41 : Tree :=
  (.node 29284 (.node 11968 (.leaf (2,4,5,1,2)) (.leaf (1,4,5,7,5))) (.node 38015 (.leaf (1,1,5,8,13)) (.leaf (2,1,4,9,17))))

set_option maxRecDepth 100000 in
private def t42 : Tree :=
  (.leaf (1,1,1,5,18))

set_option maxRecDepth 100000 in
private def t43 : Tree :=
  (.node 28601 (.leaf (2,1,1,8,6)) (.leaf (2,3,3,4,13)))

set_option maxRecDepth 100000 in
private def t44 : Tree :=
  (.node 37865 (.leaf (1,3,5,9,2)) (.leaf (2,1,5,8,17)))

set_option maxRecDepth 100000 in
private def t45 : Tree :=
  (.leaf (1,3,9,11,17))

set_option maxRecDepth 100000 in
private def t46 : Tree :=
  (.leaf (2,4,10,12,18))

set_option maxRecDepth 100000 in
private def tree (r : ℕ) : Tree :=
  if r < 182013944029916253984850599290949064721089587458906809918552581277361 then
    if r < 787061080478274202283 then
      if r < 13952598148481 then
        if r < 56409643 then
          if r < 11 then
            if r < 3 then
              .nil
            else
              t0
          else
            if r < 33 then
              t1
            else
              .nil
        else
          if r < 620506073 then
            if r < 169228929 then
              t2
            else
              t3
          else
            if r < 1861518219 then
              t4
            else
              .nil
      else
        if r < 15524635883992211 then
          if r < 153478579633291 then
            if r < 41857794445443 then
              t5
            else
              .nil
          else
            if r < 460435738899873 then
              t6
            else
              t7
        else
          if r < 170770994723914321 then
            if r < 46573907651976633 then
              t8
            else
              .nil
          else
            if r < 512312984171742963 then
              t9
            else
              t10
    else
      if r < 216609005890831415905225481491 then
        if r < 875739167920990037290673 then
          if r < 8657671885261016225113 then
            if r < 2361183241434822606849 then
              t11
            else
              .nil
          else
            if r < 25973015655783048675339 then
              t12
            else
              t13
        else
          if r < 9633130847130890410197403 then
            if r < 2627217503762970111872019 then
              t14
            else
              .nil
          else
            if r < 28899392541392671230592209 then
              t15
            else
              t16
      else
        if r < 12218836692886697144398291245410417713 then
          if r < 2382699064799145574957480296401 then
            if r < 649827017672494247715676444473 then
              t17
            else
              t18
          else
            if r < 7148097194397436724872440889203 then
              t19
            else
              .nil
        else
          if r < 134407203621753668588381203699514594843 then
            if r < 36656510078660091433194873736231253139 then
              t20
            else
              t21
          else
            if r < 403221610865261005765143611098543784529 then
              t22
            else
              .nil
  else
    if r < 143256091450298013056161622978481645447183818833625709762336922213979576222300353442415163 then
      if r < 2539567418469533889022513809890299171848753214652071273741918951941950354521838641 then
        if r < 10267341603749557207182749714338489872100558199574210317774410186584417992123 then
          if r < 2002153384329078793833356592200439711931985462047974909104078394050971 then
            if r < 546041832089748761954551797872847194163268762376720429755657743832083 then
              t23
            else
              .nil
          else
            if r < 6006460152987236381500069776601319135795956386143924727312235182152913 then
              t24
            else
              t25
        else
          if r < 112940757641245129279010246857723388593106140195316313495518512052428597913353 then
            if r < 30802024811248671621548249143015469616301674598722630953323230559753253976369 then
              t26
            else
              .nil
          else
            if r < 338822272923735387837030740573170165779318420585948940486555536157285793740059 then
              t27
            else
              t28
      else
        if r < 2825700206873787739518020588428884805267388658778188469876811095496889531366554635171 then
          if r < 27935241603164872779247651908793290890336285361172784011161108471361453899740225051 then
            if r < 7618702255408601667067541429670897515546259643956213821225756855825851063565515923 then
              t29
            else
              t30
          else
            if r < 83805724809494618337742955726379872671008856083518352033483325414084361699220675153 then
              t31
            else
              .nil
        else
          if r < 31082702275611665134698226472717732857941275246560073168644922050465784845032100986881 then
            if r < 8477100620621363218554061765286654415802165976334565409630433286490668594099663905513 then
              t32
            else
              t33
          else
            if r < 93248106826834995404094679418153198573823825739680219505934766151397354535096302960643 then
              t34
            else
              .nil
    else
      if r < 39425859474589589483650532377446896266713401236598370332470456933186498152039581976415023042825251 then
        if r < 159396739894776512443988533459923322753257913783926427772467167875418446074824649109991353953 then
          if r < 1575817005953278143617777852763298099919022007169882807385706144353775338445303887866566793 then
            if r < 429768274350894039168484868935444936341551456500877129287010766641938728666901060327245489 then
              t35
            else
              t36
          else
            if r < 4727451017859834430853333558289894299757066021509648422157118433061326015335911663599700379 then
              t37
            else
              .nil
        else
          if r < 1753364138842541636883873868059156550285837051623190705497138846629602906823071140209904893483 then
            if r < 478190219684329537331965600379769968259773741351779283317401503626255338224473947329974061859 then
              t38
            else
              t39
          else
            if r < 5260092416527624910651621604177469650857511154869572116491416539888808720469213420629714680449 then
              t40
            else
              .nil
      else
        if r < 2223998657929766314289280868171720669863335747072272604836449783647925213176712541158805869682546120295393 then
          if r < 433684454220485484320155856151915858933847413602582073657175026265051479672435401740565253471077761 then
            if r < 118277578423768768450951597132340688800140203709795110997411370799559494456118745929245069128475753 then
              t41
            else
              .nil
          else
            if r < 1301053362661456452960467568455747576801542240807746220971525078795154439017306205221695760413233283 then
              t42
            else
              t43
        else
          if r < 24463985237227429457182089549888927368496693217794998653200947620127177344943837952746864566508007323249323 then
            if r < 6671995973789298942867842604515162009590007241216817814509349350943775639530137623476417609047638360886179 then
              t44
            else
              .nil
          else
            if r < 73391955711682288371546268649666782105490079653384995959602842860381532034831513858240593699524021969747969 then
              t45
            else
              t46

private theorem mem_divisors {ι : Type*} [DecidableEq ι] (pos : Fin primes.length → ι) (i : ι) :
    tokenMultiplier primes pos i ∈ divisors := by
  let flags : Fin 6 → Bool := fun j => decide (pos j = i)
  have enumerated : ∀ b : Fin 6 → Bool,
      (∏ j : Fin 6, if b j then primes[j] else 1) ∈ divisors := by decide +kernel
  simpa [tokenMultiplier, flags] using enumerated flags

set_option maxRecDepth 8192 in
private theorem divisors_quot : ∀ r ∈ divisors, ∀ d ∈ divisors, d ∣ r → r / d ∈ divisors := by
  decide +kernel

/-- A reachable pair: the unused product and the residues.  Once the product is one,
every state other than `base` is allowed. -/
private def allowed (r : ℕ) (s : State) : Prop :=
  r ∈ divisors ∧ (if r = 1 then s ≠ base else s ∈ (tree r).toList)

private def closedRow (r : ℕ) (s : State) : Bool :=
  divisors.all fun d =>
    !(decide (d ∣ r) && live (advance d s)) ||
      (if r / d = 1 then decide (advance d s ≠ base) else (tree (r / d)).mem (advance d s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s1 : ((tree 3).toList).all (closedRow 3) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s2 : ((tree 11).toList).all (closedRow 11) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : ((tree 56409643).toList).all (closedRow 56409643) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s5 : ((tree 169228929).toList).all (closedRow 169228929) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : ((tree 620506073).toList).all (closedRow 620506073) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : ((tree 13952598148481).toList).all (closedRow 13952598148481) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : ((tree 153478579633291).toList).all (closedRow 153478579633291) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s11 : ((tree 460435738899873).toList).all (closedRow 460435738899873) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : ((tree 15524635883992211).toList).all (closedRow 15524635883992211) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : ((tree 170770994723914321).toList).all (closedRow 170770994723914321) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s15 : ((tree 512312984171742963).toList).all (closedRow 512312984171742963) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : ((tree 787061080478274202283).toList).all (closedRow 787061080478274202283) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : ((tree 8657671885261016225113).toList).all (closedRow 8657671885261016225113) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s19 : ((tree 25973015655783048675339).toList).all (closedRow 25973015655783048675339) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : ((tree 875739167920990037290673).toList).all (closedRow 875739167920990037290673) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : ((tree 9633130847130890410197403).toList).all (closedRow 9633130847130890410197403) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s23 : ((tree 28899392541392671230592209).toList).all (closedRow 28899392541392671230592209) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : ((tree 216609005890831415905225481491).toList).all (closedRow 216609005890831415905225481491) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s25 : ((tree 649827017672494247715676444473).toList).all (closedRow 649827017672494247715676444473) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : ((tree 2382699064799145574957480296401).toList).all (closedRow 2382699064799145574957480296401) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : ((tree 12218836692886697144398291245410417713).toList).all (closedRow 12218836692886697144398291245410417713) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s29 : ((tree 36656510078660091433194873736231253139).toList).all (closedRow 36656510078660091433194873736231253139) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : ((tree 134407203621753668588381203699514594843).toList).all (closedRow 134407203621753668588381203699514594843) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : ((tree 182013944029916253984850599290949064721089587458906809918552581277361).toList).all (closedRow 182013944029916253984850599290949064721089587458906809918552581277361) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s34 : ((tree 2002153384329078793833356592200439711931985462047974909104078394050971).toList).all (closedRow 2002153384329078793833356592200439711931985462047974909104078394050971) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s35 : ((tree 6006460152987236381500069776601319135795956386143924727312235182152913).toList).all (closedRow 6006460152987236381500069776601319135795956386143924727312235182152913) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : ((tree 10267341603749557207182749714338489872100558199574210317774410186584417992123).toList).all (closedRow 10267341603749557207182749714338489872100558199574210317774410186584417992123) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : ((tree 112940757641245129279010246857723388593106140195316313495518512052428597913353).toList).all (closedRow 112940757641245129279010246857723388593106140195316313495518512052428597913353) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s39 : ((tree 338822272923735387837030740573170165779318420585948940486555536157285793740059).toList).all (closedRow 338822272923735387837030740573170165779318420585948940486555536157285793740059) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : ((tree 2539567418469533889022513809890299171848753214652071273741918951941950354521838641).toList).all (closedRow 2539567418469533889022513809890299171848753214652071273741918951941950354521838641) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s41 : ((tree 7618702255408601667067541429670897515546259643956213821225756855825851063565515923).toList).all (closedRow 7618702255408601667067541429670897515546259643956213821225756855825851063565515923) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : ((tree 27935241603164872779247651908793290890336285361172784011161108471361453899740225051).toList).all (closedRow 27935241603164872779247651908793290890336285361172784011161108471361453899740225051) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : ((tree 2825700206873787739518020588428884805267388658778188469876811095496889531366554635171).toList).all (closedRow 2825700206873787739518020588428884805267388658778188469876811095496889531366554635171) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s45 : ((tree 8477100620621363218554061765286654415802165976334565409630433286490668594099663905513).toList).all (closedRow 8477100620621363218554061765286654415802165976334565409630433286490668594099663905513) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s46 : ((tree 31082702275611665134698226472717732857941275246560073168644922050465784845032100986881).toList).all (closedRow 31082702275611665134698226472717732857941275246560073168644922050465784845032100986881) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : ((tree 143256091450298013056161622978481645447183818833625709762336922213979576222300353442415163).toList).all (closedRow 143256091450298013056161622978481645447183818833625709762336922213979576222300353442415163) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s49 : ((tree 429768274350894039168484868935444936341551456500877129287010766641938728666901060327245489).toList).all (closedRow 429768274350894039168484868935444936341551456500877129287010766641938728666901060327245489) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : ((tree 1575817005953278143617777852763298099919022007169882807385706144353775338445303887866566793).toList).all (closedRow 1575817005953278143617777852763298099919022007169882807385706144353775338445303887866566793) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s52 : ((tree 159396739894776512443988533459923322753257913783926427772467167875418446074824649109991353953).toList).all (closedRow 159396739894776512443988533459923322753257913783926427772467167875418446074824649109991353953) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s53 : ((tree 478190219684329537331965600379769968259773741351779283317401503626255338224473947329974061859).toList).all (closedRow 478190219684329537331965600379769968259773741351779283317401503626255338224473947329974061859) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s54 : ((tree 1753364138842541636883873868059156550285837051623190705497138846629602906823071140209904893483).toList).all (closedRow 1753364138842541636883873868059156550285837051623190705497138846629602906823071140209904893483) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : ((tree 39425859474589589483650532377446896266713401236598370332470456933186498152039581976415023042825251).toList).all (closedRow 39425859474589589483650532377446896266713401236598370332470456933186498152039581976415023042825251) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : ((tree 433684454220485484320155856151915858933847413602582073657175026265051479672435401740565253471077761).toList).all (closedRow 433684454220485484320155856151915858933847413602582073657175026265051479672435401740565253471077761) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s59 : ((tree 1301053362661456452960467568455747576801542240807746220971525078795154439017306205221695760413233283).toList).all (closedRow 1301053362661456452960467568455747576801542240807746220971525078795154439017306205221695760413233283) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : ((tree 2223998657929766314289280868171720669863335747072272604836449783647925213176712541158805869682546120295393).toList).all (closedRow 2223998657929766314289280868171720669863335747072272604836449783647925213176712541158805869682546120295393) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s62 : ((tree 24463985237227429457182089549888927368496693217794998653200947620127177344943837952746864566508007323249323).toList).all (closedRow 24463985237227429457182089549888927368496693217794998653200947620127177344943837952746864566508007323249323) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : ((tree 73391955711682288371546268649666782105490079653384995959602842860381532034831513858240593699524021969747969).toList).all (closedRow 73391955711682288371546268649666782105490079653384995959602842860381532034831513858240593699524021969747969) = true := by decide +kernel

private theorem closed {r : ℕ} (hr : r ∈ divisors) (h1 : r ≠ 1) :
    ((tree r).toList).all (closedRow r) = true := by
  simp only [divisors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · exact s1
  · exact s2
  · rfl
  · exact s4
  · exact s5
  · exact s6
  · rfl
  · exact s8
  · rfl
  · exact s10
  · exact s11
  · exact s12
  · rfl
  · exact s14
  · exact s15
  · exact s16
  · rfl
  · exact s18
  · exact s19
  · exact s20
  · rfl
  · exact s22
  · exact s23
  · exact s24
  · exact s25
  · exact s26
  · rfl
  · exact s28
  · exact s29
  · exact s30
  · rfl
  · exact s32
  · rfl
  · exact s34
  · exact s35
  · exact s36
  · rfl
  · exact s38
  · exact s39
  · exact s40
  · exact s41
  · exact s42
  · rfl
  · exact s44
  · exact s45
  · exact s46
  · rfl
  · exact s48
  · exact s49
  · exact s50
  · rfl
  · exact s52
  · exact s53
  · exact s54
  · rfl
  · exact s56
  · rfl
  · exact s58
  · exact s59
  · exact s60
  · rfl
  · exact s62
  · exact s63

private theorem next_mem {r d : ℕ} {s : State} (h : allowed r s)
    (hd : d ∈ divisors) (hdiv : d ∣ r) (hl : live (advance d s) = true) :
    allowed (r / d) (advance d s) := by
  obtain ⟨hr, hs⟩ := h
  refine ⟨divisors_quot r hr d hd hdiv, ?_⟩
  by_cases h1 : r = 1
  · subst h1
    have hd1 : d = 1 := Nat.dvd_one.mp hdiv
    subst hd1
    simp only [if_true] at hs
    simpa using unit_ne s hs
  · simp only [h1, if_false] at hs
    have H := List.all_eq_true.mp (List.all_eq_true.mp (closed hr h1) s hs) d hd
    simp only [hdiv, hl, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at H
    by_cases hq : r / d = 1
    · simp only [hq, if_true, decide_eq_true_eq] at H ⊢
      exact H
    · simp only [hq, if_false] at H ⊢
      exact Tree.mem_toList _ _ H

set_option maxRecDepth 8192 in
private theorem initial : allowed total base := by
  unfold allowed
  decide +kernel

private theorem final_bad : ¬ allowed 1 base := by
  simp [allowed]

private theorem quietBlock (pos : Fin primes.length → Fin 355) :
    ∃ t : ℕ, t < 7 ∧ ∀ j : Fin primes.length, (pos j).val / 17 ≠ t := by
  let used := Finset.univ.image (fun i : Fin primes.length => (pos i).val / 17)
  have size : used.card ≤ 6 := (Finset.card_image_le.trans (by decide))
  by_contra! h
  have sub : Finset.range 7 ⊆ used := by
    intro t ht
    obtain ⟨j,hj⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have := Finset.card_le_card sub
  simp at this
  omega

theorem obstruction (primes_prime : ∀ p ∈ primes, Nat.Prime p) (d : Fin 355 → ℕ) (hprod : (∏ i, d i) = total)
    (xs : ∀ q ∈ ({3,5,11,13,19} : Finset ℕ), ∃ x : Fin 355 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i+1) + 1 = (d i : ZMod q) * x i)) : False := by
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes primes_prime d (hprod.trans (by decide +kernel))
  obtain ⟨t, ht, hquiet⟩ := quietBlock pos
  let s : Fin 355 := ⟨17*t, by omega⟩
  let idx (j : ℕ) : Fin 355 := ⟨(17*t+j)%355, Nat.mod_lt _ (by decide)⟩
  have quiet (j : ℕ) (hj : j < 17) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 17*t+j := by
        change ((17*t+j)%355) = _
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
      change (17*t+(i+1))%355 = ((17*t+i)%355+1)%355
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
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k 355, d (idx j)
  have rzero : rem 0 = total := by
    change (∏ j ∈ Finset.Ico 0 355, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin 355, d (s+j) := by rfl
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  have trace (k : ℕ) (hk : k ≤ 355) : allowed (rem k) (X k) := by
    induction k with
    | zero => simpa [rzero,seed] using initial
    | succ k ih =>
      have hk' : k < 355 := by omega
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
  have last := trace 355 (by omega)
  have endx : X 355 = X 0 := by simp [X,idx]
  have endr : rem 355 = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact final_bad last

end Case355

end CountsH1


theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 :=
  CountsH1.join (CountsH1.Case265.obstruction (CountsH1.certified (by decide))) (CountsH1.Case299.obstruction (CountsH1.certified (by decide))) (CountsH1.Case305.obstruction (CountsH1.certified (by decide))) (CountsH1.Case335.obstruction (CountsH1.certified (by decide))) (CountsH1.Case355.obstruction (CountsH1.certified (by decide)))
