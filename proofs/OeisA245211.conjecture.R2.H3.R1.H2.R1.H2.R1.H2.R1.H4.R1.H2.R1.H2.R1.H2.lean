import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Squarefree fixed points with 329 prime factors

For these counts `2^r + 1` has the following prime factors, counted with
multiplicity:

* 329: 3, 43, 283, 659, 165768537521, 762394321774681, 359687424377961714750891763743933975334959200103759485840227631801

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

theorem join (h329 : MultiplierTest 329) :
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro n hs hcard
  rcases hcard with hcard
  · exact fixed_point_impossible (by decide) h329 hs hcard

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
  ⟨7, 3, [2, 3]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨283, 3, [2, 3, 47]⟩,
  ⟨659, 2, [2, 7, 47]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨2887, 5, [2, 3, 13, 37]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨509, 2, [2, 2, 127]⟩,
  ⟨15271, 11, [2, 3, 5, 509]⟩,
  ⟨165768537521, 3, [2, 2, 2, 2, 5, 47, 2887, 15271]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨1667, 2, [2, 7, 7, 17]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨769, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨1654889, 3, [2, 2, 2, 269, 769]⟩,
  ⟨762394321774681, 19, [2, 2, 2, 3, 5, 7, 7, 47, 1667, 1654889]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨339527, 10, [2, 11, 11, 23, 61]⟩,
  ⟨185381743, 6, [2, 3, 7, 13, 339527]⟩,
  ⟨1601, 3, [2, 2, 2, 2, 2, 2, 5, 5]⟩,
  ⟨883, 2, [2, 3, 3, 7, 7]⟩,
  ⟨233113, 7, [2, 2, 2, 3, 11, 883]⟩,
  ⟨1019, 2, [2, 509]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨3307, 2, [2, 3, 19, 29]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩,
  ⟨1229, 2, [2, 2, 307]⟩,
  ⟨9833, 3, [2, 2, 2, 1229]⟩,
  ⟨2982201110011, 7, [2, 3, 3, 5, 1019, 3307, 9833]⟩,
  ⟨113525892453255175870387, 2, [2, 3, 17, 1601, 233113, 2982201110011]⟩,
  ⟨571, 3, [2, 3, 5, 19]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨17981, 2, [2, 2, 5, 29, 31]⟩,
  ⟨35963, 2, [2, 17981]⟩,
  ⟨6113711, 13, [2, 5, 17, 35963]⟩,
  ⟨9292840721, 3, [2, 2, 2, 2, 5, 19, 6113711]⟩,
  ⟨373, 2, [2, 2, 3, 31]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨459317, 2, [2, 2, 11, 11, 13, 73]⟩,
  ⟨4454456267, 2, [2, 13, 373, 459317]⟩,
  ⟨26726737603, 2, [2, 3, 4454456267]⟩,
  ⟨14699705681651, 2, [2, 5, 5, 11, 26726737603]⟩,
  ⟨259739185629476383999398730531, 2, [2, 3, 3, 5, 37, 571, 9292840721, 14699705681651]⟩,
  ⟨359687424377961714750891763743933975334959200103759485840227631801, 11, [2, 2, 2, 5, 5, 7, 47, 185381743, 113525892453255175870387, 259739185629476383999398730531]⟩]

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

namespace Case329

private abbrev primes : List ℕ := [3, 43, 283, 659, 165768537521, 762394321774681, 359687424377961714750891763743933975334959200103759485840227631801]
private abbrev total : ℕ := 2^329+1

private def divisors : List ℕ := [1, 3, 43, 129, 283, 659, 849, 1977, 12169, 28337, 36507, 85011, 186497, 559491, 8019371, 24058113, 165768537521, 497305612563, 7128047113403, 21384141340209, 46912496118443, 109241466226339, 140737488355329, 327724398679017, 762394321774681, 2017237333093049, 2287182965324043, 4697383047732577, 6051711999279147, 14092149143197731, 30915334942053937, 32782955836311283, 92746004826161811, 98348867508933849, 215757593062234723, 502417858049514779, 647272779186704169, 1329359402508319291, 1507253574148544337, 3988078207524957873, 9277576501676093089, 21603967896129135497, 27832729505028279267, 64811903688387406491, 142184253828012682457, 426552761484038047371, 6113922914604545345651, 18341768743813636036953, 126380991734903554656305801, 379142975204710663968917403, 5434382644600852850221149443, 16303147933802558550663448329, 35765820660977705967734541683, 83285073553301442518505522859, 107297461982933117903203625049, 249855220659904327555516568577, 1537930288422041356612585292369, 3581258162791962028295737482937, 4613790865266124069837755877107, 10743774488375886084887212448811, 23569675815584308232737062969097, 70709027446752924698211188907291, 1013496060070125254007693707671171, 3040488180210375762023081123013513, 359687424377961714750891763743933975334959200103759485840227631801, 1079062273133885144252675291231801926004877600311278457520682895403, 15466559248252353734288345840989160939403245604461657891129788167443, 46399677744757061202865037522967482818209736813384973673389364502329, 101791541098963165274502369139533315019793453629363934492784419799683, 237034012665076770020837672307252489745738112868377501168710009356859, 305374623296889495823507107418599945059380360888091803478353259399049, 711102037995230310062513016921757469237214338605132503506130028070577, 4377036267255416106803601872999932545851118506062649183189730051386369, 10192462544598301110896019909211857059066738853340232550254530402344937, 13131108801766248320410805618999797637553355518187947549569190154159107, 30577387633794903332688059727635571177200216560020697650763591207034811, 67080625584216725915897061262952454598043885941750832830744932647991097, 201241876752650177747691183788857363794131657825252498492234797943973291, 2884466900121319214383573634306955547715887095495285811722032103863617171, 8653400700363957643150720902920866643147661286485857435166096311590851513, 59624858303829996597184700506396186626459872705404201421665442393385041305321, 178874574911489989791554101519188559879379618116212604264996327180155123915963, 2563868907064689853678942121775036024937774526332380661131614022915556776128803, 7691606721194069561036826365325108074813323578997141983394842068746670328386409, 16873834899983889037003270243310120815288143975629389002331320197327966689405843, 39292781622223967757544717633715086986837056112861368736877526537240742220206539, 50621504699951667111009810729930362445864431926888167006993960591983900068217529, 117878344866671903272634152901145260960511168338584106210632579611722226660619617, 274223649959517982486045569508984543423241482872270370850049962082554784152230481, 725574900699307228591140620462335195057390190952063727100246768485102567644451249, 822670949878553947458136708526953630269724448616811112550149886247664352456691443, 1689589609755630613574422858249748740433993412853038855685733641101351915468881177, 2176724702097921685773421861387005585172170572856191181300740305455307702933353747, 5068768829266891840723268574749246221301980238559116567057200923304055746406643531, 11119857199089382875385155090341369617274886879939767352536340010039130048318450537, 11791616948259273246899959488886335367199383763507625946552148369549855718545910683, 33359571597268148626155465271024108851824660639819302057609020030117390144955351611, 35374850844777819740699878466659006101598151290522877839656445108649567155637732049, 77605292938543589043550896171042625788777339652852514950564139269363003915081226123, 180713385323322350458304030306420814115916137212826174390182925012403602756319886979, 232815878815630767130652688513127877366332018958557544851692417808089011745243678369, 478153859560843463641561668884678893542820135837409996159062620431682592077693373091, 542140155969967051374912090919262442347748411638478523170548775037210808268959660937, 1434461578682530390924685006654036680628460407512229988477187861295047776233080119273, 3337027596357374328872688535354832908917425605072658142874257988582609168348492723289, 7770675568902861069707073303176095006984393900151525498777865775533354918521755140097, 10011082789072122986618065606064498726752276815217974428622773965747827505045478169867, 23312026706708583209121219909528285020953181700454576496333597326600064755565265420291, 51141888046500225179700040576717090394804266831229807352421767778510219580038528015057, 153425664139500675539100121730151271184412800493689422057265303335530658740115584045171, 2199101185999509682727101744798834886976583473742881716154136014475939441941656704647451, 6597303557998529048181305234396504660929750421228645148462408043427818325824970113942353, 45457653407459926810812265848065917833064659536955629820713091804206610036277074665488377601, 136372960222379780432436797544197753499193978610866889462139275412619830108831223996465132803, 1954679096520776852864927431466834466821780360089092082290662947580884231559914210616000236843, 5864037289562330558594782294400503400465341080267276246871988842742652694679742631848000710529, 12864515914311159287459871235002654746757298648958443239261804980590470640266412130333210861083, 29956593595516091768325283193875439851989610634853760051849927498972156013906592204556840839059, 38593547742933477862379613705007964240271895946875329717785414941771411920799236390999632583249, 89869780786548275304975849581626319555968831904561280155549782496916468041719776613670522517177, 553174184315379849360774463105114154110563841905213059288257614165390237531455721604328067026569, 1288133524607191946037987177336643913635553257298711682229546882455802708597983464795944156079537, 1659522552946139548082323389315342462331691525715639177864772842496170712594367164812984201079707, 3864400573821575838113961532009931740906659771896135046688640647367408125793950394387832468238611, 8477715987531053970436055143866749478113059809663614094673529482209120151935565593889585957453697, 25433147962593161911308165431600248434339179428990842284020588446627360455806696781668757872361091, 364541787463835320728750371186270227558861571815535406070961767734992166533229320537252196170508971, 1093625362391505962186251113558810682676584715446606218212885303204976499599687961611756588511526913]

set_option maxRecDepth 100000 in
private def t0 : Tree :=
  (.node 23801 (.node 13439 (.node 7295 (.node 4679 (.node 3620 (.node 2789 (.node 2605 (.node 2426 (.leaf (1,3,4,1,1)) (.node 2519 (.leaf (2,3,7,1,1)) (.leaf (2,4,2,2,1)))) (.node 2660 (.node 2609 (.leaf (1,3,8,2,1)) (.leaf (2,4,8,2,1))) (.node 2669 (.leaf (2,1,1,3,1)) (.leaf (2,4,1,3,1))))) (.node 3329 (.node 2909 (.node 2879 (.leaf (2,4,9,3,1)) (.leaf (2,4,4,4,1))) (.node 2939 (.leaf (2,4,6,4,1)) (.leaf (2,4,8,4,1)))) (.node 3509 (.node 3464 (.leaf (2,4,1,7,1)) (.leaf (2,4,10,7,1))) (.node 3524 (.leaf (2,4,2,8,1)) (.leaf (2,4,3,8,1)))))) (.node 4175 (.node 4034 (.node 3820 (.leaf (2,1,10,8,1)) (.node 3839 (.leaf (1,3,1,10,1)) (.leaf (2,4,2,10,1)))) (.node 4085 (.node 4070 (.leaf (2,4,4,11,1)) (.leaf (2,1,7,11,1))) (.node 4094 (.leaf (2,1,8,11,1)) (.leaf (2,4,8,11,1))))) (.node 4514 (.node 4289 (.node 4244 (.leaf (2,1,3,12,1)) (.leaf (2,4,7,12,1))) (.node 4505 (.leaf (2,4,10,12,1)) (.leaf (2,1,3,1,2)))) (.node 4556 (.node 4529 (.leaf (2,4,3,1,2)) (.leaf (2,4,4,1,2))) (.node 4604 (.leaf (2,3,6,1,2)) (.leaf (2,4,9,1,2))))))) (.node 6074 (.node 5111 (.node 4859 (.node 4685 (.leaf (2,4,3,2,2)) (.node 4844 (.leaf (2,1,4,2,2)) (.leaf (2,4,3,3,2)))) (.node 4919 (.node 4909 (.leaf (2,4,4,3,2)) (.leaf (1,1,8,3,2))) (.node 4946 (.leaf (2,4,8,3,2)) (.leaf (2,3,10,3,2))))) (.node 5774 (.node 5219 (.node 5140 (.leaf (2,3,10,4,2)) (.leaf (1,3,1,5,2))) (.node 5660 (.leaf (2,4,6,5,2)) (.leaf (2,1,3,8,2)))) (.node 5834 (.node 5819 (.leaf (2,4,10,8,2)) (.leaf (2,4,2,9,2))) (.node 6059 (.leaf (2,4,3,9,2)) (.leaf (2,4,7,10,2)))))) (.node 6719 (.node 6164 (.node 6089 (.leaf (2,4,8,10,2)) (.node 6134 (.leaf (2,4,9,10,2)) (.leaf (2,4,1,11,2)))) (.node 6434 (.node 6224 (.leaf (2,4,3,11,2)) (.leaf (2,4,7,11,2))) (.node 6629 (.leaf (2,4,10,12,2)) (.leaf (2,4,1,1,3))))) (.node 6799 (.node 6755 (.node 6731 (.leaf (2,4,7,1,3)) (.leaf (2,3,8,1,3))) (.node 6764 (.leaf (2,1,10,1,3)) (.leaf (2,4,10,1,3)))) (.node 6904 (.node 6824 (.leaf (1,1,2,2,3)) (.leaf (2,4,3,2,3))) (.node 6929 (.leaf (1,1,9,2,3)) (.leaf (2,4,10,2,3)))))))) (.node 11014 (.node 8579 (.node 8060 (.node 7415 (.node 7364 (.leaf (2,1,2,5,3)) (.node 7390 (.leaf (2,4,6,5,3)) (.leaf (1,3,8,5,3)))) (.node 7649 (.node 7619 (.leaf (2,1,10,5,3)) (.leaf (2,4,1,7,3))) (.node 7964 (.leaf (2,4,3,7,3)) (.leaf (2,4,2,9,3))))) (.node 8320 (.node 8234 (.node 8189 (.leaf (2,1,9,9,3)) (.leaf (2,4,6,10,3))) (.node 8270 (.leaf (2,4,9,10,3)) (.leaf (2,1,1,11,3)))) (.node 8489 (.node 8444 (.leaf (1,3,4,11,3)) (.leaf (2,4,1,12,3))) (.node 8531 (.leaf (2,4,4,12,3)) (.leaf (2,3,7,12,3)))))) (.node 10033 (.node 9536 (.node 9056 (.leaf (2,4,10,12,3)) (.node 9508 (.leaf (2,3,9,2,4)) (.leaf (1,4,6,5,4)))) (.node 9928 (.node 9853 (.leaf (2,3,8,5,4)) (.leaf (1,4,7,7,4))) (.node 10031 (.leaf (1,4,1,8,4)) (.leaf (2,3,8,8,4))))) (.node 10451 (.node 10340 (.node 10138 (.leaf (1,4,8,8,4)) (.leaf (1,4,4,9,4))) (.node 10424 (.leaf (2,1,7,10,4)) (.leaf (2,4,1,11,4)))) (.node 10934 (.node 10930 (.leaf (2,3,3,11,4)) (.leaf (1,3,2,1,5))) (.node 10984 (.leaf (2,4,2,1,5)) (.leaf (1,1,6,1,5))))))) (.node 12179 (.node 11549 (.node 11179 (.node 11020 (.leaf (1,1,8,1,5)) (.node 11039 (.leaf (1,3,8,1,5)) (.leaf (2,4,9,1,5)))) (.node 11354 (.node 11336 (.leaf (1,1,8,2,5)) (.leaf (2,3,7,3,5))) (.node 11501 (.leaf (2,4,8,3,5)) (.leaf (2,3,7,4,5))))) (.node 12028 (.node 11980 (.node 11669 (.leaf (2,4,10,4,5)) (.leaf (2,4,7,5,5))) (.node 11984 (.leaf (1,3,6,7,5)) (.leaf (2,4,6,7,5)))) (.node 12119 (.node 12029 (.leaf (1,4,9,7,5)) (.leaf (2,4,9,7,5))) (.node 12149 (.leaf (2,4,4,8,5)) (.leaf (2,4,6,8,5)))))) (.node 13181 (.node 12569 (.node 12449 (.node 12205 (.leaf (2,4,8,8,5)) (.leaf (1,3,10,8,5))) (.node 12494 (.leaf (2,4,4,10,5)) (.leaf (2,4,7,10,5)))) (.node 12868 (.node 12584 (.leaf (2,4,1,11,5)) (.leaf (2,4,2,11,5))) (.node 13160 (.leaf (1,4,10,12,5)) (.leaf (2,1,8,1,6))))) (.node 13319 (.node 13199 (.node 13184 (.leaf (2,3,9,1,6)) (.leaf (2,4,9,1,6))) (.node 13259 (.leaf (2,4,10,1,6)) (.leaf (2,4,3,2,6)))) (.node 13364 (.node 13340 (.leaf (2,4,7,2,6)) (.leaf (2,1,9,2,6))) (.node 13394 (.leaf (2,4,10,2,6)) (.leaf (2,4,1,3,6))))))))) (.node 17774 (.node 15569 (.node 14384 (.node 14054 (.node 13769 (.node 13505 (.leaf (2,4,4,3,6)) (.node 13724 (.leaf (2,1,9,3,6)) (.leaf (2,4,1,5,6)))) (.node 13805 (.node 13799 (.leaf (2,4,4,5,6)) (.leaf (2,4,6,5,6))) (.node 13859 (.leaf (2,1,7,5,6)) (.leaf (2,4,10,5,6))))) (.node 14249 (.node 14099 (.node 14084 (.leaf (2,4,1,7,6)) (.leaf (2,4,3,7,6))) (.node 14189 (.leaf (2,4,4,7,6)) (.leaf (2,4,10,7,6)))) (.node 14354 (.node 14324 (.leaf (2,4,3,8,6)) (.leaf (2,4,8,8,6))) (.node 14375 (.leaf (2,4,10,8,6)) (.leaf (2,1,1,9,6)))))) (.node 14924 (.node 14654 (.node 14429 (.leaf (2,4,1,9,6)) (.node 14639 (.leaf (2,4,4,9,6)) (.leaf (2,4,7,10,6)))) (.node 14804 (.node 14669 (.leaf (2,4,8,10,6)) (.leaf (2,4,9,10,6))) (.node 14879 (.leaf (2,4,7,11,6)) (.leaf (2,4,1,12,6))))) (.node 15344 (.node 15254 (.node 15014 (.leaf (2,4,4,12,6)) (.leaf (2,4,10,12,6))) (.node 15275 (.leaf (2,4,4,1,7)) (.leaf (2,1,6,1,7)))) (.node 15464 (.node 15404 (.leaf (2,4,10,1,7)) (.leaf (2,4,3,2,7))) (.node 15539 (.leaf (2,4,7,2,7)) (.leaf (2,4,1,3,7))))))) (.node 16991 (.node 16004 (.node 15674 (.node 15584 (.leaf (2,4,3,3,7)) (.node 15671 (.leaf (2,4,4,3,7)) (.leaf (2,3,10,3,7)))) (.node 15959 (.node 15703 (.leaf (2,4,10,3,7)) (.leaf (1,4,1,4,7))) (.node 15995 (.leaf (2,4,7,5,7)) (.leaf (2,1,10,5,7))))) (.node 16694 (.node 16213 (.node 16195 (.leaf (2,4,10,5,7)) (.leaf (1,3,1,7,7))) (.node 16469 (.leaf (1,4,2,7,7)) (.leaf (2,4,8,8,7)))) (.node 16948 (.node 16880 (.leaf (2,4,1,10,7)) (.leaf (2,1,3,11,7))) (.node 16960 (.leaf (1,4,7,11,7)) (.leaf (1,3,8,11,7)))))) (.node 17510 (.node 17159 (.node 17054 (.node 17024 (.leaf (2,3,10,11,7)) (.leaf (2,4,1,12,7))) (.node 17144 (.leaf (2,4,3,12,7)) (.leaf (2,4,9,12,7)))) (.node 17450 (.node 17429 (.leaf (2,4,10,12,7)) (.leaf (2,4,6,1,8))) (.node 17474 (.leaf (2,1,8,1,8)) (.leaf (2,4,9,1,8))))) (.node 17609 (.node 17519 (.node 17515 (.leaf (2,1,1,2,8)) (.leaf (1,3,1,2,8))) (.node 17549 (.leaf (2,4,1,2,8)) (.leaf (2,4,3,2,8)))) (.node 17684 (.node 17624 (.leaf (2,4,7,2,8)) (.leaf (2,4,8,2,8))) (.node 17729 (.leaf (2,4,1,3,8)) (.leaf (2,4,4,3,8)))))))) (.node 21775 (.node 18581 (.node 18104 (.node 17930 (.node 17819 (.leaf (2,4,7,3,8)) (.node 17864 (.leaf (2,4,10,3,8)) (.leaf (2,4,2,4,8)))) (.node 18059 (.node 17969 (.leaf (2,1,7,4,8)) (.leaf (2,4,9,4,8))) (.node 18086 (.leaf (2,4,4,5,8)) (.leaf (2,3,6,5,8))))) (.node 18419 (.node 18149 (.node 18119 (.leaf (2,4,7,5,8)) (.leaf (2,4,8,5,8))) (.node 18374 (.leaf (2,4,10,5,8)) (.leaf (2,4,3,7,8)))) (.node 18460 (.node 18425 (.leaf (2,4,6,7,8)) (.leaf (2,1,7,7,8))) (.node 18479 (.leaf (1,3,9,7,8)) (.leaf (2,4,10,7,8)))))) (.node 19124 (.node 18809 (.node 18629 (.leaf (2,3,6,8,8)) (.node 18689 (.leaf (2,4,9,8,8)) (.leaf (2,4,2,9,8)))) (.node 19034 (.node 18869 (.leaf (2,4,10,9,8)) (.leaf (2,4,3,10,8))) (.node 19049 (.leaf (2,4,3,11,8)) (.leaf (2,4,4,11,8))))) (.node 21644 (.node 19274 (.node 19139 (.leaf (2,4,9,11,8)) (.leaf (2,4,10,11,8))) (.node 19304 (.leaf (2,4,8,12,8)) (.leaf (2,4,10,12,8)))) (.node 21764 (.node 21734 (.leaf (2,4,1,1,10)) (.leaf (2,4,7,1,10))) (.node 21770 (.leaf (2,4,9,1,10)) (.leaf (2,1,10,1,10))))))) (.node 22724 (.node 22214 (.node 22004 (.node 21821 (.leaf (1,3,10,1,10)) (.node 21914 (.leaf (2,3,2,2,10)) (.leaf (2,4,8,2,10)))) (.node 22130 (.node 22109 (.leaf (2,4,3,3,10)) (.leaf (2,4,10,3,10))) (.node 22139 (.leaf (2,1,1,4,10)) (.leaf (2,4,1,4,10))))) (.node 22634 (.node 22304 (.node 22220 (.leaf (2,4,6,4,10)) (.leaf (2,1,7,4,10))) (.node 22334 (.leaf (2,4,1,5,10)) (.leaf (2,4,3,5,10)))) (.node 22660 (.node 22649 (.leaf (2,4,1,7,10)) (.leaf (2,4,2,7,10))) (.node 22705 (.leaf (1,3,3,7,10)) (.leaf (1,3,6,7,10)))))) (.node 23324 (.node 22964 (.node 22886 (.node 22874 (.leaf (2,4,7,7,10)) (.leaf (2,4,6,8,10))) (.node 22925 (.leaf (2,3,7,8,10)) (.leaf (2,1,10,8,10)))) (.node 23245 (.node 23219 (.leaf (2,4,1,9,10)) (.leaf (2,4,7,10,10))) (.node 23264 (.leaf (1,3,9,10,10)) (.leaf (2,4,10,10,10))))) (.node 23405 (.node 23339 (.node 23336 (.leaf (2,4,3,11,10)) (.leaf (2,3,4,11,10))) (.node 23369 (.leaf (2,4,4,11,10)) (.leaf (2,4,6,11,10)))) (.node 23530 (.node 23414 (.leaf (2,1,9,11,10)) (.leaf (2,4,9,11,10))) (.node 23594 (.leaf (1,3,6,12,10)) (.leaf (2,4,10,12,10)))))))))) (.node 32699 (.node 28544 (.node 26624 (.node 25484 (.node 24449 (.node 24059 (.node 23819 (.leaf (2,3,2,1,11)) (.node 23879 (.leaf (2,4,3,1,11)) (.leaf (2,4,7,1,11)))) (.node 24119 (.node 24065 (.leaf (2,4,8,2,11)) (.leaf (2,1,9,2,11))) (.node 24440 (.leaf (2,4,1,3,11)) (.leaf (2,1,1,5,11))))) (.node 25064 (.node 24850 (.node 24815 (.leaf (2,4,1,5,11)) (.leaf (2,1,4,7,11))) (.node 24989 (.leaf (1,3,6,7,11)) (.leaf (2,4,4,8,11)))) (.node 25304 (.node 25244 (.leaf (2,4,9,8,11)) (.leaf (2,4,10,9,11))) (.node 25385 (.leaf (2,4,3,10,11)) (.leaf (2,1,9,10,11)))))) (.node 26234 (.node 26129 (.node 25964 (.leaf (2,4,4,11,11)) (.node 26024 (.leaf (2,4,3,1,12)) (.leaf (2,4,7,1,12)))) (.node 26189 (.node 26144 (.leaf (2,4,3,2,12)) (.leaf (2,4,4,2,12))) (.node 26204 (.leaf (2,4,7,2,12)) (.leaf (2,4,8,2,12))))) (.node 26354 (.node 26264 (.node 26263 (.leaf (2,4,10,2,12)) (.leaf (1,4,1,3,12))) (.node 26308 (.leaf (2,4,1,3,12)) (.leaf (1,4,4,3,12)))) (.node 26399 (.node 26375 (.leaf (2,4,7,3,12)) (.leaf (2,1,9,3,12))) (.node 26519 (.leaf (2,4,10,3,12)) (.leaf (2,4,7,4,12))))))) (.node 27824 (.node 27539 (.node 27029 (.node 26924 (.leaf (2,4,3,5,12)) (.node 26954 (.leaf (2,4,1,7,12)) (.leaf (2,4,3,7,12)))) (.node 27215 (.node 27059 (.leaf (2,4,8,7,12)) (.leaf (2,4,10,7,12))) (.node 27419 (.leaf (2,1,10,8,12)) (.leaf (2,4,1,10,12))))) (.node 27701 (.node 27614 (.node 27554 (.leaf (2,4,9,10,12)) (.leaf (2,4,10,10,12))) (.node 27629 (.leaf (2,4,3,11,12)) (.leaf (2,4,4,11,12)))) (.node 27710 (.node 27704 (.leaf (2,3,9,11,12)) (.leaf (2,4,9,11,12))) (.node 27794 (.leaf (2,1,10,11,12)) (.leaf (2,4,4,12,12)))))) (.node 28274 (.node 27884 (.node 27839 (.leaf (2,4,6,12,12)) (.node 27860 (.leaf (2,4,7,12,12)) (.leaf (2,1,9,12,12)))) (.node 28169 (.node 28109 (.leaf (2,4,10,12,12)) (.leaf (2,4,3,1,13))) (.node 28214 (.leaf (2,4,7,1,13)) (.leaf (2,4,10,1,13))))) (.node 28379 (.node 28340 (.node 28334 (.leaf (2,4,3,2,13)) (.leaf (2,4,7,2,13))) (.node 28364 (.leaf (2,1,8,2,13)) (.leaf (2,4,9,2,13)))) (.node 28445 (.node 28409 (.leaf (2,4,10,2,13)) (.leaf (2,4,1,3,13))) (.node 28514 (.leaf (2,1,4,3,13)) (.leaf (2,4,8,3,13)))))))) (.node 30506 (.node 29605 (.node 28841 (.node 28709 (.node 28649 (.leaf (2,4,10,3,13)) (.node 28685 (.leaf (2,4,6,4,13)) (.leaf (2,1,9,4,13)))) (.node 28784 (.node 28739 (.leaf (2,4,10,4,13)) (.leaf (2,4,1,5,13))) (.node 28829 (.leaf (2,4,4,5,13)) (.leaf (2,4,7,5,13))))) (.node 29171 (.node 29069 (.node 28874 (.leaf (2,3,8,5,13)) (.leaf (2,4,10,5,13))) (.node 29099 (.leaf (2,4,1,7,13)) (.leaf (2,4,3,7,13)))) (.node 29279 (.node 29189 (.leaf (2,3,8,7,13)) (.leaf (2,4,9,7,13))) (.node 29309 (.leaf (2,4,4,8,13)) (.leaf (2,4,6,8,13)))))) (.node 30029 (.node 29729 (.node 29609 (.leaf (1,3,4,10,13)) (.node 29660 (.leaf (2,4,4,10,13)) (.leaf (2,1,8,10,13)))) (.node 29890 (.node 29744 (.leaf (2,4,1,11,13)) (.leaf (2,4,2,11,13))) (.node 30014 (.leaf (1,3,1,12,13)) (.leaf (2,4,9,12,13))))) (.node 30299 (.node 30224 (.node 30220 (.leaf (2,4,10,12,13)) (.leaf (1,3,1,1,14))) (.node 30269 (.leaf (2,4,1,1,14)) (.leaf (2,4,4,1,14)))) (.node 30389 (.node 30359 (.leaf (2,4,6,1,14)) (.leaf (2,4,10,1,14))) (.node 30500 (.leaf (2,4,1,2,14)) (.leaf (2,1,9,2,14))))))) (.node 31451 (.node 30929 (.node 30719 (.node 30584 (.leaf (2,3,9,2,14)) (.node 30629 (.leaf (2,4,3,3,14)) (.leaf (2,4,6,3,14)))) (.node 30884 (.node 30839 (.leaf (2,4,1,4,14)) (.leaf (2,4,9,4,14))) (.node 30898 (.leaf (2,4,1,5,14)) (.leaf (1,4,2,5,14))))) (.node 30989 (.node 30965 (.node 30959 (.leaf (2,4,4,5,14)) (.leaf (2,4,6,5,14))) (.node 30974 (.leaf (2,1,7,5,14)) (.leaf (2,4,7,5,14)))) (.node 31280 (.node 31244 (.leaf (2,4,8,5,14)) (.leaf (2,4,3,7,14))) (.node 31334 (.leaf (2,1,6,7,14)) (.leaf (2,4,9,7,14)))))) (.node 32174 (.node 31814 (.node 31664 (.node 31484 (.leaf (2,3,6,8,14)) (.leaf (2,4,8,8,14))) (.node 31730 (.leaf (2,4,9,9,14)) (.leaf (2,1,3,10,14)))) (.node 31904 (.node 31829 (.leaf (2,4,8,10,14)) (.leaf (2,4,9,10,14))) (.node 32009 (.leaf (2,4,3,11,14)) (.leaf (2,4,10,11,14))))) (.node 32450 (.node 32411 (.node 32399 (.leaf (2,4,10,12,14)) (.leaf (2,4,3,1,15))) (.node 32444 (.leaf (2,3,4,1,15)) (.leaf (2,4,6,1,15)))) (.node 32504 (.node 32495 (.leaf (2,1,7,1,15)) (.leaf (2,1,10,1,15))) (.node 32534 (.leaf (2,4,10,1,15)) (.leaf (2,4,1,2,15))))))))) (.node 36704 (.node 34588 (.node 33494 (.node 33074 (.node 32834 (.node 32734 (.leaf (2,4,1,3,15)) (.node 32819 (.leaf (1,1,4,3,15)) (.leaf (2,4,9,3,15)))) (.node 33029 (.node 32990 (.leaf (2,4,10,3,15)) (.leaf (2,1,10,4,15))) (.node 33065 (.leaf (2,4,1,5,15)) (.leaf (2,1,4,5,15))))) (.node 33389 (.node 33349 (.node 33119 (.leaf (2,4,4,5,15)) (.leaf (2,4,7,5,15))) (.node 33359 (.leaf (1,1,1,7,15)) (.leaf (2,4,1,7,15)))) (.node 33449 (.node 33395 (.leaf (2,4,3,7,15)) (.leaf (2,1,4,7,15))) (.node 33479 (.leaf (2,4,7,7,15)) (.leaf (2,4,9,7,15)))))) (.node 34154 (.node 33785 (.node 33524 (.leaf (2,4,10,7,15)) (.node 33554 (.leaf (2,4,1,8,15)) (.leaf (2,4,3,8,15)))) (.node 34085 (.node 34064 (.leaf (2,1,8,9,15)) (.leaf (2,4,4,11,15))) (.node 34129 (.leaf (2,1,6,11,15)) (.leaf (1,1,9,11,15))))) (.node 34274 (.node 34214 (.node 34210 (.leaf (2,4,10,11,15)) (.leaf (1,3,3,12,15))) (.node 34250 (.leaf (2,4,3,12,15)) (.leaf (2,1,6,12,15)))) (.node 34319 (.node 34289 (.leaf (2,4,7,12,15)) (.leaf (2,4,8,12,15))) (.node 34514 (.leaf (2,4,10,12,15)) (.leaf (2,4,1,1,16))))))) (.node 35540 (.node 34799 (.node 34649 (.node 34619 (.leaf (1,4,6,1,16)) (.node 34646 (.leaf (2,4,8,1,16)) (.leaf (2,3,10,1,16)))) (.node 34769 (.node 34709 (.leaf (2,4,10,1,16)) (.leaf (2,4,3,2,16))) (.node 34784 (.leaf (2,4,7,2,16)) (.leaf (2,4,8,2,16))))) (.node 35054 (.node 34844 (.node 34814 (.leaf (2,4,9,2,16)) (.leaf (2,4,10,2,16))) (.node 34889 (.leaf (2,4,1,3,16)) (.leaf (2,4,4,3,16)))) (.node 35219 (.node 35174 (.leaf (2,4,4,4,16)) (.leaf (2,4,1,5,16))) (.node 35309 (.leaf (2,4,4,5,16)) (.leaf (2,4,10,5,16)))))) (.node 36134 (.node 35905 (.node 35605 (.node 35579 (.leaf (2,1,4,7,16)) (.leaf (2,4,6,7,16))) (.node 35714 (.leaf (1,3,8,7,16)) (.leaf (2,4,4,8,16)))) (.node 36095 (.node 35909 (.leaf (1,3,6,9,16)) (.leaf (2,4,6,9,16))) (.node 36119 (.leaf (2,1,8,10,16)) (.leaf (2,4,9,10,16))))) (.node 36275 (.node 36209 (.node 36179 (.leaf (2,4,10,10,16)) (.leaf (2,4,2,11,16))) (.node 36254 (.leaf (2,4,4,11,16)) (.leaf (2,4,7,11,16)))) (.node 36464 (.node 36284 (.leaf (2,1,9,11,16)) (.leaf (2,4,9,11,16))) (.node 36659 (.leaf (2,4,10,12,16)) (.leaf (2,4,1,1,17)))))))) (.node 38444 (.node 37409 (.node 37094 (.node 36914 (.node 36749 (.leaf (2,4,4,1,17)) (.node 36866 (.leaf (2,4,7,1,17)) (.leaf (2,3,4,2,17)))) (.node 37004 (.node 36959 (.leaf (2,4,7,2,17)) (.leaf (2,4,10,2,17))) (.node 37061 (.leaf (2,4,2,3,17)) (.leaf (2,3,6,3,17))))) (.node 37259 (.node 37168 (.node 37108 (.leaf (2,4,8,3,17)) (.leaf (1,4,9,3,17))) (.node 37175 (.leaf (1,4,2,4,17)) (.leaf (2,1,3,4,17)))) (.node 37364 (.node 37349 (.leaf (2,4,8,4,17)) (.leaf (2,4,3,5,17))) (.node 37394 (.leaf (2,4,4,5,17)) (.leaf (2,4,6,5,17)))))) (.node 37900 (.node 37690 (.node 37649 (.leaf (2,4,7,5,17)) (.node 37679 (.leaf (2,4,1,7,17)) (.leaf (2,4,3,7,17)))) (.node 37769 (.node 37694 (.leaf (1,3,4,7,17)) (.leaf (2,4,4,7,17))) (.node 37784 (.leaf (2,4,9,7,17)) (.leaf (2,4,10,7,17))))) (.node 38300 (.node 38021 (.node 37904 (.leaf (1,3,7,8,17)) (.leaf (2,4,7,8,17))) (.node 38234 (.leaf (2,3,4,9,17)) (.leaf (2,4,7,10,17)))) (.node 38384 (.node 38354 (.leaf (2,1,1,11,17)) (.leaf (2,4,4,11,17))) (.node 38429 (.leaf (2,4,6,11,17)) (.leaf (2,4,9,11,17))))))) (.node 39554 (.node 38999 (.node 38609 (.node 38473 (.leaf (2,4,10,11,17)) (.node 38549 (.leaf (1,4,1,12,17)) (.leaf (2,4,6,12,17)))) (.node 38900 (.node 38834 (.leaf (2,4,10,12,17)) (.leaf (2,4,3,1,18))) (.node 38924 (.leaf (2,1,8,1,18)) (.leaf (2,4,9,1,18))))) (.node 39299 (.node 39224 (.node 39206 (.leaf (2,4,3,2,18)) (.leaf (2,3,6,3,18))) (.node 39239 (.leaf (2,4,7,3,18)) (.leaf (2,4,8,3,18)))) (.node 39365 (.node 39343 (.leaf (2,4,1,4,18)) (.leaf (1,4,4,4,18))) (.node 39374 (.leaf (2,1,6,4,18)) (.leaf (2,4,6,4,18)))))) (.node 40154 (.node 39839 (.node 39794 (.node 39583 (.leaf (2,4,7,5,18)) (.leaf (1,4,9,5,18))) (.node 39814 (.leaf (2,4,1,7,18)) (.leaf (1,1,3,7,18)))) (.node 40064 (.node 39874 (.leaf (2,4,4,7,18)) (.leaf (1,1,7,7,18))) (.node 40139 (.leaf (2,4,8,8,18)) (.leaf (2,4,2,9,18))))) (.node 40420 (.node 40289 (.node 40243 (.leaf (2,4,3,9,18)) (.leaf (1,4,9,9,18))) (.node 40409 (.leaf (2,4,1,10,18)) (.leaf (2,4,9,10,18)))) (.node 40499 (.node 40454 (.leaf (1,3,10,10,18)) (.leaf (2,4,1,11,18))) (.node 40729 (.leaf (2,4,4,11,18)) (.leaf (1,1,9,12,18)))))))))))

set_option maxRecDepth 100000 in
private def t1 : Tree :=
  (.node 22865 (.node 13438 (.node 7424 (.node 5105 (.node 2939 (.node 2534 (.node 2429 (.node 2420 (.leaf (2,3,1,1,1)) (.leaf (2,1,7,1,1))) (.node 2459 (.leaf (2,4,7,1,1)) (.leaf (2,4,9,1,1)))) (.node 2774 (.node 2639 (.leaf (2,4,3,2,1)) (.leaf (2,4,10,2,1))) (.node 2861 (.leaf (2,4,8,3,1)) (.node 2864 (.leaf (2,3,3,4,1)) (.leaf (2,4,3,4,1)))))) (.node 4244 (.node 3359 (.node 3320 (.leaf (2,4,8,4,1)) (.leaf (2,1,1,7,1))) (.node 3659 (.leaf (2,4,3,7,1)) (.node 3779 (.leaf (2,4,1,9,1)) (.leaf (2,4,9,9,1))))) (.node 4859 (.node 4559 (.leaf (2,4,7,12,1)) (.leaf (2,4,6,1,2))) (.node 4931 (.leaf (2,4,4,3,2)) (.node 4934 (.leaf (2,3,9,3,2)) (.leaf (2,4,9,3,2))))))) (.node 6719 (.node 5735 (.node 5210 (.node 5140 (.leaf (2,1,10,4,2)) (.leaf (1,3,1,5,2))) (.node 5231 (.leaf (2,1,6,5,2)) (.node 5474 (.leaf (2,3,7,5,2)) (.leaf (2,4,1,7,2))))) (.node 6224 (.node 6059 (.leaf (2,1,8,8,2)) (.leaf (2,4,7,10,2))) (.node 6299 (.leaf (2,4,7,11,2)) (.node 6416 (.leaf (2,4,1,12,2)) (.leaf (2,3,9,12,2)))))) (.node 7004 (.node 6821 (.node 6724 (.leaf (2,4,7,1,3)) (.leaf (1,1,8,1,3))) (.node 6980 (.leaf (2,3,3,2,3)) (.node 7001 (.leaf (2,1,3,3,3)) (.leaf (2,3,4,3,3))))) (.node 7064 (.node 7030 (.leaf (2,4,4,3,3)) (.leaf (1,3,6,3,3))) (.node 7379 (.leaf (2,4,8,3,3)) (.node 7393 (.leaf (2,4,7,5,3)) (.leaf (1,4,8,5,3)))))))) (.node 11264 (.node 9449 (.node 8120 (.node 7864 (.node 7640 (.leaf (2,4,10,5,3)) (.leaf (2,1,3,7,3))) (.node 7910 (.leaf (1,1,7,8,3)) (.leaf (2,1,10,8,3)))) (.node 8969 (.node 8489 (.leaf (2,1,2,10,3)) (.leaf (2,4,4,12,3))) (.node 9209 (.leaf (2,4,3,2,4)) (.node 9311 (.leaf (2,4,8,3,4)) (.leaf (2,3,4,4,4)))))) (.node 10589 (.node 9839 (.node 9509 (.leaf (2,4,2,5,4)) (.leaf (2,4,6,5,4))) (.node 10205 (.leaf (2,4,6,7,4)) (.node 10354 (.leaf (2,1,9,9,4)) (.leaf (1,1,8,10,4))))) (.node 10634 (.node 10625 (.leaf (2,4,1,12,4)) (.leaf (2,1,4,12,4))) (.node 10919 (.leaf (2,4,4,12,4)) (.node 11039 (.leaf (2,4,1,1,5)) (.leaf (2,4,9,1,5))))))) (.node 12764 (.node 12029 (.node 11410 (.node 11365 (.leaf (2,4,2,3,5)) (.leaf (1,3,9,3,5))) (.node 11486 (.leaf (1,3,1,4,5)) (.node 12014 (.leaf (2,3,6,4,5)) (.leaf (2,4,8,7,5))))) (.node 12449 (.node 12185 (.leaf (2,4,9,7,5)) (.leaf (2,1,9,8,5))) (.node 12530 (.leaf (2,4,4,10,5)) (.node 12581 (.leaf (2,1,10,10,5)) (.leaf (2,3,2,11,5)))))) (.node 13319 (.node 13105 (.node 13064 (.leaf (2,4,3,12,5)) (.leaf (2,4,1,1,6))) (.node 13169 (.leaf (1,3,4,1,6)) (.node 13199 (.leaf (2,4,8,1,6)) (.leaf (2,4,10,1,6))))) (.node 13364 (.node 13345 (.leaf (2,4,7,2,6)) (.leaf (1,3,9,2,6))) (.node 13424 (.leaf (2,4,10,2,6)) (.node 13435 (.leaf (2,4,3,3,6)) (.leaf (1,3,4,3,6))))))))) (.node 16625 (.node 15344 (.node 14260 (.node 13765 (.node 13529 (.node 13514 (.leaf (1,4,4,3,6)) (.leaf (2,4,9,3,6))) (.node 13600 (.leaf (2,4,10,3,6)) (.leaf (1,3,4,4,6)))) (.node 13799 (.node 13769 (.leaf (1,3,4,5,6)) (.leaf (2,4,4,5,6))) (.node 14180 (.leaf (2,4,6,5,6)) (.node 14186 (.leaf (2,1,10,7,6)) (.leaf (2,3,10,7,6)))))) (.node 14879 (.node 14384 (.node 14309 (.leaf (1,3,4,8,6)) (.leaf (2,4,7,8,6))) (.node 14425 (.leaf (2,4,1,9,6)) (.node 14755 (.leaf (1,3,4,9,6)) (.leaf (1,3,4,11,6))))) (.node 14920 (.node 14909 (.leaf (2,4,1,12,6)) (.leaf (2,4,3,12,6))) (.node 14996 (.leaf (1,3,4,12,6)) (.node 15290 (.leaf (2,3,9,12,6)) (.leaf (2,1,7,1,7))))))) (.node 15770 (.node 15539 (.node 15460 (.node 15439 (.leaf (2,4,10,1,7)) (.leaf (1,1,6,2,7))) (.node 15461 (.leaf (1,3,7,2,7)) (.node 15535 (.leaf (2,3,7,2,7)) (.leaf (1,3,1,3,7))))) (.node 15560 (.node 15545 (.leaf (2,4,1,3,7)) (.leaf (2,1,2,3,7))) (.node 15584 (.leaf (2,1,3,3,7)) (.node 15635 (.leaf (2,4,4,3,7)) (.leaf (2,1,8,3,7)))))) (.node 16295 (.node 15965 (.node 15836 (.leaf (2,1,6,4,7)) (.leaf (2,3,10,4,7))) (.node 16274 (.leaf (2,1,8,5,7)) (.node 16286 (.leaf (2,4,6,7,7)) (.leaf (2,3,7,7,7))))) (.node 16405 (.node 16319 (.leaf (2,1,8,7,7)) (.leaf (2,4,9,7,7))) (.node 16460 (.leaf (1,3,4,8,7)) (.node 16534 (.leaf (2,1,8,8,7)) (.leaf (1,1,2,9,7)))))))) (.node 18479 (.node 17428 (.node 17023 (.node 16895 (.node 16790 (.leaf (2,1,8,9,7)) (.leaf (2,1,8,10,7))) (.node 16904 (.leaf (2,1,4,11,7)) (.node 16994 (.leaf (2,4,4,11,7)) (.leaf (2,4,10,11,7))))) (.node 17144 (.node 17120 (.leaf (1,4,1,12,7)) (.leaf (2,1,8,12,7))) (.node 17360 (.leaf (2,4,9,12,7)) (.node 17384 (.leaf (2,1,2,1,8)) (.leaf (2,4,3,1,8)))))) (.node 17714 (.node 17516 (.node 17429 (.leaf (1,4,6,1,8)) (.leaf (2,4,6,1,8))) (.node 17564 (.leaf (2,3,1,2,8)) (.node 17654 (.leaf (2,4,4,2,8)) (.leaf (2,4,10,2,8))))) (.node 18014 (.node 17959 (.leaf (2,4,3,3,8)) (.leaf (1,1,9,4,8))) (.node 18341 (.leaf (2,4,1,5,8)) (.node 18434 (.leaf (2,3,1,7,8)) (.leaf (2,4,7,7,8))))))) (.node 21659 (.node 18995 (.node 18545 (.node 18539 (.leaf (2,4,10,7,8)) (.leaf (2,4,3,8,8))) (.node 18944 (.leaf (2,1,4,8,8)) (.node 18956 (.leaf (2,4,8,10,8)) (.leaf (2,3,9,10,8))))) (.node 19139 (.node 19124 (.leaf (2,1,1,11,8)) (.leaf (2,4,9,11,8))) (.node 19169 (.leaf (2,4,10,11,8)) (.node 19259 (.leaf (2,4,1,12,8)) (.leaf (2,4,7,12,8)))))) (.node 22151 (.node 21689 (.node 21680 (.leaf (2,4,2,1,10)) (.leaf (2,1,4,1,10))) (.node 21734 (.leaf (2,4,4,1,10)) (.node 21830 (.leaf (2,4,7,1,10)) (.leaf (2,1,3,2,10))))) (.node 22334 (.node 22325 (.leaf (2,3,2,4,10)) (.leaf (2,1,3,5,10))) (.node 22670 (.leaf (2,4,3,5,10)) (.node 22754 (.leaf (2,1,4,7,10)) (.leaf (2,4,9,7,10)))))))))) (.node 31445 (.node 27194 (.node 25400 (.node 24029 (.node 23480 (.node 23264 (.node 22955 (.leaf (2,1,6,8,10)) (.leaf (2,1,1,9,10))) (.node 23324 (.leaf (2,4,10,10,10)) (.leaf (2,4,3,11,10)))) (.node 23549 (.node 23495 (.leaf (2,1,3,12,10)) (.leaf (2,1,4,12,10))) (.node 23879 (.leaf (2,4,7,12,10)) (.node 23909 (.leaf (2,4,7,1,11)) (.leaf (2,4,9,1,11)))))) (.node 24779 (.node 24149 (.node 24059 (.leaf (2,4,6,2,11)) (.leaf (2,4,8,2,11))) (.node 24224 (.leaf (2,4,3,3,11)) (.node 24310 (.leaf (2,4,8,3,11)) (.leaf (1,3,3,4,11))))) (.node 25064 (.node 25025 (.leaf (2,4,1,7,11)) (.leaf (2,1,7,8,11))) (.node 25076 (.leaf (2,4,9,8,11)) (.node 25273 (.leaf (2,3,10,8,11)) (.leaf (1,4,1,10,11))))))) (.node 26204 (.node 26060 (.node 25694 (.node 25625 (.leaf (2,1,10,10,11)) (.leaf (2,1,3,12,11))) (.node 25934 (.leaf (2,4,7,12,11)) (.node 25979 (.leaf (2,4,1,1,12)) (.leaf (2,4,4,1,12))))) (.node 26069 (.node 26068 (.leaf (2,1,10,1,12)) (.leaf (1,4,10,1,12))) (.node 26098 (.leaf (2,4,10,1,12)) (.node 26189 (.leaf (1,4,1,2,12)) (.leaf (2,4,7,2,12)))))) (.node 26954 (.node 26336 (.node 26260 (.leaf (2,4,8,2,12)) (.leaf (1,3,1,3,12))) (.node 26390 (.leaf (2,3,6,3,12)) (.node 26669 (.leaf (2,1,10,3,12)) (.leaf (2,4,6,5,12))))) (.node 27059 (.node 27056 (.leaf (2,4,3,7,12)) (.leaf (2,3,10,7,12))) (.node 27170 (.leaf (2,4,10,7,12)) (.node 27191 (.leaf (2,1,7,8,12)) (.leaf (2,3,8,8,12)))))))) (.node 29159 (.node 28198 (.node 27785 (.node 27335 (.node 27268 (.leaf (2,4,8,8,12)) (.leaf (1,4,2,9,12))) (.node 27449 (.leaf (2,1,7,9,12)) (.node 27749 (.leaf (2,4,3,10,12)) (.leaf (2,4,1,12,12))))) (.node 27823 (.node 27821 (.leaf (2,1,4,12,12)) (.leaf (2,3,6,12,12))) (.node 27824 (.leaf (1,4,6,12,12)) (.node 28079 (.leaf (2,4,6,12,12)) (.leaf (2,4,1,1,13)))))) (.node 28580 (.node 28439 (.node 28310 (.leaf (1,4,9,1,13)) (.leaf (2,1,6,2,13))) (.node 28544 (.leaf (2,4,3,3,13)) (.node 28571 (.leaf (2,4,10,3,13)) (.leaf (2,3,1,4,13))))) (.node 28784 (.node 28595 (.leaf (2,1,2,4,13)) (.leaf (2,1,3,4,13))) (.node 28864 (.leaf (2,4,4,5,13)) (.node 28874 (.leaf (1,1,10,5,13)) (.leaf (2,4,10,5,13))))))) (.node 29924 (.node 29564 (.node 29204 (.node 29203 (.leaf (2,4,7,7,13)) (.leaf (1,4,10,7,13))) (.node 29345 (.leaf (2,4,10,7,13)) (.node 29390 (.leaf (2,1,9,8,13)) (.leaf (2,1,1,9,13))))) (.node 29765 (.node 29744 (.leaf (2,4,1,10,13)) (.leaf (2,4,2,11,13))) (.node 29840 (.leaf (2,1,4,11,13)) (.node 29849 (.leaf (2,1,9,11,13)) (.leaf (2,4,9,11,13)))))) (.node 30793 (.node 30575 (.node 30389 (.leaf (2,4,3,12,13)) (.leaf (2,4,1,2,14))) (.node 30599 (.leaf (2,1,3,3,14)) (.node 30785 (.leaf (2,4,4,3,14)) (.leaf (2,1,6,4,14))))) (.node 31004 (.node 30884 (.leaf (1,4,6,4,14)) (.leaf (2,4,1,5,14))) (.node 31393 (.leaf (2,4,9,5,14)) (.node 31406 (.leaf (1,4,2,8,14)) (.leaf (2,3,3,8,14))))))))) (.node 36449 (.node 33974 (.node 32639 (.node 31880 (.node 31588 (.node 31565 (.leaf (2,1,6,8,14)) (.leaf (2,1,3,9,14))) (.node 31736 (.leaf (1,4,4,9,14)) (.leaf (2,3,3,10,14)))) (.node 32069 (.node 32009 (.leaf (2,1,2,11,14)) (.leaf (2,4,10,11,14))) (.node 32465 (.leaf (2,4,3,12,14)) (.node 32549 (.leaf (2,1,8,1,15)) (.leaf (2,4,2,2,15)))))) (.node 33389 (.node 32699 (.node 32668 (.leaf (2,4,8,2,15)) (.leaf (1,4,10,2,15))) (.node 32825 (.leaf (2,4,1,3,15)) (.node 32834 (.leaf (2,1,10,3,15)) (.leaf (2,4,10,3,15))))) (.node 33479 (.node 33446 (.leaf (2,4,3,7,15)) (.leaf (2,3,7,7,15))) (.node 33965 (.leaf (2,4,9,7,15)) (.node 33971 (.leaf (2,1,9,10,15)) (.leaf (2,3,9,10,15))))))) (.node 35309 (.node 34525 (.node 34019 (.node 33989 (.leaf (2,4,9,10,15)) (.leaf (2,4,10,10,15))) (.node 34280 (.leaf (2,4,1,11,15)) (.node 34289 (.leaf (2,1,8,12,15)) (.leaf (2,4,8,12,15))))) (.node 34724 (.node 34604 (.leaf (1,3,2,1,16)) (.leaf (2,4,7,1,16))) (.node 34945 (.leaf (2,4,4,2,16)) (.node 35200 (.leaf (1,3,8,3,16)) (.leaf (1,3,3,5,16)))))) (.node 35879 (.node 35666 (.node 35546 (.leaf (2,4,10,5,16)) (.leaf (2,3,4,7,16))) (.node 35795 (.leaf (2,3,1,8,16)) (.node 35804 (.leaf (2,1,10,8,16)) (.leaf (2,4,10,8,16))))) (.node 36155 (.node 35990 (.leaf (2,4,4,9,16)) (.leaf (2,1,1,10,16))) (.node 36329 (.leaf (2,1,1,11,16)) (.node 36341 (.leaf (2,4,1,12,16)) (.leaf (2,3,2,12,16)))))))) (.node 38900 (.node 37640 (.node 37154 (.node 36869 (.node 36659 (.leaf (2,4,9,12,16)) (.leaf (2,4,1,1,17))) (.node 36959 (.leaf (2,4,4,2,17)) (.node 37070 (.leaf (2,4,10,2,17)) (.leaf (2,1,7,3,17))))) (.node 37271 (.node 37244 (.leaf (2,4,1,4,17)) (.leaf (2,4,7,4,17))) (.node 37385 (.leaf (2,3,9,4,17)) (.node 37439 (.leaf (2,1,6,5,17)) (.leaf (2,4,9,5,17)))))) (.node 38339 (.node 37945 (.node 37739 (.leaf (2,1,1,7,17)) (.leaf (2,4,7,7,17))) (.node 38171 (.leaf (1,3,10,8,17)) (.node 38279 (.leaf (2,3,3,10,17)) (.leaf (2,4,10,10,17))))) (.node 38504 (.node 38350 (.leaf (2,4,3,11,17)) (.leaf (1,3,4,11,17))) (.node 38519 (.leaf (2,4,3,12,17)) (.node 38540 (.leaf (2,4,4,12,17)) (.leaf (2,1,6,12,17))))))) (.node 40619 (.node 39395 (.node 39299 (.node 39206 (.leaf (2,1,8,1,18)) (.leaf (2,3,6,3,18))) (.node 39380 (.leaf (2,4,1,4,18)) (.node 39386 (.leaf (2,1,7,4,18)) (.leaf (2,3,7,4,18))))) (.node 40154 (.node 39980 (.leaf (2,1,8,4,18)) (.leaf (2,1,3,8,18))) (.node 40196 (.leaf (2,4,3,9,18)) (.node 40280 (.leaf (2,3,6,9,18)) (.leaf (2,1,1,10,18)))))) (.node 40700 (.node 40649 (.node 40634 (.leaf (2,4,1,12,18)) (.leaf (2,4,2,12,18))) (.node 40664 (.leaf (2,4,3,12,18)) (.node 40694 (.leaf (2,4,4,12,18)) (.leaf (2,4,6,12,18))))) (.node 40724 (.node 40709 (.leaf (2,1,7,12,18)) (.leaf (2,4,7,12,18))) (.node 40735 (.leaf (2,4,8,12,18)) (.node 40739 (.leaf (1,3,9,12,18)) (.leaf (2,4,9,12,18)))))))))))

set_option maxRecDepth 100000 in
private def t2 : Tree :=
  (.node 18671 (.node 10490 (.node 6265 (.node 4166 (.node 3325 (.node 2785 (.node 2635 (.node 2465 (.node 2455 (.leaf (2,4,6,1,1)) (.leaf (1,3,9,1,1))) (.node 2510 (.leaf (2,1,10,1,1)) (.leaf (2,1,2,2,1)))) (.node 2665 (.node 2639 (.leaf (1,3,10,2,1)) (.leaf (2,4,10,2,1))) (.node 2680 (.leaf (1,3,1,3,1)) (.node 2756 (.leaf (1,3,2,3,1)) (.leaf (2,3,7,3,1)))))) (.node 2960 (.node 2900 (.node 2875 (.leaf (1,3,9,3,1)) (.leaf (1,3,4,4,1))) (.node 2915 (.leaf (2,1,6,4,1)) (.leaf (2,1,7,4,1)))) (.node 3065 (.node 2999 (.leaf (2,1,10,4,1)) (.leaf (2,4,1,5,1))) (.node 3071 (.leaf (2,1,6,5,1)) (.node 3089 (.leaf (2,3,6,5,1)) (.leaf (2,4,7,5,1))))))) (.node 3685 (.node 3505 (.node 3374 (.node 3326 (.leaf (1,3,1,7,1)) (.leaf (2,3,1,7,1))) (.node 3455 (.leaf (2,4,4,7,1)) (.leaf (2,1,10,7,1)))) (.node 3521 (.node 3506 (.leaf (1,3,2,8,1)) (.leaf (2,3,2,8,1))) (.node 3595 (.leaf (2,3,3,8,1)) (.node 3610 (.leaf (1,3,8,8,1)) (.leaf (1,3,9,8,1)))))) (.node 3775 (.node 3746 (.node 3700 (.leaf (1,3,3,9,1)) (.leaf (1,3,4,9,1))) (.node 3761 (.leaf (2,3,7,9,1)) (.leaf (2,3,8,9,1)))) (.node 3955 (.node 3851 (.leaf (1,3,9,9,1)) (.leaf (2,3,3,10,1))) (.node 4015 (.leaf (1,3,10,10,1)) (.node 4151 (.leaf (1,3,3,11,1)) (.leaf (2,3,1,12,1)))))))) (.node 5110 (.node 4646 (.node 4519 (.node 4483 (.node 4270 (.leaf (2,3,2,12,1)) (.leaf (1,3,9,12,1))) (.node 4498 (.leaf (1,4,1,1,2)) (.leaf (1,4,2,1,2)))) (.node 4600 (.node 4580 (.leaf (1,1,4,1,2)) (.leaf (2,1,8,1,2))) (.node 4609 (.leaf (1,3,9,1,2)) (.node 4610 (.leaf (1,1,10,1,2)) (.leaf (2,1,10,1,2)))))) (.node 4811 (.node 4784 (.node 4751 (.leaf (2,3,1,2,2)) (.leaf (2,3,8,2,2))) (.node 4805 (.leaf (2,4,10,2,2)) (.leaf (2,1,1,3,2)))) (.node 4946 (.node 4835 (.leaf (2,3,1,3,2)) (.leaf (2,1,3,3,2))) (.node 5005 (.leaf (2,3,10,3,2)) (.node 5075 (.leaf (1,3,3,4,2)) (.leaf (2,1,8,4,2))))))) (.node 5644 (.node 5465 (.node 5170 (.node 5141 (.leaf (1,3,10,4,2)) (.leaf (2,3,1,5,2))) (.node 5215 (.leaf (1,3,3,5,2)) (.leaf (1,3,6,5,2)))) (.node 5518 (.node 5471 (.leaf (2,1,1,7,2)) (.leaf (2,3,1,7,2))) (.node 5555 (.leaf (1,4,4,7,2)) (.node 5570 (.leaf (2,1,7,7,2)) (.leaf (2,1,8,7,2)))))) (.node 6041 (.node 5824 (.node 5801 (.leaf (1,1,2,8,2)) (.leaf (2,3,1,9,2))) (.node 5936 (.leaf (1,1,3,9,2)) (.node 5965 (.leaf (2,3,10,9,2)) (.leaf (1,3,1,10,2))))) (.node 6100 (.node 6064 (.leaf (2,3,6,10,2)) (.leaf (1,1,8,10,2))) (.node 6130 (.leaf (1,3,10,10,2)) (.node 6154 (.leaf (1,3,1,11,2)) (.leaf (1,1,3,11,2))))))))) (.node 8111 (.node 7204 (.node 6740 (.node 6395 (.node 6325 (.node 6266 (.leaf (1,3,10,11,2)) (.leaf (2,3,10,11,2))) (.node 6380 (.leaf (1,3,3,12,2)) (.leaf (2,1,7,12,2)))) (.node 6625 (.node 6620 (.leaf (2,1,8,12,2)) (.leaf (2,1,1,1,3))) (.node 6670 (.leaf (1,3,1,1,3)) (.node 6710 (.leaf (1,3,4,1,3)) (.leaf (2,1,7,1,3)))))) (.node 6926 (.node 6793 (.node 6764 (.leaf (2,1,9,1,3)) (.leaf (2,4,10,1,3))) (.node 6914 (.leaf (1,4,1,2,3)) (.leaf (2,4,9,2,3)))) (.node 7030 (.node 6974 (.leaf (2,3,10,2,3)) (.leaf (2,4,2,3,3))) (.node 7135 (.leaf (1,3,6,3,3)) (.node 7195 (.leaf (1,3,2,4,3)) (.leaf (1,3,6,4,3))))))) (.node 7750 (.node 7616 (.node 7330 (.node 7205 (.leaf (1,1,7,4,3)) (.leaf (2,1,7,4,3))) (.node 7424 (.leaf (1,3,4,5,3)) (.leaf (2,4,10,5,3)))) (.node 7630 (.node 7624 (.leaf (2,3,1,7,3)) (.leaf (1,1,2,7,3))) (.node 7655 (.leaf (1,3,2,7,3)) (.node 7685 (.leaf (2,1,4,7,3)) (.leaf (2,1,6,7,3)))))) (.node 7946 (.node 7865 (.node 7820 (.leaf (1,3,10,7,3)) (.leaf (2,1,4,8,3))) (.node 7900 (.leaf (2,1,7,8,3)) (.leaf (1,3,9,8,3)))) (.node 7990 (.node 7961 (.leaf (2,3,1,9,3)) (.leaf (2,3,2,9,3))) (.node 8065 (.leaf (1,3,4,9,3)) (.node 8080 (.leaf (1,3,9,9,3)) (.leaf (1,3,10,9,3)))))))) (.node 9265 (.node 8405 (.node 8270 (.node 8230 (.node 8218 (.leaf (2,3,1,10,3)) (.leaf (1,4,8,10,3))) (.node 8240 (.leaf (1,3,9,10,3)) (.leaf (2,1,10,10,3)))) (.node 8320 (.node 8309 (.leaf (2,1,1,11,3)) (.leaf (2,4,3,11,3))) (.node 8323 (.leaf (1,3,4,11,3)) (.node 8324 (.leaf (1,4,4,11,3)) (.leaf (2,4,4,11,3)))))) (.node 8890 (.node 8560 (.node 8410 (.leaf (2,1,10,11,3)) (.leaf (1,3,10,11,3))) (.node 8786 (.leaf (1,3,9,12,3)) (.leaf (2,3,2,1,4)))) (.node 9035 (.node 8906 (.leaf (1,3,9,1,4)) (.leaf (2,3,10,1,4))) (.node 9040 (.leaf (2,1,8,2,4)) (.node 9145 (.leaf (1,3,8,2,4)) (.leaf (1,3,4,3,4))))))) (.node 9970 (.node 9505 (.node 9454 (.node 9385 (.leaf (1,3,1,4,4)) (.leaf (1,3,9,4,4))) (.node 9476 (.leaf (1,1,3,5,4)) (.leaf (2,3,4,5,4)))) (.node 9550 (.node 9521 (.leaf (1,3,6,5,4)) (.leaf (2,3,7,5,4))) (.node 9880 (.leaf (1,3,9,5,4)) (.node 9884 (.leaf (1,3,9,7,4)) (.leaf (2,4,9,7,4)))))) (.node 10255 (.node 10045 (.node 10000 (.leaf (1,3,4,8,4)) (.leaf (1,3,6,8,4))) (.node 10130 (.leaf (1,3,9,8,4)) (.node 10160 (.leaf (2,1,4,9,4)) (.leaf (2,1,6,9,4))))) (.node 10391 (.node 10390 (.leaf (1,3,1,10,4)) (.leaf (1,3,10,10,4))) (.node 10415 (.leaf (2,3,10,10,4)) (.node 10420 (.leaf (2,1,1,11,4)) (.leaf (1,3,1,11,4)))))))))) (.node 14759 (.node 12776 (.node 11321 (.node 10946 (.node 10600 (.node 10550 (.node 10525 (.leaf (2,1,6,11,4)) (.leaf (1,3,8,11,4))) (.node 10556 (.leaf (2,1,10,11,4)) (.leaf (2,3,10,11,4)))) (.node 10661 (.node 10655 (.leaf (1,3,2,12,4)) (.leaf (2,1,6,12,4))) (.node 10700 (.leaf (2,3,6,12,4)) (.node 10721 (.leaf (2,1,9,12,4)) (.leaf (2,3,10,12,4)))))) (.node 11009 (.node 10961 (.node 10955 (.leaf (2,3,3,1,5)) (.leaf (2,1,4,1,5))) (.node 11000 (.leaf (2,3,4,1,5)) (.leaf (2,1,7,1,5)))) (.node 11120 (.node 11111 (.leaf (2,4,7,1,5)) (.leaf (2,3,3,2,5))) (.node 11203 (.leaf (2,1,4,2,5)) (.node 11285 (.leaf (1,4,9,2,5)) (.leaf (2,1,4,3,5))))))) (.node 12235 (.node 11653 (.node 11420 (.node 11381 (.leaf (2,3,6,3,5)) (.leaf (2,3,10,3,5))) (.node 11608 (.leaf (2,1,2,4,5)) (.leaf (1,4,3,5,5)))) (.node 11710 (.node 11660 (.leaf (1,4,6,5,5)) (.leaf (2,1,7,5,5))) (.node 11714 (.leaf (1,3,10,5,5)) (.node 12074 (.leaf (2,4,10,5,5)) (.leaf (2,4,1,8,5)))))) (.node 12475 (.node 12425 (.node 12311 (.leaf (1,3,1,9,5)) (.leaf (2,3,6,9,5))) (.node 12440 (.leaf (2,1,3,10,5)) (.leaf (2,1,4,10,5)))) (.node 12580 (.node 12500 (.leaf (1,3,6,10,5)) (.leaf (2,1,8,10,5))) (.node 12595 (.leaf (1,3,2,11,5)) (.node 12703 (.leaf (1,3,3,11,5)) (.leaf (1,4,10,11,5)))))))) (.node 14099 (.node 13685 (.node 13390 (.node 13145 (.node 13060 (.leaf (2,3,4,12,5)) (.leaf (1,3,1,1,6))) (.node 13274 (.leaf (2,1,7,1,6)) (.leaf (2,4,4,2,6)))) (.node 13424 (.node 13391 (.leaf (1,3,1,3,6)) (.leaf (2,3,1,3,6))) (.node 13556 (.leaf (2,4,3,3,6)) (.node 13675 (.leaf (2,3,1,4,6)) (.leaf (1,3,9,4,6)))))) (.node 13798 (.node 13693 (.node 13691 (.leaf (2,1,10,4,6)) (.leaf (2,3,10,4,6))) (.node 13790 (.leaf (1,4,10,4,6)) (.leaf (2,1,6,5,6)))) (.node 13834 (.node 13820 (.leaf (1,4,6,5,6)) (.leaf (2,1,8,5,6))) (.node 13859 (.leaf (1,1,9,5,6)) (.node 14090 (.leaf (2,4,10,5,6)) (.leaf (2,1,4,7,6))))))) (.node 14471 (.node 14230 (.node 14215 (.node 14158 (.leaf (2,4,4,7,6)) (.leaf (1,4,8,7,6))) (.node 14216 (.leaf (1,3,1,8,6)) (.leaf (2,3,1,8,6)))) (.node 14351 (.node 14300 (.leaf (1,3,2,8,6)) (.leaf (2,1,7,8,6))) (.node 14380 (.leaf (2,3,10,8,6)) (.node 14404 (.leaf (1,3,1,9,6)) (.leaf (1,1,3,9,6)))))) (.node 14548 (.node 14489 (.node 14473 (.leaf (2,3,7,9,6)) (.leaf (1,4,7,9,6))) (.node 14516 (.leaf (2,4,8,9,6)) (.node 14540 (.leaf (2,3,10,9,6)) (.leaf (2,1,1,10,6))))) (.node 14650 (.node 14630 (.leaf (1,4,1,10,6)) (.leaf (2,1,7,10,6))) (.node 14728 (.leaf (1,3,8,10,6)) (.node 14755 (.leaf (1,4,2,11,6)) (.leaf (1,3,4,11,6))))))))) (.node 16814 (.node 15545 (.node 15221 (.node 14876 (.node 14831 (.node 14818 (.leaf (2,4,4,11,6)) (.leaf (1,4,8,11,6))) (.node 14875 (.leaf (2,3,9,11,6)) (.leaf (1,3,1,12,6)))) (.node 14906 (.node 14905 (.leaf (2,3,1,12,6)) (.leaf (1,3,3,12,6))) (.node 14980 (.leaf (2,3,3,12,6)) (.node 15209 (.leaf (1,3,8,12,6)) (.leaf (2,4,1,1,7)))))) (.node 15386 (.node 15320 (.node 15245 (.leaf (2,3,2,1,7)) (.leaf (2,1,4,1,7))) (.node 15335 (.leaf (2,1,9,1,7)) (.leaf (2,1,10,1,7)))) (.node 15440 (.node 15394 (.leaf (2,3,2,2,7)) (.leaf (1,1,3,2,7))) (.node 15491 (.leaf (2,1,6,2,7)) (.node 15536 (.leaf (2,3,9,2,7)) (.leaf (2,3,1,3,7))))))) (.node 16220 (.node 15641 (.node 15605 (.node 15581 (.leaf (2,1,2,3,7)) (.leaf (2,3,4,3,7))) (.node 15635 (.leaf (2,1,6,3,7)) (.leaf (2,1,8,3,7)))) (.node 15674 (.node 15670 (.leaf (2,3,8,3,7)) (.leaf (1,3,10,3,7))) (.node 15935 (.leaf (2,4,10,3,7)) (.node 16199 (.leaf (2,1,6,5,7)) (.leaf (2,4,1,7,7)))))) (.node 16400 (.node 16325 (.node 16303 (.leaf (2,1,3,7,7)) (.leaf (1,4,8,7,7))) (.node 16355 (.leaf (2,1,10,7,7)) (.leaf (2,1,1,8,7)))) (.node 16571 (.node 16496 (.leaf (2,1,4,8,7)) (.leaf (2,3,10,8,7))) (.node 16655 (.leaf (2,3,4,9,7)) (.node 16784 (.leaf (2,1,10,9,7)) (.leaf (2,4,7,10,7)))))))) (.node 17810 (.node 17444 (.node 17060 (.node 16885 (.node 16826 (.leaf (2,4,9,10,7)) (.leaf (2,3,10,10,7))) (.node 16994 (.leaf (1,3,3,11,7)) (.leaf (2,4,10,11,7)))) (.node 17354 (.node 17105 (.leaf (2,1,4,12,7)) (.leaf (2,1,7,12,7))) (.node 17380 (.leaf (2,4,1,1,8)) (.node 17390 (.leaf (1,3,3,1,8)) (.leaf (2,1,4,1,8)))))) (.node 17564 (.node 17516 (.node 17480 (.leaf (2,4,7,1,8)) (.leaf (2,1,10,1,8))) (.node 17518 (.leaf (2,3,1,2,8)) (.leaf (1,4,1,2,8)))) (.node 17650 (.node 17600 (.leaf (2,4,4,2,8)) (.leaf (2,1,7,2,8))) (.node 17755 (.leaf (1,3,10,2,8)) (.node 17758 (.leaf (1,3,6,3,8)) (.leaf (1,4,6,3,8))))))) (.node 18349 (.node 17980 (.node 17915 (.node 17890 (.leaf (2,1,10,3,8)) (.leaf (1,3,4,4,8))) (.node 17921 (.leaf (2,1,6,4,8)) (.leaf (2,3,6,4,8)))) (.node 18080 (.node 18056 (.leaf (1,3,10,4,8)) (.leaf (2,3,4,5,8))) (.node 18119 (.leaf (2,1,6,5,8)) (.node 18130 (.leaf (2,4,8,5,8)) (.leaf (1,3,9,5,8)))))) (.node 18470 (.node 18380 (.node 18350 (.leaf (1,1,2,7,8)) (.leaf (2,1,2,7,8))) (.node 18410 (.leaf (2,1,4,7,8)) (.node 18460 (.leaf (2,1,6,7,8)) (.leaf (1,3,9,7,8))))) (.node 18506 (.node 18475 (.leaf (2,1,10,7,8)) (.leaf (1,3,10,7,8))) (.node 18614 (.leaf (2,3,1,8,8)) (.node 18665 (.leaf (2,4,8,8,8)) (.leaf (2,1,1,9,8))))))))))) (.node 30265 (.node 25009 (.node 23005 (.node 22159 (.node 19135 (.node 18865 (.node 18790 (.node 18785 (.leaf (2,3,1,9,8)) (.leaf (2,1,9,9,8))) (.node 18835 (.leaf (1,3,9,9,8)) (.leaf (1,3,1,10,8)))) (.node 18974 (.node 18910 (.leaf (1,3,3,10,8)) (.leaf (1,3,6,10,8))) (.node 19001 (.leaf (2,4,10,10,8)) (.node 19109 (.leaf (2,3,1,11,8)) (.leaf (2,4,8,11,8)))))) (.node 21655 (.node 19205 (.node 19196 (.leaf (1,3,10,11,8)) (.leaf (2,3,3,12,8))) (.node 19300 (.leaf (2,1,4,12,8)) (.leaf (1,3,10,12,8)))) (.node 22009 (.node 21770 (.leaf (1,3,2,1,10)) (.leaf (2,1,10,1,10))) (.node 22090 (.leaf (1,1,4,3,10)) (.node 22130 (.leaf (1,3,9,3,10)) (.leaf (2,1,1,4,10))))))) (.node 22435 (.node 22301 (.node 22255 (.node 22234 (.leaf (1,1,3,4,10)) (.leaf (1,1,8,4,10))) (.node 22265 (.leaf (1,3,9,4,10)) (.leaf (2,1,10,4,10)))) (.node 22420 (.node 22384 (.leaf (2,3,1,5,10)) (.leaf (1,1,7,5,10))) (.node 22424 (.leaf (1,3,9,5,10)) (.node 22430 (.leaf (2,4,9,5,10)) (.leaf (2,1,10,5,10)))))) (.node 22751 (.node 22700 (.node 22645 (.leaf (1,3,10,5,10)) (.leaf (1,3,2,7,10))) (.node 22745 (.leaf (2,1,6,7,10)) (.leaf (2,1,9,7,10)))) (.node 22795 (.node 22769 (.leaf (2,3,9,7,10)) (.leaf (2,4,10,7,10))) (.node 22930 (.leaf (1,3,1,8,10)) (.node 22961 (.leaf (1,3,10,8,10)) (.leaf (2,3,1,9,10)))))))) (.node 24035 (.node 23455 (.node 23284 (.node 23170 (.node 23125 (.leaf (1,3,4,9,10)) (.leaf (1,3,1,10,10))) (.node 23245 (.leaf (1,3,4,10,10)) (.leaf (1,3,9,10,10)))) (.node 23306 (.node 23290 (.leaf (1,1,1,11,10)) (.leaf (1,3,1,11,10))) (.node 23335 (.leaf (2,3,2,11,10)) (.node 23390 (.leaf (1,3,4,11,10)) (.leaf (2,1,8,11,10)))))) (.node 23575 (.node 23561 (.node 23485 (.leaf (1,3,1,12,10)) (.leaf (1,3,3,12,10))) (.node 23569 (.leaf (2,3,8,12,10)) (.leaf (1,1,9,12,10)))) (.node 23894 (.node 23585 (.leaf (1,3,9,12,10)) (.leaf (2,1,10,12,10))) (.node 23921 (.leaf (2,4,8,1,11)) (.node 23975 (.leaf (2,3,10,1,11)) (.leaf (2,1,3,2,11))))))) (.node 24355 (.node 24164 (.node 24088 (.node 24040 (.leaf (2,1,7,2,11)) (.leaf (1,3,7,2,11))) (.node 24110 (.leaf (1,4,10,2,11)) (.leaf (2,1,1,3,11)))) (.node 24236 (.node 24229 (.leaf (2,4,4,3,11)) (.leaf (1,1,9,3,11))) (.node 24295 (.leaf (2,3,9,3,11)) (.node 24350 (.leaf (1,3,2,4,11)) (.leaf (2,1,6,4,11)))))) (.node 24896 (.node 24415 (.node 24385 (.leaf (1,3,6,4,11)) (.leaf (1,3,8,4,11))) (.node 24566 (.leaf (1,3,10,4,11)) (.node 24575 (.leaf (2,3,9,5,11)) (.leaf (2,1,10,5,11))))) (.node 24949 (.node 24940 (.leaf (2,3,9,7,11)) (.leaf (1,3,1,8,11))) (.node 24979 (.leaf (1,1,2,8,11)) (.node 24985 (.leaf (1,1,4,8,11)) (.leaf (1,3,4,8,11))))))))) (.node 26684 (.node 25630 (.node 25315 (.node 25061 (.node 25025 (.node 25016 (.leaf (1,1,6,8,11)) (.leaf (2,3,6,8,11))) (.node 25031 (.leaf (2,1,7,8,11)) (.leaf (2,3,7,8,11)))) (.node 25225 (.node 25063 (.leaf (2,3,9,8,11)) (.leaf (1,4,9,8,11))) (.node 25271 (.leaf (1,3,9,9,11)) (.node 25310 (.leaf (2,3,1,10,11)) (.leaf (2,1,4,10,11)))))) (.node 25474 (.node 25400 (.node 25370 (.leaf (1,3,4,10,11)) (.leaf (2,1,8,10,11))) (.node 25405 (.leaf (2,1,10,10,11)) (.leaf (1,3,10,10,11)))) (.node 25510 (.node 25481 (.leaf (1,1,4,11,11)) (.leaf (2,3,4,11,11))) (.node 25565 (.leaf (1,3,6,11,11)) (.node 25609 (.leaf (2,1,10,11,11)) (.leaf (1,1,2,12,11))))))) (.node 26366 (.node 26045 (.node 25730 (.node 25700 (.leaf (1,3,3,12,11)) (.leaf (2,1,8,12,11))) (.node 25934 (.leaf (2,1,10,12,11)) (.leaf (2,4,1,1,12)))) (.node 26171 (.node 26143 (.leaf (2,1,9,1,12)) (.leaf (1,4,4,2,12))) (.node 26234 (.leaf (2,3,6,2,12)) (.node 26354 (.leaf (2,4,10,2,12)) (.leaf (2,4,7,3,12)))))) (.node 26549 (.node 26450 (.node 26381 (.leaf (2,3,8,3,12)) (.leaf (2,3,9,3,12))) (.node 26456 (.leaf (2,1,3,4,12)) (.leaf (2,3,3,4,12)))) (.node 26561 (.node 26555 (.leaf (2,4,9,4,12)) (.leaf (2,1,10,4,12))) (.node 26621 (.leaf (2,3,10,4,12)) (.node 26630 (.leaf (2,3,3,5,12)) (.leaf (2,1,4,5,12)))))))) (.node 28364 (.node 27656 (.node 27176 (.node 26965 (.node 26945 (.leaf (2,4,7,5,12)) (.leaf (2,1,3,7,12))) (.node 27014 (.leaf (1,3,4,7,12)) (.leaf (2,4,7,7,12)))) (.node 27274 (.node 27215 (.leaf (2,3,7,8,12)) (.leaf (2,1,10,8,12))) (.node 27545 (.leaf (1,1,3,9,12)) (.node 27655 (.leaf (2,1,10,10,12)) (.leaf (1,3,6,11,12)))))) (.node 28288 (.node 27746 (.node 27740 (.leaf (2,3,6,11,12)) (.leaf (2,1,1,12,12))) (.node 28076 (.leaf (2,3,1,12,12)) (.leaf (2,3,1,1,13)))) (.node 28325 (.node 28310 (.leaf (1,4,4,2,13)) (.leaf (2,1,6,2,13))) (.node 28355 (.leaf (2,1,7,2,13)) (.node 28361 (.leaf (2,1,9,2,13)) (.leaf (2,3,9,2,13))))))) (.node 29330 (.node 28700 (.node 28451 (.node 28406 (.leaf (2,4,9,2,13)) (.leaf (2,3,1,3,13))) (.node 28660 (.leaf (2,3,4,3,13)) (.leaf (1,3,7,4,13)))) (.node 28859 (.node 28820 (.leaf (2,1,10,4,13)) (.leaf (2,1,7,5,13))) (.node 29159 (.leaf (2,4,9,5,13)) (.node 29276 (.leaf (2,4,7,7,13)) (.leaf (2,3,4,8,13)))))) (.node 29864 (.node 29684 (.node 29396 (.leaf (2,1,8,8,13)) (.leaf (2,3,1,9,13))) (.node 29801 (.leaf (2,4,9,10,13)) (.node 29855 (.leaf (2,3,6,11,13)) (.leaf (2,1,10,11,13))))) (.node 30020 (.node 29885 (.leaf (2,4,10,11,13)) (.leaf (2,1,1,12,13))) (.node 30235 (.leaf (2,1,10,12,13)) (.node 30250 (.leaf (1,3,2,1,14)) (.leaf (1,3,3,1,14)))))))))) (.node 34955 (.node 32405 (.node 30956 (.node 30715 (.node 30434 (.node 30341 (.node 30268 (.leaf (1,3,4,1,14)) (.leaf (1,4,4,1,14))) (.node 30350 (.leaf (2,3,9,1,14)) (.leaf (2,1,10,1,14)))) (.node 30590 (.node 30550 (.leaf (2,4,4,2,14)) (.leaf (1,3,1,3,14))) (.node 30664 (.leaf (2,1,4,3,14)) (.node 30689 (.leaf (1,1,9,3,14)) (.leaf (2,4,10,3,14)))))) (.node 30806 (.node 30760 (.node 30755 (.leaf (1,3,1,4,14)) (.leaf (2,1,4,4,14))) (.node 30785 (.leaf (1,3,4,4,14)) (.leaf (2,1,6,4,14)))) (.node 30925 (.node 30914 (.leaf (2,3,7,4,14)) (.leaf (2,4,3,5,14))) (.node 30950 (.leaf (1,3,4,5,14)) (.node 30955 (.leaf (2,1,6,5,14)) (.leaf (1,3,6,5,14))))))) (.node 31751 (.node 31511 (.node 31316 (.node 31255 (.leaf (2,3,6,5,14)) (.leaf (1,3,4,7,14))) (.node 31318 (.leaf (2,3,8,7,14)) (.leaf (1,4,8,7,14)))) (.node 31655 (.node 31630 (.leaf (2,3,10,8,14)) (.leaf (1,3,7,9,14))) (.node 31700 (.leaf (2,1,9,9,14)) (.node 31706 (.leaf (2,1,1,10,14)) (.leaf (2,3,1,10,14)))))) (.node 31961 (.node 31825 (.node 31784 (.leaf (2,3,4,10,14)) (.leaf (2,4,6,10,14))) (.node 31885 (.leaf (1,3,9,10,14)) (.leaf (1,3,2,11,14)))) (.node 32045 (.node 32005 (.leaf (2,3,7,11,14)) (.leaf (1,3,10,11,14))) (.node 32150 (.leaf (2,1,2,12,14)) (.node 32399 (.leaf (2,1,9,12,14)) (.leaf (2,4,3,1,15)))))))) (.node 33431 (.node 32816 (.node 32525 (.node 32480 (.node 32470 (.leaf (2,1,4,1,15)) (.leaf (1,3,8,1,15))) (.node 32486 (.leaf (2,1,9,1,15)) (.leaf (2,3,9,1,15)))) (.node 32630 (.node 32564 (.leaf (2,1,1,2,15)) (.leaf (2,4,3,2,15))) (.node 32729 (.leaf (2,1,8,2,15)) (.node 32801 (.leaf (2,4,3,3,15)) (.leaf (2,3,8,3,15)))))) (.node 32891 (.node 32861 (.node 32855 (.leaf (2,3,9,3,15)) (.leaf (2,1,1,4,15))) (.node 32885 (.leaf (2,3,1,4,15)) (.leaf (2,1,3,4,15)))) (.node 33073 (.node 32981 (.leaf (2,3,3,4,15)) (.leaf (2,3,9,4,15))) (.node 33125 (.leaf (1,4,4,5,15)) (.node 33371 (.leaf (2,1,8,5,15)) (.leaf (2,3,2,7,15))))))) (.node 33920 (.node 33529 (.node 33494 (.node 33455 (.leaf (2,3,6,7,15)) (.leaf (2,1,8,7,15))) (.node 33515 (.leaf (2,4,10,7,15)) (.leaf (2,1,1,8,15)))) (.node 33650 (.node 33569 (.leaf (1,1,2,8,15)) (.leaf (2,4,4,8,15))) (.node 33800 (.leaf (2,1,10,8,15)) (.node 33875 (.leaf (2,1,9,9,15)) (.leaf (2,1,3,10,15)))))) (.node 34631 (.node 34040 (.node 34031 (.leaf (2,1,6,10,15)) (.leaf (2,3,2,11,15))) (.node 34279 (.leaf (2,1,3,11,15)) (.node 34301 (.leaf (1,1,8,12,15)) (.leaf (2,3,9,12,15))))) (.node 34649 (.node 34640 (.leaf (2,3,9,1,16)) (.leaf (2,1,10,1,16))) (.node 34679 (.leaf (2,4,10,1,16)) (.node 34775 (.leaf (2,4,1,2,16)) (.leaf (2,1,8,2,16))))))))) (.node 37781 (.node 36326 (.node 35690 (.node 35171 (.node 35006 (.node 34970 (.leaf (2,1,9,3,16)) (.leaf (2,1,10,3,16))) (.node 35144 (.leaf (2,3,1,4,16)) (.leaf (2,4,10,4,16)))) (.node 35261 (.node 35195 (.leaf (2,3,1,5,16)) (.leaf (2,1,3,5,16))) (.node 35594 (.leaf (2,3,7,5,16)) (.node 35659 (.leaf (2,4,7,7,16)) (.leaf (1,1,1,8,16)))))) (.node 36125 (.node 35966 (.node 35869 (.leaf (2,1,3,8,16)) (.leaf (1,1,4,9,16))) (.node 36014 (.leaf (2,3,10,9,16)) (.leaf (2,4,2,10,16)))) (.node 36251 (.node 36245 (.leaf (2,1,10,10,16)) (.leaf (2,1,7,11,16))) (.node 36265 (.leaf (2,3,7,11,16)) (.node 36269 (.leaf (1,3,8,11,16)) (.leaf (2,4,8,11,16))))))) (.node 37019 (.node 36836 (.node 36761 (.node 36739 (.leaf (2,3,1,12,16)) (.leaf (1,1,7,1,17))) (.node 36791 (.leaf (2,3,8,1,17)) (.leaf (2,3,10,1,17)))) (.node 36941 (.node 36845 (.leaf (2,3,2,2,17)) (.leaf (2,1,3,2,17))) (.node 36950 (.leaf (2,3,9,2,17)) (.node 36956 (.leaf (2,1,10,2,17)) (.leaf (2,3,10,2,17)))))) (.node 37340 (.node 37229 (.node 37106 (.leaf (2,4,3,3,17)) (.leaf (2,3,9,3,17))) (.node 37280 (.leaf (2,4,6,4,17)) (.node 37324 (.leaf (2,1,10,4,17)) (.leaf (1,1,2,5,17))))) (.node 37439 (.node 37354 (.leaf (2,1,3,5,17)) (.leaf (1,1,4,5,17))) (.node 37640 (.leaf (2,4,9,5,17)) (.node 37715 (.leaf (2,1,1,7,17)) (.leaf (2,1,6,7,17)))))))) (.node 39145 (.node 38608 (.node 38015 (.node 37949 (.node 37804 (.leaf (2,3,10,7,17)) (.leaf (1,1,1,8,17))) (.node 37991 (.leaf (2,4,10,8,17)) (.leaf (2,3,2,9,17)))) (.node 38300 (.node 38219 (.leaf (2,1,4,9,17)) (.leaf (2,4,6,10,17))) (.node 38384 (.leaf (2,1,1,11,17)) (.node 38591 (.leaf (2,4,6,11,17)) (.leaf (2,3,9,12,17)))))) (.node 38935 (.node 38876 (.node 38800 (.leaf (1,4,10,12,17)) (.leaf (1,3,1,1,18))) (.node 38923 (.leaf (2,3,6,1,18)) (.leaf (1,4,9,1,18)))) (.node 39056 (.node 39040 (.leaf (1,3,10,1,18)) (.leaf (1,3,6,2,18))) (.node 39071 (.leaf (2,3,7,2,18)) (.node 39101 (.leaf (2,3,8,2,18)) (.leaf (2,3,10,2,18))))))) (.node 39920 (.node 39560 (.node 39250 (.node 39155 (.leaf (1,3,2,3,18)) (.leaf (2,1,3,3,18))) (.node 39400 (.leaf (1,3,9,3,18)) (.leaf (1,3,8,4,18)))) (.node 39881 (.node 39815 (.leaf (2,1,8,5,18)) (.leaf (2,1,3,7,18))) (.node 39905 (.leaf (2,3,7,7,18)) (.node 39910 (.leaf (2,1,9,7,18)) (.leaf (1,3,9,7,18)))))) (.node 40225 (.node 39970 (.node 39956 (.leaf (2,1,10,7,18)) (.leaf (2,3,1,8,18))) (.node 40150 (.leaf (1,3,2,8,18)) (.node 40165 (.leaf (1,3,3,9,18)) (.leaf (1,3,4,9,18))))) (.node 40420 (.node 40406 (.leaf (1,3,8,9,18)) (.leaf (2,3,9,10,18))) (.node 40450 (.leaf (1,3,10,10,18)) (.node 40490 (.leaf (1,3,1,11,18)) (.leaf (2,1,4,11,18))))))))))))

set_option maxRecDepth 100000 in
private def t3 : Tree :=
  (.node 25265 (.node 14669 (.node 7094 (.node 3989 (.node 3419 (.node 2699 (.node 2639 (.leaf (2,4,10,1,1)) (.leaf (2,4,10,2,1))) (.node 2969 (.leaf (2,4,3,3,1)) (.node 2999 (.leaf (2,4,10,4,1)) (.leaf (2,4,1,5,1))))) (.node 3734 (.node 3539 (.leaf (2,4,7,7,1)) (.leaf (2,4,4,8,1))) (.node 3944 (.leaf (2,4,6,9,1)) (.node 3959 (.leaf (2,4,9,10,1)) (.leaf (2,4,10,10,1)))))) (.node 5174 (.node 4124 (.node 4109 (.leaf (2,4,1,11,1)) (.leaf (2,4,9,11,1))) (.node 4229 (.leaf (2,4,10,11,1)) (.node 4715 (.leaf (2,4,6,12,1)) (.leaf (2,1,6,2,2))))) (.node 6764 (.node 6404 (.leaf (2,4,3,5,2)) (.leaf (2,4,8,12,2))) (.node 6839 (.leaf (2,4,10,1,3)) (.node 6959 (.leaf (2,4,4,2,3)) (.leaf (2,4,1,3,3))))))) (.node 8444 (.node 7889 (.node 7424 (.node 7244 (.leaf (2,4,10,3,3)) (.leaf (2,4,9,4,3))) (.node 7619 (.leaf (2,4,10,5,3)) (.node 7709 (.leaf (2,4,1,7,3)) (.leaf (2,4,7,7,3))))) (.node 8144 (.node 7919 (.leaf (2,4,8,8,3)) (.leaf (2,4,10,8,3))) (.node 8249 (.leaf (2,4,3,10,3)) (.node 8309 (.leaf (2,4,10,10,3)) (.leaf (2,4,3,11,3)))))) (.node 13259 (.node 10085 (.node 8789 (.leaf (2,4,1,12,3)) (.leaf (2,4,2,1,4))) (.node 12809 (.leaf (2,1,1,9,4)) (.node 13064 (.leaf (2,4,6,12,5)) (.leaf (2,4,1,1,6))))) (.node 13409 (.node 13304 (.leaf (2,4,3,2,6)) (.leaf (2,4,6,2,6))) (.node 13859 (.leaf (2,4,2,3,6)) (.node 14144 (.leaf (2,4,10,5,6)) (.leaf (2,4,7,7,6)))))))) (.node 17015 (.node 15704 (.node 15329 (.node 14834 (.node 14759 (.leaf (2,4,9,10,6)) (.leaf (2,4,4,11,6))) (.node 14879 (.leaf (2,4,9,11,6)) (.node 15254 (.leaf (2,4,1,12,6)) (.leaf (2,4,4,1,7))))) (.node 15419 (.node 15404 (.leaf (2,4,9,1,7)) (.leaf (2,4,3,2,7))) (.node 15605 (.leaf (2,4,4,2,7)) (.node 15674 (.leaf (2,1,6,3,7)) (.leaf (2,4,10,3,7)))))) (.node 16454 (.node 16199 (.node 15989 (.leaf (2,4,1,4,7)) (.leaf (2,4,9,5,7))) (.node 16229 (.leaf (2,4,1,7,7)) (.node 16334 (.leaf (2,4,3,7,7)) (.leaf (2,4,10,7,7))))) (.node 16694 (.node 16499 (.leaf (2,4,7,8,7)) (.leaf (2,4,10,8,7))) (.node 16784 (.leaf (2,4,1,10,7)) (.node 16994 (.leaf (2,4,7,10,7)) (.leaf (2,4,10,11,7))))))) (.node 18614 (.node 17585 (.node 17054 (.node 17024 (.leaf (2,1,1,12,7)) (.leaf (2,4,1,12,7))) (.node 17375 (.leaf (2,4,3,12,7)) (.node 17489 (.leaf (2,1,3,1,8)) (.leaf (2,4,10,1,8))))) (.node 17924 (.node 17759 (.leaf (2,1,6,2,8)) (.leaf (2,4,6,3,8))) (.node 18350 (.leaf (2,4,6,4,8)) (.node 18584 (.leaf (2,1,2,7,8)) (.leaf (2,4,6,8,8)))))) (.node 19235 (.node 19049 (.node 18950 (.leaf (2,4,8,8,8)) (.leaf (2,1,9,10,8))) (.node 19169 (.leaf (2,4,4,11,8)) (.node 19205 (.leaf (2,4,1,12,8)) (.leaf (2,1,4,12,8))))) (.node 22889 (.node 19259 (.leaf (2,1,6,12,8)) (.node 21809 (.leaf (2,4,7,12,8)) (.leaf (2,4,1,2,10)))) (.node 22955 (.leaf (2,4,7,8,10)) (.node 23579 (.leaf (2,1,1,9,10)) (.leaf (2,4,9,12,10))))))))) (.node 32624 (.node 28820 (.node 26924 (.node 26465 (.node 26234 (.node 26009 (.leaf (2,1,1,10,11)) (.leaf (2,4,6,1,12))) (.node 26294 (.leaf (2,4,10,2,12)) (.node 26354 (.leaf (2,4,3,3,12)) (.leaf (2,4,7,3,12))))) (.node 26639 (.node 26519 (.leaf (2,1,4,4,12)) (.leaf (2,4,7,4,12))) (.node 26684 (.leaf (2,4,4,5,12)) (.node 26729 (.leaf (2,4,7,5,12)) (.leaf (2,4,10,5,12)))))) (.node 27839 (.node 27029 (.node 26999 (.leaf (2,4,1,7,12)) (.leaf (2,4,6,7,12))) (.node 27374 (.leaf (2,4,8,7,12)) (.node 27629 (.leaf (2,4,9,9,12)) (.leaf (2,4,4,11,12))))) (.node 28184 (.node 28109 (.leaf (2,4,7,12,12)) (.leaf (2,4,3,1,13))) (.node 28235 (.leaf (2,4,8,1,13)) (.node 28439 (.leaf (2,1,1,2,13)) (.leaf (2,4,3,3,13))))))) (.node 31670 (.node 29924 (.node 29339 (.node 28829 (.leaf (2,1,7,5,13)) (.leaf (2,4,7,5,13))) (.node 29669 (.leaf (2,4,8,8,13)) (.node 29684 (.leaf (2,4,8,10,13)) (.leaf (2,4,9,10,13))))) (.node 30794 (.node 30674 (.leaf (2,4,3,12,13)) (.leaf (2,4,9,3,14))) (.node 30830 (.leaf (2,4,6,4,14)) (.node 31304 (.leaf (2,1,9,4,14)) (.leaf (2,4,7,7,14)))))) (.node 32084 (.node 31805 (.node 31739 (.leaf (2,1,10,9,14)) (.leaf (2,4,3,10,14))) (.node 31820 (.leaf (2,1,8,10,14)) (.node 32060 (.leaf (2,1,9,10,14)) (.leaf (2,1,3,12,14))))) (.node 32369 (.node 32144 (.leaf (2,4,4,12,14)) (.leaf (2,4,8,12,14))) (.node 32399 (.leaf (2,4,1,1,15)) (.node 32564 (.leaf (2,4,3,1,15)) (.leaf (2,4,3,2,15)))))))) (.node 34874 (.node 33554 (.node 32909 (.node 32804 (.node 32669 (.leaf (2,4,7,2,15)) (.leaf (2,4,10,2,15))) (.node 32819 (.leaf (2,4,8,3,15)) (.node 32900 (.leaf (2,4,9,3,15)) (.leaf (2,1,4,4,15))))) (.node 33140 (.node 33119 (.leaf (2,4,4,4,15)) (.leaf (2,4,7,5,15))) (.node 33149 (.leaf (2,1,9,5,15)) (.node 33494 (.leaf (2,4,9,5,15)) (.leaf (2,4,10,7,15)))))) (.node 34544 (.node 33989 (.node 33719 (.leaf (2,4,3,8,15)) (.leaf (2,4,3,9,15))) (.node 34214 (.leaf (2,4,10,10,15)) (.node 34274 (.leaf (2,4,3,12,15)) (.leaf (2,4,7,12,15))))) (.node 34589 (.node 34559 (.leaf (2,4,3,1,16)) (.leaf (2,4,4,1,16))) (.node 34634 (.leaf (2,4,6,1,16)) (.node 34844 (.leaf (2,4,9,1,16)) (.leaf (2,4,1,3,16))))))) (.node 36824 (.node 36164 (.node 35774 (.node 35639 (.leaf (2,4,3,3,16)) (.leaf (2,4,10,7,16))) (.node 35849 (.leaf (2,4,8,8,16)) (.node 35855 (.leaf (2,4,2,9,16)) (.leaf (2,1,3,9,16))))) (.node 36419 (.node 36290 (.leaf (2,4,1,11,16)) (.leaf (2,1,10,11,16))) (.node 36449 (.leaf (2,4,7,12,16)) (.node 36659 (.leaf (2,4,9,12,16)) (.leaf (2,4,1,1,17)))))) (.node 37664 (.node 37124 (.node 36890 (.leaf (2,4,1,2,17)) (.leaf (2,1,6,2,17))) (.node 37154 (.leaf (2,4,10,3,17)) (.node 37229 (.leaf (2,4,1,4,17)) (.leaf (2,4,6,4,17))))) (.node 38504 (.node 38144 (.leaf (2,4,2,7,17)) (.node 38264 (.leaf (2,4,1,10,17)) (.leaf (2,4,9,10,17)))) (.node 38519 (.leaf (2,4,3,12,17)) (.node 39980 (.leaf (2,4,4,12,17)) (.leaf (2,1,3,8,18))))))))))

set_option maxRecDepth 100000 in
private def t4 : Tree :=
  (.node 22724 (.node 11539 (.node 7709 (.node 4694 (.node 4519 (.node 3029 (.leaf (2,4,3,3,1)) (.leaf (2,4,3,5,1))) (.node 4529 (.leaf (1,1,4,1,2)) (.leaf (2,4,4,1,2)))) (.node 6064 (.node 5254 (.leaf (2,4,4,2,2)) (.leaf (1,1,9,5,2))) (.node 7205 (.leaf (1,1,8,10,2)) (.node 7355 (.leaf (2,1,7,4,3)) (.leaf (2,1,6,5,3)))))) (.node 9524 (.node 8444 (.node 8369 (.leaf (2,4,7,7,3)) (.leaf (2,4,7,11,3))) (.node 8555 (.leaf (2,4,1,12,3)) (.node 9014 (.leaf (2,1,9,12,3)) (.leaf (2,4,6,2,4))))) (.node 11051 (.node 10099 (.leaf (2,4,7,5,4)) (.leaf (1,1,2,9,4))) (.node 11369 (.leaf (2,3,10,1,5)) (.node 11405 (.leaf (2,4,9,3,5)) (.leaf (2,1,1,4,5))))))) (.node 16571 (.node 12155 (.node 11909 (.node 11699 (.leaf (1,1,10,4,5)) (.leaf (2,4,9,5,5))) (.node 12109 (.leaf (2,4,1,7,5)) (.leaf (1,1,4,8,5)))) (.node 13190 (.node 12634 (.leaf (2,1,7,8,5)) (.leaf (1,1,6,11,5))) (.node 14999 (.leaf (2,1,10,1,6)) (.node 15419 (.leaf (2,4,9,12,6)) (.leaf (2,4,4,2,7)))))) (.node 17516 (.node 16871 (.node 16739 (.leaf (2,3,4,9,7)) (.leaf (2,4,4,10,7))) (.node 17054 (.leaf (2,3,2,11,7)) (.node 17465 (.leaf (2,4,3,12,7)) (.leaf (2,1,9,1,8))))) (.node 17720 (.node 17645 (.leaf (2,3,1,2,8)) (.leaf (2,1,10,2,8))) (.node 17921 (.leaf (2,1,4,3,8)) (.node 19244 (.leaf (2,3,6,4,8)) (.leaf (2,4,6,12,8)))))))) (.node 31214 (.node 26534 (.node 24326 (.node 23419 (.node 23194 (.leaf (2,4,7,7,10)) (.leaf (1,1,6,10,10))) (.node 23984 (.leaf (1,1,10,11,10)) (.leaf (2,4,3,2,11)))) (.node 24884 (.node 24364 (.leaf (2,3,4,4,11)) (.leaf (1,1,7,4,11))) (.node 25136 (.leaf (2,4,8,7,11)) (.node 25544 (.leaf (2,3,3,9,11)) (.leaf (2,4,8,11,11)))))) (.node 28541 (.node 27791 (.node 27116 (.leaf (2,4,8,4,12)) (.leaf (2,3,3,8,12))) (.node 27794 (.leaf (2,3,4,12,12)) (.node 28100 (.leaf (2,4,4,12,12)) (.leaf (2,1,3,1,13))))) (.node 29999 (.node 29330 (.leaf (2,3,10,3,13)) (.leaf (2,1,8,8,13))) (.node 30584 (.leaf (2,4,8,12,13)) (.node 30911 (.leaf (2,4,3,3,14)) (.leaf (2,3,3,5,14))))))) (.node 34744 (.node 33845 (.node 32780 (.node 31984 (.leaf (2,4,1,7,14)) (.leaf (1,1,9,11,14))) (.node 33644 (.leaf (2,1,7,3,15)) (.leaf (2,4,9,8,15)))) (.node 34274 (.node 34265 (.leaf (2,1,1,10,15)) (.leaf (2,1,7,12,15))) (.node 34514 (.leaf (2,4,7,12,15)) (.node 34670 (.leaf (2,4,1,1,16)) (.leaf (2,1,1,2,16)))))) (.node 39209 (.node 38795 (.node 37759 (.leaf (1,1,6,2,16)) (.leaf (1,1,9,7,17))) (.node 38909 (.leaf (2,1,1,1,18)) (.node 39161 (.leaf (2,4,8,1,18)) (.leaf (2,3,3,3,18))))) (.node 40091 (.node 39971 (.leaf (2,4,6,3,18)) (.leaf (2,3,2,8,18))) (.node 40355 (.leaf (2,3,10,8,18)) (.node 40415 (.leaf (2,1,6,10,18)) (.leaf (2,1,10,10,18)))))))))

set_option maxRecDepth 100000 in
private def t5 : Tree :=
  (.node 23158 (.node 13604 (.node 6794 (.node 4664 (.node 3134 (.node 2999 (.leaf (2,4,9,2,1)) (.node 3104 (.leaf (2,4,1,5,1)) (.leaf (2,4,8,5,1)))) (.node 3599 (.leaf (2,4,10,5,1)) (.node 3899 (.leaf (2,4,8,8,1)) (.leaf (2,4,6,10,1))))) (.node 6244 (.node 5209 (.leaf (2,4,2,2,2)) (.node 5894 (.leaf (1,1,6,5,2)) (.leaf (2,4,7,9,2)))) (.node 6389 (.leaf (1,1,9,11,2)) (.node 6629 (.leaf (2,4,7,12,2)) (.leaf (2,4,1,1,3)))))) (.node 9334 (.node 7799 (.node 7394 (.leaf (2,4,1,2,3)) (.node 7655 (.leaf (2,4,8,5,3)) (.leaf (2,1,4,7,3)))) (.node 8309 (.leaf (2,4,2,8,3)) (.node 8414 (.leaf (2,4,3,11,3)) (.leaf (2,4,10,11,3))))) (.node 9769 (.node 9425 (.leaf (1,1,6,4,4)) (.node 9544 (.leaf (2,1,1,5,4)) (.leaf (1,1,9,5,4)))) (.node 11009 (.node 9884 (.leaf (1,1,2,7,4)) (.leaf (2,4,9,7,4))) (.node 12779 (.leaf (2,4,7,1,5)) (.leaf (2,4,4,12,5))))))) (.node 16859 (.node 15373 (.node 14759 (.node 13724 (.leaf (2,4,4,4,6)) (.node 14339 (.leaf (2,4,1,5,6)) (.leaf (2,4,9,8,6)))) (.node 14833 (.leaf (2,4,4,11,6)) (.node 14908 (.leaf (1,4,9,11,6)) (.leaf (1,4,3,12,6))))) (.node 16199 (.node 15569 (.leaf (1,4,1,2,7)) (.node 15899 (.leaf (2,4,3,3,7)) (.leaf (2,4,3,5,7)))) (.node 16708 (.node 16333 (.leaf (2,4,1,7,7)) (.leaf (1,4,10,7,7))) (.node 16829 (.leaf (1,4,2,10,7)) (.leaf (2,4,10,10,7)))))) (.node 18749 (.node 17675 (.node 16934 (.leaf (2,4,1,11,7)) (.node 16993 (.leaf (2,4,6,11,7)) (.leaf (1,4,10,11,7)))) (.node 17863 (.leaf (2,1,1,3,8)) (.node 18614 (.leaf (1,4,2,4,8)) (.leaf (2,4,8,8,8))))) (.node 22169 (.node 21979 (.leaf (2,4,6,9,8)) (.node 22048 (.leaf (1,1,2,3,10)) (.leaf (1,4,6,3,10)))) (.node 22754 (.node 22709 (.leaf (2,4,3,4,10)) (.leaf (2,4,6,7,10))) (.node 22864 (.leaf (2,4,9,7,10)) (.leaf (1,1,6,8,10)))))))) (.node 31609 (.node 27179 (.node 25040 (.node 23894 (.node 23489 (.leaf (1,4,3,10,10)) (.node 23578 (.leaf (2,4,3,12,10)) (.leaf (1,4,9,12,10)))) (.node 24164 (.leaf (2,4,8,1,11)) (.node 24808 (.leaf (2,4,4,3,11)) (.leaf (1,4,3,7,11))))) (.node 26144 (.node 25724 (.leaf (2,1,8,8,11)) (.node 26009 (.leaf (2,4,9,12,11)) (.leaf (2,4,6,1,12)))) (.node 26584 (.leaf (2,4,4,2,12)) (.node 26684 (.leaf (1,1,1,5,12)) (.leaf (2,4,7,5,12)))))) (.node 28679 (.node 27464 (.node 27289 (.leaf (2,4,7,8,12)) (.node 27334 (.leaf (1,1,4,9,12)) (.leaf (1,1,7,9,12)))) (.node 27619 (.leaf (2,4,4,10,12)) (.node 28094 (.leaf (1,1,4,11,12)) (.leaf (2,4,2,1,13))))) (.node 29684 (.node 29390 (.leaf (2,4,8,4,13)) (.node 29519 (.leaf (2,1,1,9,13)) (.leaf (2,4,9,9,13)))) (.node 30659 (.node 30599 (.leaf (2,4,9,10,13)) (.leaf (2,4,4,3,14))) (.node 31379 (.leaf (2,4,8,3,14)) (.leaf (2,4,1,8,14))))))) (.node 35014 (.node 33884 (.node 32564 (.node 32039 (.leaf (1,1,6,9,14)) (.node 32474 (.leaf (2,4,1,12,14)) (.leaf (2,4,8,1,15)))) (.node 33449 (.leaf (2,4,3,2,15)) (.node 33869 (.leaf (2,4,7,7,15)) (.leaf (2,4,2,10,15))))) (.node 34109 (.node 33928 (.leaf (2,4,3,10,15)) (.node 33943 (.leaf (1,4,6,10,15)) (.leaf (1,4,7,10,15)))) (.node 34634 (.node 34604 (.leaf (2,4,7,11,15)) (.leaf (2,4,7,1,16))) (.node 35009 (.leaf (2,4,9,1,16)) (.leaf (2,4,1,4,16)))))) (.node 36989 (.node 35869 (.node 35104 (.leaf (1,1,2,4,16)) (.node 35794 (.leaf (1,1,8,4,16)) (.leaf (1,1,10,8,16)))) (.node 36245 (.leaf (1,1,4,9,16)) (.node 36824 (.leaf (2,1,7,11,16)) (.leaf (2,4,1,2,17))))) (.node 37979 (.node 37229 (.leaf (2,4,1,3,17)) (.node 37820 (.leaf (2,4,6,4,17)) (.leaf (2,1,2,8,17)))) (.node 39329 (.node 38488 (.leaf (2,4,1,9,17)) (.leaf (1,4,2,12,17))) (.node 39959 (.leaf (2,4,3,4,18)) (.leaf (2,4,1,8,18)))))))))

set_option maxRecDepth 100000 in
private def t6 : Tree :=
  (.node 18605 (.node 9866 (.node 7055 (.node 4850 (.leaf (2,1,3,2,2)) (.node 6320 (.leaf (2,1,4,3,2)) (.leaf (2,1,3,12,2)))) (.node 7400 (.leaf (2,1,8,3,3)) (.node 7910 (.leaf (2,1,9,5,3)) (.leaf (2,1,10,8,3))))) (.node 12821 (.node 9971 (.leaf (2,3,8,7,4)) (.node 10211 (.leaf (2,3,4,8,4)) (.leaf (2,3,9,9,4)))) (.node 16271 (.node 15836 (.leaf (2,3,7,12,5)) (.leaf (2,3,10,4,7))) (.node 16961 (.leaf (2,3,6,7,7)) (.leaf (2,3,8,11,7)))))) (.node 30956 (.node 24230 (.node 19295 (.leaf (2,1,8,8,8)) (.node 24125 (.leaf (2,1,10,12,8)) (.leaf (2,1,2,3,11)))) (.node 25355 (.node 24320 (.leaf (2,1,9,3,11)) (.leaf (2,1,4,4,11))) (.node 26381 (.leaf (2,1,7,10,11)) (.leaf (2,3,9,3,12))))) (.node 37226 (.node 32405 (.leaf (2,3,6,5,14)) (.node 34775 (.leaf (2,1,4,1,15)) (.leaf (2,1,8,2,16)))) (.node 39416 (.node 38606 (.leaf (2,3,6,4,17)) (.leaf (2,3,10,12,17))) (.node 39995 (.leaf (2,3,9,4,18)) (.leaf (2,1,4,8,18)))))))

set_option maxRecDepth 100000 in
private def t7 : Tree :=
  (.node 18793 (.node 8249 (.node 4754 (.node 3500 (.node 3094 (.node 2474 (.leaf (2,4,7,1,1)) (.leaf (2,4,10,1,1))) (.node 3104 (.leaf (1,1,8,5,1)) (.node 3464 (.leaf (2,4,8,5,1)) (.leaf (2,4,10,7,1))))) (.node 3859 (.node 3784 (.leaf (2,1,2,8,1)) (.leaf (1,1,10,9,1))) (.node 4124 (.leaf (1,1,4,10,1)) (.node 4483 (.leaf (2,4,10,11,1)) (.leaf (1,4,1,1,2)))))) (.node 6929 (.node 4858 (.node 4769 (.leaf (2,4,8,2,2)) (.leaf (2,4,9,2,2))) (.node 4979 (.leaf (1,4,4,3,2)) (.node 6389 (.leaf (2,4,1,4,2)) (.leaf (2,4,7,12,2))))) (.node 7639 (.node 7004 (.leaf (2,4,10,2,3)) (.node 7094 (.leaf (2,4,4,3,3)) (.leaf (2,4,10,3,3)))) (.node 8083 (.leaf (1,1,3,7,3)) (.node 8224 (.leaf (1,4,10,9,3)) (.leaf (1,1,9,10,3))))))) (.node 14729 (.node 11654 (.node 8569 (.node 8509 (.leaf (2,4,10,10,3)) (.leaf (1,1,6,12,3))) (.node 10655 (.leaf (1,1,10,12,3)) (.node 10678 (.leaf (2,1,6,12,4)) (.leaf (1,4,7,12,4))))) (.node 12779 (.node 12230 (.leaf (2,4,6,5,5)) (.node 12269 (.leaf (2,1,1,9,5)) (.leaf (2,4,3,9,5)))) (.node 14099 (.leaf (2,4,4,12,5)) (.node 14354 (.leaf (2,4,4,7,6)) (.leaf (2,4,10,8,6)))))) (.node 16334 (.node 15649 (.node 14849 (.leaf (2,4,2,11,6)) (.leaf (2,4,10,11,6))) (.node 16004 (.leaf (1,1,9,3,7)) (.node 16319 (.leaf (2,4,10,5,7)) (.leaf (2,4,9,7,7))))) (.node 17788 (.node 16499 (.leaf (2,4,10,7,7)) (.node 17488 (.leaf (2,4,10,8,7)) (.leaf (1,4,10,1,8)))) (.node 18044 (.leaf (1,4,8,3,8)) (.node 18644 (.leaf (2,4,3,5,8)) (.leaf (2,4,10,8,8)))))))) (.node 30914 (.node 26354 (.node 22754 (.node 19003 (.node 18809 (.leaf (1,4,9,9,8)) (.leaf (2,4,10,9,8))) (.node 19205 (.leaf (1,4,1,11,8)) (.node 22679 (.leaf (2,1,4,12,8)) (.leaf (2,4,4,7,10))))) (.node 24478 (.node 23164 (.leaf (2,4,9,7,10)) (.node 23489 (.leaf (1,1,4,10,10)) (.leaf (2,4,3,12,10)))) (.node 24779 (.leaf (1,4,3,5,11)) (.node 25724 (.leaf (2,4,1,7,11)) (.leaf (2,4,9,12,11)))))) (.node 28094 (.node 26729 (.node 26669 (.leaf (2,4,7,3,12)) (.leaf (2,4,6,5,12))) (.node 27389 (.leaf (2,4,10,5,12)) (.node 27554 (.leaf (2,4,10,9,12)) (.leaf (2,4,10,10,12))))) (.node 29699 (.node 28244 (.leaf (2,4,2,1,13)) (.node 28709 (.leaf (2,4,1,2,13)) (.leaf (2,4,10,4,13)))) (.node 30599 (.leaf (2,4,10,10,13)) (.node 30644 (.leaf (2,4,4,3,14)) (.leaf (2,4,7,3,14))))))) (.node 34604 (.node 32639 (.node 31499 (.node 31444 (.leaf (2,4,3,5,14)) (.leaf (1,1,6,8,14))) (.node 32039 (.leaf (2,4,9,8,14)) (.node 32399 (.leaf (2,4,1,12,14)) (.leaf (2,4,3,1,15))))) (.node 34100 (.node 32669 (.leaf (2,4,8,2,15)) (.node 32999 (.leaf (2,4,10,2,15)) (.leaf (2,4,10,4,15)))) (.node 34154 (.leaf (2,1,7,11,15)) (.node 34544 (.leaf (2,4,10,11,15)) (.leaf (2,4,3,1,16)))))) (.node 36989 (.node 35788 (.node 34679 (.leaf (2,4,7,1,16)) (.leaf (2,4,1,2,16))) (.node 35969 (.leaf (1,4,9,8,16)) (.node 36044 (.leaf (2,4,10,9,16)) (.leaf (2,4,4,10,16))))) (.node 39313 (.node 37289 (.leaf (2,4,1,3,17)) (.node 38399 (.leaf (2,4,10,4,17)) (.leaf (2,4,7,11,17)))) (.node 39329 (.leaf (1,4,2,4,18)) (.node 39959 (.leaf (2,4,3,4,18)) (.leaf (2,4,1,8,18)))))))))

set_option maxRecDepth 100000 in
private def t8 : Tree :=
  (.node 27326 (.node 17351 (.node 12695 (.node 3500 (.leaf (2,1,7,2,1)) (.node 7331 (.leaf (2,1,2,8,1)) (.leaf (2,3,4,5,3)))) (.node 13511 (.leaf (2,1,10,11,5)) (.node 16220 (.leaf (2,3,9,3,6)) (.leaf (2,1,3,7,7))))) (.node 25970 (.node 19031 (.leaf (2,3,1,1,8)) (.node 25406 (.leaf (2,3,3,11,8)) (.leaf (2,3,10,10,11)))) (.node 26021 (.leaf (2,1,4,1,12)) (.node 26231 (.leaf (2,3,7,1,12)) (.leaf (2,3,10,2,12)))))) (.node 32621 (.node 29810 (.node 27746 (.leaf (2,3,6,9,12)) (.node 28730 (.leaf (2,3,1,12,12)) (.leaf (2,1,1,5,13)))) (.node 31451 (.leaf (2,1,7,11,13)) (.node 31661 (.leaf (2,3,6,8,14)) (.leaf (2,3,9,9,14))))) (.node 33485 (.node 32960 (.leaf (2,3,7,2,15)) (.node 33095 (.leaf (2,1,8,4,15)) (.leaf (2,1,6,5,15)))) (.node 35045 (.leaf (2,1,10,7,15)) (.node 36095 (.leaf (2,1,4,4,16)) (.leaf (2,1,8,10,16)))))))

set_option maxRecDepth 100000 in
private def t9 : Tree :=
  (.node 24820 (.node 15535 (.node 11705 (.node 11380 (.leaf (2,1,10,2,1)) (.leaf (1,3,10,3,5))) (.node 12070 (.leaf (2,1,10,5,5)) (.node 14315 (.leaf (1,3,1,8,5)) (.leaf (2,1,8,8,6))))) (.node 15880 (.node 15775 (.leaf (1,3,1,3,7)) (.leaf (1,3,6,4,7))) (.node 17155 (.leaf (1,3,2,5,7)) (.node 23045 (.leaf (1,3,10,12,7)) (.leaf (2,1,7,9,10)))))) (.node 31540 (.node 26000 (.node 25945 (.leaf (1,3,4,7,11)) (.leaf (1,3,2,1,12))) (.node 26635 (.leaf (2,1,6,1,12)) (.node 28345 (.leaf (1,3,4,5,12)) (.leaf (1,3,8,2,13))))) (.node 35710 (.node 33160 (.leaf (1,3,1,9,14)) (.node 34145 (.leaf (1,3,10,5,15)) (.leaf (2,1,10,11,15)))) (.node 36400 (.leaf (1,3,4,8,16)) (.node 37100 (.leaf (1,3,6,12,16)) (.leaf (2,1,9,3,17)))))))

set_option maxRecDepth 100000 in
private def t10 : Tree :=
  (.node 12569 (.node 10169 (.node 5669 (.leaf (2,4,9,1,2)) (.node 6014 (.leaf (2,4,3,8,2)) (.leaf (2,4,4,10,2)))) (.node 11504 (.leaf (2,4,6,9,4)) (.node 12194 (.leaf (2,4,7,4,5)) (.leaf (2,4,9,8,5))))) (.node 24389 (.node 23129 (.leaf (2,4,1,11,5)) (.node 23384 (.leaf (2,4,1,10,10)) (.leaf (2,4,7,11,10)))) (.node 30914 (.node 25304 (.leaf (2,4,8,4,11)) (.leaf (2,4,3,10,11))) (.node 34679 (.leaf (2,4,3,5,14)) (.leaf (2,4,1,2,16))))))

set_option maxRecDepth 100000 in
private def t11 : Tree :=
  (.node 22751 (.node 11944 (.node 7211 (.node 4616 (.node 3686 (.node 3029 (.node 2470 (.node 2380 (.node 2336 (.leaf (2,1,1,1,1)) (.leaf (2,3,1,1,1))) (.node 2459 (.leaf (1,3,4,1,1)) (.leaf (2,4,9,1,1)))) (.node 2831 (.node 2615 (.leaf (1,3,10,1,1)) (.leaf (2,1,9,2,1))) (.node 2965 (.leaf (2,3,1,4,1)) (.leaf (1,3,10,4,1))))) (.node 3515 (.node 3365 (.node 3110 (.leaf (2,4,3,5,1)) (.leaf (2,1,9,5,1))) (.node 3484 (.leaf (2,1,4,7,1)) (.leaf (1,1,1,8,1)))) (.node 3566 (.node 3565 (.leaf (2,1,3,8,1)) (.leaf (1,3,6,8,1))) (.node 3670 (.leaf (2,3,6,8,1)) (.leaf (1,3,2,9,1)))))) (.node 4271 (.node 3935 (.node 3761 (.node 3739 (.leaf (2,3,3,9,1)) (.leaf (1,1,7,9,1))) (.node 3821 (.leaf (2,3,8,9,1)) (.leaf (2,3,1,10,1)))) (.node 4151 (.node 4094 (.leaf (2,1,9,10,1)) (.leaf (2,4,8,11,1))) (.node 4190 (.leaf (2,3,1,12,1)) (.leaf (2,1,4,12,1))))) (.node 4481 (.node 4289 (.node 4280 (.leaf (2,3,9,12,1)) (.leaf (2,1,10,12,1))) (.node 4474 (.leaf (2,4,10,12,1)) (.leaf (1,1,1,1,2)))) (.node 4550 (.node 4526 (.leaf (2,3,1,1,2)) (.leaf (2,3,4,1,2))) (.node 4580 (.leaf (2,1,6,1,2)) (.leaf (2,1,8,1,2))))))) (.node 5914 (.node 5096 (.node 4855 (.node 4811 (.node 4649 (.leaf (2,3,10,1,2)) (.leaf (2,4,1,2,2))) (.node 4835 (.leaf (2,3,1,3,2)) (.leaf (2,1,3,3,2)))) (.node 5006 (.node 4910 (.leaf (1,3,4,3,2)) (.leaf (2,1,8,3,2))) (.node 5075 (.leaf (2,3,3,4,2)) (.leaf (2,1,8,4,2))))) (.node 5636 (.node 5519 (.node 5110 (.leaf (2,3,9,4,2)) (.leaf (1,3,10,4,2))) (.node 5585 (.leaf (2,4,4,7,2)) (.leaf (2,1,9,7,2)))) (.node 5711 (.node 5674 (.leaf (2,3,1,8,2)) (.leaf (1,1,4,8,2))) (.node 5815 (.leaf (2,3,6,8,2)) (.leaf (1,3,2,9,2)))))) (.node 6626 (.node 6311 (.node 6176 (.node 5998 (.leaf (1,1,9,9,2)) (.leaf (1,4,3,10,2))) (.node 6304 (.leaf (2,3,4,11,2)) (.leaf (1,1,2,12,2)))) (.node 6409 (.node 6404 (.leaf (2,3,2,12,2)) (.leaf (2,4,8,12,2))) (.node 6434 (.leaf (1,1,9,12,2)) (.leaf (2,4,10,12,2))))) (.node 6911 (.node 6670 (.node 6656 (.leaf (2,3,1,1,3)) (.leaf (2,3,3,1,3))) (.node 6755 (.leaf (1,3,4,1,3)) (.leaf (2,1,10,1,3)))) (.node 6986 (.node 6949 (.leaf (2,3,9,2,3)) (.leaf (1,1,1,3,3))) (.node 7204 (.leaf (2,3,3,3,3)) (.leaf (1,1,7,4,3)))))))) (.node 9071 (.node 8140 (.node 7745 (.node 7391 (.node 7286 (.node 7255 (.leaf (2,3,7,4,3)) (.leaf (1,3,10,4,3))) (.node 7385 (.leaf (2,3,1,5,3)) (.leaf (2,1,8,5,3)))) (.node 7616 (.node 7420 (.leaf (2,3,8,5,3)) (.leaf (1,3,10,5,3))) (.node 7693 (.leaf (2,3,1,7,3)) (.leaf (1,4,6,7,3))))) (.node 7940 (.node 7880 (.node 7805 (.leaf (2,1,10,7,3)) (.leaf (2,1,3,8,3))) (.node 7895 (.leaf (2,1,8,8,3)) (.leaf (2,1,9,8,3)))) (.node 8020 (.node 7960 (.leaf (2,1,1,9,3)) (.leaf (1,3,2,9,3))) (.node 8135 (.leaf (1,3,6,9,3)) (.leaf (2,1,3,10,3)))))) (.node 8561 (.node 8215 (.node 8189 (.node 8180 (.leaf (1,3,3,10,3)) (.leaf (2,1,6,10,3))) (.node 8210 (.leaf (2,4,6,10,3)) (.leaf (2,1,8,10,3)))) (.node 8381 (.node 8369 (.leaf (1,3,8,10,3)) (.leaf (2,4,7,11,3))) (.node 8444 (.leaf (2,3,8,11,3)) (.leaf (2,4,1,12,3))))) (.node 8785 (.node 8579 (.node 8576 (.leaf (2,3,9,12,3)) (.leaf (2,3,10,12,3))) (.node 8771 (.leaf (2,4,10,12,3)) (.leaf (2,3,1,1,4)))) (.node 8845 (.node 8815 (.leaf (1,3,2,1,4)) (.leaf (1,3,4,1,4))) (.node 8899 (.leaf (1,3,6,1,4)) (.leaf (1,1,10,1,4))))))) (.node 10499 (.node 9965 (.node 9430 (.node 9386 (.node 9100 (.leaf (2,3,10,2,4)) (.leaf (1,3,1,3,4))) (.node 9400 (.leaf (2,3,9,4,4)) (.leaf (1,3,10,4,4)))) (.node 9478 (.node 9460 (.leaf (1,3,1,5,4)) (.leaf (1,3,3,5,4))) (.node 9806 (.leaf (1,4,4,5,4)) (.leaf (2,3,4,7,4))))) (.node 10249 (.node 10181 (.node 10105 (.leaf (2,1,4,8,4)) (.leaf (1,3,2,9,4))) (.node 10190 (.leaf (2,3,7,9,4)) (.leaf (2,1,8,9,4)))) (.node 10346 (.node 10271 (.leaf (1,1,1,10,4)) (.leaf (2,3,2,10,4))) (.node 10421 (.leaf (2,3,7,10,4)) (.leaf (2,3,1,11,4)))))) (.node 11120 (.node 10910 (.node 10714 (.node 10661 (.leaf (2,4,6,11,4)) (.leaf (2,3,6,12,4))) (.node 10721 (.leaf (1,1,10,12,4)) (.leaf (2,3,10,12,4)))) (.node 10960 (.node 10955 (.leaf (2,1,1,1,5)) (.leaf (2,1,4,1,5))) (.node 10991 (.leaf (1,3,4,1,5)) (.leaf (2,3,6,1,5))))) (.node 11285 (.node 11204 (.node 11186 (.leaf (2,1,4,2,5)) (.leaf (2,3,8,2,5))) (.node 11261 (.leaf (2,4,9,2,5)) (.leaf (2,3,2,3,5)))) (.node 11440 (.node 11321 (.leaf (2,1,4,3,5)) (.leaf (2,3,6,3,5))) (.node 11545 (.leaf (1,3,3,4,5)) (.node 11899 (.leaf (1,3,10,4,5)) (.leaf (1,1,1,7,5)))))))))) (.node 15805 (.node 14135 (.node 12679 (.node 12208 (.node 12020 (.node 11983 (.node 11945 (.leaf (1,1,4,7,5)) (.leaf (2,1,4,7,5))) (.node 11996 (.leaf (1,4,6,7,5)) (.leaf (2,3,7,7,5)))) (.node 12155 (.node 12034 (.leaf (2,1,9,7,5)) (.leaf (1,1,10,7,5))) (.node 12184 (.leaf (2,1,7,8,5)) (.leaf (1,1,9,8,5))))) (.node 12514 (.node 12311 (.node 12250 (.leaf (1,4,10,8,5)) (.leaf (1,3,2,9,5))) (.node 12400 (.leaf (2,3,6,9,5)) (.leaf (1,3,1,10,5)))) (.node 12565 (.node 12535 (.leaf (1,1,9,10,5)) (.leaf (1,3,10,10,5))) (.node 12575 (.leaf (1,3,1,11,5)) (.leaf (2,1,2,11,5)))))) (.node 13259 (.node 13061 (.node 12754 (.node 12739 (.leaf (1,1,9,11,5)) (.leaf (1,1,2,12,5))) (.node 12809 (.leaf (1,1,3,12,5)) (.leaf (2,4,6,12,5)))) (.node 13166 (.node 13105 (.leaf (2,3,1,1,6)) (.leaf (1,3,4,1,6))) (.node 13199 (.leaf (2,3,8,1,6)) (.leaf (2,4,10,1,6))))) (.node 13469 (.node 13319 (.node 13301 (.leaf (2,4,3,2,6)) (.leaf (2,3,6,2,6))) (.node 13391 (.leaf (2,4,7,2,6)) (.leaf (2,3,1,3,6)))) (.node 14081 (.node 13655 (.leaf (2,4,6,3,6)) (.leaf (2,1,8,4,6))) (.node 14090 (.leaf (2,3,3,7,6)) (.leaf (2,1,4,7,6))))))) (.node 14810 (.node 14570 (.node 14350 (.node 14291 (.node 14180 (.leaf (2,1,7,7,6)) (.leaf (2,1,10,7,6))) (.node 14314 (.leaf (2,3,6,8,6)) (.leaf (1,1,8,8,6)))) (.node 14509 (.node 14395 (.leaf (1,3,10,8,6)) (.leaf (1,3,2,9,6))) (.node 14555 (.leaf (1,1,10,9,6)) (.leaf (2,1,2,10,6))))) (.node 14705 (.node 14636 (.node 14585 (.leaf (2,1,3,10,6)) (.leaf (2,1,4,10,6))) (.node 14645 (.leaf (2,3,7,10,6)) (.leaf (2,1,8,10,6)))) (.node 14780 (.node 14711 (.leaf (2,1,1,11,6)) (.leaf (2,3,1,11,6))) (.node 14786 (.leaf (2,1,6,11,6)) (.leaf (2,3,6,11,6)))))) (.node 15380 (.node 15005 (.node 14924 (.node 14831 (.leaf (2,1,8,11,6)) (.leaf (2,3,9,11,6))) (.node 14999 (.leaf (2,4,4,12,6)) (.leaf (2,4,9,12,6)))) (.node 15200 (.node 15014 (.leaf (2,1,10,12,6)) (.leaf (2,4,10,12,6))) (.node 15206 (.leaf (2,1,1,1,7)) (.leaf (2,3,1,1,7))))) (.node 15671 (.node 15500 (.node 15470 (.leaf (2,1,2,2,7)) (.leaf (2,1,8,2,7))) (.node 15506 (.leaf (2,1,10,2,7)) (.leaf (2,3,10,2,7)))) (.node 15785 (.node 15776 (.leaf (2,3,10,3,7)) (.leaf (2,3,6,4,7))) (.node 15791 (.leaf (2,1,7,4,7)) (.leaf (2,3,7,4,7)))))))) (.node 18380 (.node 16759 (.node 16376 (.node 15905 (.node 15835 (.node 15806 (.leaf (1,3,8,4,7)) (.leaf (2,3,8,4,7))) (.node 15865 (.leaf (1,3,10,4,7)) (.leaf (1,3,1,5,7)))) (.node 16279 (.node 15949 (.leaf (2,1,4,5,7)) (.leaf (1,1,7,5,7))) (.node 16330 (.leaf (1,1,7,7,7)) (.leaf (1,3,10,7,7))))) (.node 16540 (.node 16405 (.node 16379 (.leaf (2,3,2,8,7)) (.leaf (2,4,2,8,7))) (.node 16451 (.leaf (1,3,4,8,7)) (.leaf (2,3,7,8,7)))) (.node 16691 (.node 16565 (.leaf (1,3,2,9,7)) (.leaf (2,1,4,9,7))) (.node 16739 (.leaf (2,3,1,10,7)) (.leaf (2,4,4,10,7)))))) (.node 17351 (.node 16978 (.node 16948 (.node 16931 (.leaf (1,1,6,10,7)) (.leaf (2,3,6,11,7))) (.node 16955 (.leaf (1,4,7,11,7)) (.leaf (2,1,8,11,7)))) (.node 17054 (.node 17024 (.leaf (1,4,9,11,7)) (.leaf (2,4,1,12,7))) (.node 17159 (.leaf (2,4,3,12,7)) (.leaf (2,4,10,12,7))))) (.node 17980 (.node 17486 (.node 17395 (.leaf (2,3,1,1,8)) (.leaf (1,3,4,1,8))) (.node 17861 (.leaf (2,3,10,1,8)) (.leaf (2,3,2,4,8)))) (.node 18344 (.node 17981 (.leaf (1,3,10,4,8)) (.leaf (2,3,10,4,8))) (.node 18379 (.leaf (2,4,1,7,8)) (.leaf (1,1,4,7,8))))))) (.node 19160 (.node 18686 (.node 18536 (.node 18479 (.node 18386 (.leaf (2,1,4,7,8)) (.leaf (2,3,4,7,8))) (.node 18500 (.leaf (2,4,10,7,8)) (.leaf (2,1,1,8,8)))) (.node 18665 (.node 18635 (.leaf (2,3,3,8,8)) (.leaf (2,1,10,8,8))) (.node 18685 (.leaf (2,1,1,9,8)) (.leaf (1,3,2,9,8))))) (.node 18839 (.node 18760 (.node 18746 (.leaf (2,3,2,9,8)) (.leaf (2,3,6,9,8))) (.node 18775 (.leaf (1,3,7,9,8)) (.leaf (1,3,8,9,8)))) (.node 18965 (.node 18869 (.leaf (2,4,1,10,8)) (.leaf (2,4,3,10,8))) (.node 19049 (.leaf (2,1,10,10,8)) (.leaf (2,4,4,11,8)))))) (.node 21851 (.node 19274 (.node 19244 (.node 19169 (.leaf (2,1,1,12,8)) (.leaf (2,4,1,12,8))) (.node 19265 (.leaf (2,4,6,12,8)) (.leaf (2,1,8,12,8)))) (.node 21665 (.node 19304 (.leaf (2,4,8,12,8)) (.leaf (2,4,10,12,8))) (.node 21685 (.leaf (2,1,3,1,10)) (.leaf (1,3,4,1,10))))) (.node 22210 (.node 22064 (.node 22061 (.leaf (2,3,4,2,10)) (.leaf (2,3,7,3,10))) (.node 22165 (.leaf (2,4,7,3,10)) (.leaf (1,3,3,4,10)))) (.node 22316 (.node 22270 (.leaf (1,3,6,4,10)) (.leaf (1,3,10,4,10))) (.node 22385 (.leaf (2,3,2,5,10)) (.node 22655 (.leaf (2,1,7,5,10)) (.leaf (2,1,3,7,10))))))))))) (.node 31295 (.node 26954 (.node 24896 (.node 23786 (.node 23126 (.node 22840 (.node 22811 (.node 22790 (.leaf (2,3,9,7,10)) (.leaf (2,1,1,8,10))) (.node 22835 (.leaf (2,3,2,8,10)) (.leaf (2,1,4,8,10)))) (.node 22969 (.node 22901 (.leaf (1,3,4,8,10)) (.leaf (2,3,8,8,10))) (.node 22975 (.leaf (1,1,2,9,10)) (.leaf (1,3,2,9,10))))) (.node 23426 (.node 23225 (.node 23140 (.leaf (2,3,1,10,10)) (.leaf (1,3,2,10,10))) (.node 23381 (.leaf (2,1,8,10,10)) (.leaf (2,3,7,11,10)))) (.node 23579 (.node 23525 (.leaf (2,3,10,11,10)) (.leaf (2,1,6,12,10))) (.node 23594 (.leaf (2,4,9,12,10)) (.leaf (2,4,10,12,10)))))) (.node 24200 (.node 23860 (.node 23816 (.node 23810 (.leaf (2,3,1,1,11)) (.leaf (2,1,3,1,11))) (.node 23830 (.leaf (2,3,3,1,11)) (.leaf (1,3,4,1,11)))) (.node 24146 (.node 24071 (.leaf (1,3,6,1,11)) (.leaf (2,3,9,2,11))) (.node 24154 (.leaf (2,3,3,3,11)) (.leaf (1,1,4,3,11))))) (.node 24326 (.node 24305 (.node 24236 (.leaf (2,1,7,3,11)) (.leaf (2,3,9,3,11))) (.node 24325 (.leaf (2,1,3,4,11)) (.leaf (1,3,4,4,11)))) (.node 24566 (.node 24554 (.leaf (2,3,4,4,11)) (.leaf (2,4,8,5,11))) (.node 24889 (.leaf (2,3,9,5,11)) (.leaf (1,1,9,7,11))))))) (.node 26038 (.node 25700 (.node 25114 (.node 24980 (.node 24905 (.leaf (2,3,9,7,11)) (.leaf (2,1,10,7,11))) (.node 25010 (.leaf (2,1,4,8,11)) (.leaf (2,1,6,8,11)))) (.node 25460 (.node 25235 (.leaf (1,1,2,9,11)) (.leaf (2,1,10,9,11))) (.node 25505 (.leaf (2,1,3,11,11)) (.leaf (2,1,6,11,11))))) (.node 25970 (.node 25931 (.node 25730 (.leaf (2,1,8,12,11)) (.leaf (2,1,10,12,11))) (.node 25960 (.leaf (2,3,1,1,12)) (.leaf (1,3,3,1,12)))) (.node 25978 (.node 25975 (.leaf (2,1,4,1,12)) (.leaf (1,3,4,1,12))) (.node 26021 (.leaf (1,4,4,1,12)) (.leaf (2,3,7,1,12)))))) (.node 26429 (.node 26260 (.node 26231 (.node 26039 (.leaf (1,4,8,1,12)) (.leaf (2,4,8,1,12))) (.node 26255 (.leaf (2,3,10,2,12)) (.leaf (2,1,1,3,12)))) (.node 26336 (.node 26308 (.leaf (1,3,1,3,12)) (.leaf (1,4,4,3,12))) (.node 26360 (.leaf (2,3,6,3,12)) (.leaf (2,1,8,3,12))))) (.node 26630 (.node 26560 (.node 26534 (.leaf (2,4,1,4,12)) (.leaf (2,4,8,4,12))) (.node 26629 (.leaf (1,3,10,4,12)) (.leaf (1,1,4,5,12)))) (.node 26690 (.node 26666 (.leaf (2,1,4,5,12)) (.leaf (2,3,6,5,12))) (.node 26924 (.leaf (2,1,8,5,12)) (.leaf (2,4,1,7,12)))))))) (.node 28829 (.node 27794 (.node 27454 (.node 27295 (.node 27185 (.node 27020 (.leaf (2,4,3,7,12)) (.leaf (2,1,8,7,12))) (.node 27266 (.leaf (2,1,8,8,12)) (.leaf (2,3,2,9,12)))) (.node 27365 (.node 27326 (.leaf (1,3,4,9,12)) (.leaf (2,3,6,9,12))) (.node 27373 (.leaf (2,1,9,9,12)) (.leaf (1,4,9,9,12))))) (.node 27679 (.node 27605 (.node 27515 (.leaf (1,1,4,10,12)) (.leaf (2,1,8,10,12))) (.node 27625 (.leaf (2,1,3,11,12)) (.leaf (1,3,4,11,12)))) (.node 27701 (.node 27694 (.leaf (1,1,8,11,12)) (.leaf (1,1,9,11,12))) (.node 27703 (.leaf (2,3,9,11,12)) (.leaf (1,4,9,11,12)))))) (.node 28376 (.node 28166 (.node 27884 (.node 27839 (.leaf (2,4,4,12,12)) (.leaf (2,4,7,12,12))) (.node 28076 (.leaf (2,4,10,12,12)) (.leaf (2,3,1,1,13)))) (.node 28286 (.node 28241 (.leaf (2,3,7,1,13)) (.leaf (2,3,1,2,13))) (.node 28361 (.leaf (2,3,4,2,13)) (.leaf (2,3,9,2,13))))) (.node 28670 (.node 28544 (.node 28490 (.leaf (2,3,10,2,13)) (.leaf (2,1,7,3,13))) (.node 28640 (.leaf (2,4,10,3,13)) (.leaf (2,1,6,4,13)))) (.node 28784 (.node 28685 (.leaf (2,1,8,4,13)) (.leaf (2,1,9,4,13))) (.node 28810 (.leaf (2,4,4,5,13)) (.leaf (1,3,6,5,13))))))) (.node 30014 (.node 29465 (.node 29321 (.node 29165 (.node 29105 (.leaf (2,4,7,5,13)) (.leaf (2,1,4,7,13))) (.node 29300 (.leaf (2,1,8,7,13)) (.leaf (2,1,6,8,13)))) (.node 29360 (.node 29351 (.leaf (2,3,7,8,13)) (.leaf (2,3,9,8,13))) (.node 29413 (.leaf (2,1,10,8,13)) (.leaf (1,4,2,9,13))))) (.node 29720 (.node 29591 (.node 29555 (.leaf (2,1,6,9,13)) (.leaf (2,1,1,10,13))) (.node 29636 (.leaf (2,3,3,10,13)) (.leaf (2,3,6,10,13)))) (.node 29729 (.node 29726 (.leaf (2,1,1,11,13)) (.leaf (2,3,1,11,13))) (.node 29999 (.leaf (2,4,1,11,13)) (.leaf (2,4,8,12,13)))))) (.node 30314 (.node 30221 (.node 30029 (.node 30026 (.leaf (2,4,9,12,13)) (.leaf (2,3,10,12,13))) (.node 30220 (.leaf (2,4,10,12,13)) (.leaf (1,3,1,1,14)))) (.node 30245 (.node 30236 (.leaf (2,3,1,1,14)) (.leaf (2,3,2,1,14))) (.node 30254 (.leaf (2,1,3,1,14)) (.leaf (2,4,3,1,14))))) (.node 30755 (.node 30461 (.node 30455 (.leaf (2,4,7,1,14)) (.leaf (2,1,6,2,14))) (.node 30590 (.leaf (2,3,6,2,14)) (.leaf (2,1,4,3,14)))) (.node 30850 (.node 30794 (.leaf (2,1,4,4,14)) (.leaf (2,4,6,4,14))) (.node 30905 (.leaf (1,3,10,4,14)) (.node 31010 (.leaf (2,1,3,5,14)) (.leaf (2,1,10,5,14)))))))))) (.node 36439 (.node 33926 (.node 32699 (.node 32029 (.node 31664 (.node 31555 (.node 31325 (.leaf (2,1,7,7,14)) (.leaf (2,1,9,7,14))) (.node 31661 (.leaf (1,3,2,9,14)) (.leaf (2,3,9,9,14)))) (.node 31820 (.node 31775 (.leaf (2,4,9,9,14)) (.leaf (2,1,6,10,14))) (.node 31961 (.leaf (2,1,9,10,14)) (.leaf (2,3,7,11,14))))) (.node 32374 (.node 32174 (.node 32084 (.leaf (1,1,1,12,14)) (.leaf (2,4,4,12,14))) (.node 32366 (.leaf (2,4,10,12,14)) (.leaf (2,3,1,1,15)))) (.node 32630 (.node 32465 (.leaf (1,1,2,1,15)) (.leaf (2,1,8,1,15))) (.node 32689 (.leaf (2,1,8,2,15)) (.leaf (1,1,1,3,15)))))) (.node 33485 (.node 32960 (.node 32908 (.node 32726 (.leaf (2,4,1,3,15)) (.leaf (2,3,3,3,15))) (.node 32930 (.leaf (1,4,4,4,15)) (.leaf (2,1,6,4,15)))) (.node 33065 (.node 32989 (.leaf (2,1,8,4,15)) (.leaf (1,1,10,4,15))) (.node 33161 (.leaf (2,1,4,5,15)) (.leaf (2,3,10,5,15))))) (.node 33700 (.node 33644 (.node 33535 (.leaf (2,1,10,7,15)) (.leaf (1,3,2,8,15))) (.node 33686 (.leaf (2,4,9,8,15)) (.leaf (2,3,1,9,15)))) (.node 33799 (.node 33731 (.leaf (1,3,2,9,15)) (.leaf (2,3,4,9,15))) (.node 33800 (.leaf (1,1,9,9,15)) (.leaf (2,1,9,9,15))))))) (.node 34796 (.node 34319 (.node 34214 (.node 34180 (.node 34136 (.leaf (2,3,6,10,15)) (.leaf (2,3,9,11,15))) (.node 34181 (.leaf (1,3,1,12,15)) (.leaf (2,3,1,12,15)))) (.node 34274 (.node 34219 (.leaf (2,4,3,12,15)) (.leaf (1,1,4,12,15))) (.node 34295 (.leaf (2,4,7,12,15)) (.leaf (2,1,9,12,15))))) (.node 34528 (.node 34511 (.node 34504 (.leaf (2,4,10,12,15)) (.leaf (1,1,1,1,16))) (.node 34526 (.leaf (2,3,1,1,16)) (.leaf (2,3,2,1,16)))) (.node 34691 (.node 34550 (.leaf (1,4,2,1,16)) (.leaf (2,1,4,1,16))) (.node 34751 (.leaf (2,3,2,2,16)) (.leaf (2,3,6,2,16)))))) (.node 35309 (.node 35045 (.node 34916 (.node 34841 (.leaf (2,3,9,2,16)) (.leaf (2,3,1,3,16))) (.node 34976 (.leaf (2,3,6,3,16)) (.leaf (2,3,10,3,16)))) (.node 35179 (.node 35054 (.leaf (2,1,4,4,16)) (.leaf (2,4,4,4,16))) (.node 35195 (.leaf (1,1,2,5,16)) (.leaf (2,1,3,5,16))))) (.node 35845 (.node 35600 (.node 35539 (.leaf (2,4,10,5,16)) (.leaf (1,1,4,7,16))) (.node 35774 (.leaf (2,1,8,7,16)) (.leaf (2,4,8,8,16)))) (.node 36085 (.node 35863 (.leaf (1,3,2,9,16)) (.leaf (1,4,3,9,16))) (.node 36370 (.leaf (1,3,7,10,16)) (.node 36419 (.leaf (1,3,4,12,16)) (.leaf (2,4,7,12,16))))))))) (.node 38264 (.node 37360 (.node 36941 (.node 36755 (.node 36700 (.node 36464 (.leaf (1,1,9,12,16)) (.leaf (2,4,10,12,16))) (.node 36730 (.leaf (1,3,4,1,17)) (.leaf (1,3,6,1,17)))) (.node 36845 (.node 36785 (.leaf (2,1,8,1,17)) (.leaf (2,1,10,1,17))) (.node 36854 (.leaf (2,1,3,2,17)) (.leaf (2,4,3,2,17))))) (.node 37180 (.node 36985 (.node 36959 (.leaf (2,3,9,2,17)) (.leaf (2,4,10,2,17))) (.node 37151 (.leaf (1,3,1,3,17)) (.leaf (2,3,1,4,17)))) (.node 37285 (.node 37181 (.leaf (1,3,3,4,17)) (.leaf (2,3,3,4,17))) (.node 37286 (.leaf (1,3,10,4,17)) (.leaf (2,3,10,4,17)))))) (.node 37810 (.node 37685 (.node 37415 (.node 37414 (.leaf (1,3,4,5,17)) (.leaf (1,1,8,5,17))) (.node 37663 (.leaf (2,1,8,5,17)) (.leaf (1,4,2,7,17)))) (.node 37730 (.node 37715 (.leaf (2,1,4,7,17)) (.leaf (2,1,6,7,17))) (.node 37745 (.leaf (2,1,7,7,17)) (.leaf (2,1,8,7,17))))) (.node 37970 (.node 37904 (.node 37844 (.leaf (1,3,1,8,17)) (.leaf (2,4,3,8,17))) (.node 37946 (.leaf (2,4,7,8,17)) (.leaf (2,3,10,8,17)))) (.node 38134 (.node 37990 (.leaf (2,1,1,9,17)) (.leaf (1,3,2,9,17))) (.node 38245 (.leaf (1,1,1,10,17)) (.leaf (1,3,8,10,17))))))) (.node 39311 (.node 38609 (.node 38504 (.node 38315 (.node 38299 (.leaf (2,4,9,10,17)) (.leaf (1,1,1,11,17))) (.node 38501 (.leaf (2,1,2,11,17)) (.leaf (2,3,3,12,17)))) (.node 38546 (.node 38510 (.leaf (2,4,3,12,17)) (.leaf (2,1,4,12,17))) (.node 38563 (.leaf (2,3,6,12,17)) (.leaf (1,4,7,12,17))))) (.node 38938 (.node 38816 (.node 38801 (.leaf (2,4,10,12,17)) (.leaf (2,3,1,1,18))) (.node 38845 (.leaf (2,3,2,1,18)) (.leaf (1,3,4,1,18)))) (.node 39230 (.node 39139 (.leaf (1,4,10,1,18)) (.leaf (1,1,2,3,18))) (.node 39268 (.leaf (2,1,8,3,18)) (.leaf (1,4,10,3,18)))))) (.node 40055 (.node 39866 (.node 39425 (.node 39371 (.leaf (2,3,2,4,18)) (.leaf (2,3,6,4,18))) (.node 39430 (.leaf (2,1,10,4,18)) (.leaf (1,3,10,4,18)))) (.node 39971 (.node 39880 (.leaf (2,3,6,7,18)) (.leaf (1,3,7,7,18))) (.node 40025 (.leaf (2,3,2,8,18)) (.leaf (2,1,6,8,18))))) (.node 40286 (.node 40135 (.node 40091 (.leaf (2,1,8,8,18)) (.leaf (2,3,10,8,18))) (.node 40256 (.leaf (1,3,2,9,18)) (.leaf (2,3,10,9,18)))) (.node 40415 (.node 40355 (.leaf (2,3,1,10,18)) (.leaf (2,1,6,10,18))) (.node 40535 (.leaf (2,1,10,10,18)) (.node 40610 (.leaf (2,1,7,11,18)) (.leaf (2,1,1,12,18))))))))))))

set_option maxRecDepth 100000 in
private def t12 : Tree :=
  (.node 18416 (.node 10226 (.node 6305 (.node 4514 (.node 3374 (.node 2429 (.leaf (2,4,3,1,1)) (.node 2759 (.leaf (2,4,7,1,1)) (.leaf (2,4,7,3,1)))) (.node 3929 (.node 3815 (.leaf (2,4,4,7,1)) (.leaf (2,1,1,10,1))) (.node 4496 (.leaf (2,4,8,10,1)) (.leaf (2,3,2,1,2))))) (.node 4904 (.node 4559 (.leaf (2,4,3,1,2)) (.node 4679 (.leaf (2,4,6,1,2)) (.leaf (2,4,3,2,2)))) (.node 6134 (.node 5519 (.leaf (2,4,7,3,2)) (.leaf (2,4,4,7,2))) (.node 6176 (.leaf (2,4,1,11,2)) (.leaf (2,3,4,11,2)))))) (.node 7049 (.node 6659 (.node 6425 (.leaf (2,1,2,12,2)) (.node 6431 (.leaf (2,1,10,12,2)) (.leaf (2,3,10,12,2)))) (.node 6749 (.node 6734 (.leaf (2,4,3,1,3)) (.leaf (2,4,8,1,3))) (.node 7004 (.leaf (2,4,9,1,3)) (.leaf (2,4,4,3,3))))) (.node 8279 (.node 7205 (.leaf (2,4,7,3,3)) (.node 7664 (.leaf (2,1,7,4,3)) (.leaf (2,4,4,7,3)))) (.node 9269 (.node 9131 (.leaf (2,4,1,11,3)) (.leaf (2,3,3,3,4))) (.node 9800 (.leaf (2,4,1,4,4)) (.leaf (2,1,4,7,4))))))) (.node 14504 (.node 12074 (.node 11339 (.node 10379 (.leaf (2,3,10,9,4)) (.node 11264 (.leaf (2,4,9,10,4)) (.leaf (2,4,2,3,5)))) (.node 11954 (.node 11669 (.leaf (2,4,7,3,5)) (.leaf (2,4,7,5,5))) (.node 12005 (.leaf (2,4,4,7,5)) (.leaf (2,1,8,7,5))))) (.node 13151 (.node 12866 (.leaf (2,4,1,8,5)) (.node 13094 (.leaf (2,3,10,12,5)) (.leaf (2,4,3,1,6)))) (.node 13484 (.node 13430 (.leaf (2,3,7,1,6)) (.leaf (2,1,4,3,6))) (.node 14099 (.leaf (2,4,7,3,6)) (.leaf (2,4,4,7,6)))))) (.node 15644 (.node 15239 (.node 14801 (.leaf (2,4,9,9,6)) (.node 14825 (.leaf (2,3,7,11,6)) (.leaf (2,1,9,11,6)))) (.node 15614 (.node 15485 (.leaf (2,4,3,1,7)) (.leaf (2,1,9,2,7))) (.node 15629 (.leaf (2,4,6,3,7)) (.leaf (2,4,7,3,7))))) (.node 17396 (.node 16319 (.node 16244 (.leaf (2,4,8,3,7)) (.leaf (2,4,4,7,7))) (.node 16724 (.leaf (2,4,9,7,7)) (.leaf (2,4,3,10,7)))) (.node 17975 (.node 17774 (.leaf (2,3,4,1,8)) (.leaf (2,4,7,3,8))) (.node 18389 (.leaf (2,1,10,4,8)) (.leaf (2,4,4,7,8)))))))) (.node 29114 (.node 24026 (.node 22634 (.node 22064 (.node 19034 (.leaf (2,3,6,7,8)) (.node 21674 (.leaf (2,4,3,11,8)) (.leaf (2,4,3,1,10)))) (.node 22295 (.node 22205 (.leaf (2,4,7,3,10)) (.leaf (2,1,6,4,10))) (.node 22385 (.leaf (2,1,1,5,10)) (.leaf (2,1,7,5,10))))) (.node 23459 (.node 22760 (.leaf (2,4,1,7,10)) (.node 23216 (.leaf (2,1,10,7,10)) (.leaf (2,3,7,10,10)))) (.node 23780 (.node 23585 (.leaf (2,4,1,12,10)) (.leaf (2,1,10,12,10))) (.node 23906 (.leaf (2,1,1,1,11)) (.leaf (2,3,9,1,11)))))) (.node 26474 (.node 25484 (.node 24410 (.leaf (2,3,6,2,11)) (.node 24824 (.leaf (2,1,10,4,11)) (.leaf (2,4,4,7,11)))) (.node 26114 (.node 25964 (.leaf (2,4,4,11,11)) (.leaf (2,4,3,1,12))) (.node 26354 (.leaf (2,4,2,2,12)) (.leaf (2,4,7,3,12))))) (.node 28109 (.node 26615 (.leaf (2,4,4,4,12)) (.node 26969 (.leaf (2,1,3,5,12)) (.leaf (2,4,4,7,12)))) (.node 28505 (.node 28499 (.leaf (2,4,3,1,13)) (.leaf (2,4,7,3,13))) (.node 28739 (.leaf (2,1,8,3,13)) (.leaf (2,4,1,5,13))))))) (.node 33614 (.node 31259 (.node 30254 (.node 29186 (.leaf (2,4,4,7,13)) (.node 29666 (.leaf (2,3,9,7,13)) (.leaf (2,3,8,10,13)))) (.node 30500 (.node 30329 (.leaf (2,4,3,1,14)) (.leaf (2,4,8,1,14))) (.node 30584 (.leaf (2,1,9,2,14)) (.leaf (2,4,3,3,14))))) (.node 32789 (.node 31895 (.leaf (2,4,4,7,14)) (.node 32399 (.leaf (2,1,3,11,14)) (.leaf (2,4,3,1,15)))) (.node 33404 (.node 33374 (.leaf (2,4,7,3,15)) (.leaf (2,4,2,7,15))) (.node 33434 (.leaf (2,4,4,7,15)) (.leaf (2,4,6,7,15)))))) (.node 38909 (.node 36689 (.node 34514 (.leaf (2,4,7,8,15)) (.node 34934 (.leaf (2,4,1,1,16)) (.leaf (2,4,7,3,16)))) (.node 37694 (.node 36905 (.leaf (2,4,3,1,17)) (.leaf (2,1,7,2,17))) (.node 38834 (.leaf (2,4,4,7,17)) (.leaf (2,4,3,1,18))))) (.node 39581 (.node 39209 (.node 39005 (.leaf (2,4,8,1,18)) (.leaf (2,1,4,2,18))) (.node 39224 (.leaf (2,4,6,3,18)) (.leaf (2,4,7,3,18)))) (.node 39965 (.node 39839 (.leaf (2,3,9,5,18)) (.leaf (2,4,4,7,18))) (.node 40289 (.leaf (2,1,2,8,18)) (.leaf (2,4,1,10,18)))))))))

set_option maxRecDepth 100000 in
private def t13 : Tree :=
  (.node 18739 (.node 10019 (.node 6254 (.node 5270 (.node 4199 (.node 4184 (.leaf (1,1,3,4,1)) (.leaf (2,4,3,12,1))) (.node 4714 (.leaf (2,4,4,12,1)) (.leaf (1,1,6,2,2)))) (.node 5935 (.node 5669 (.leaf (2,1,10,5,2)) (.leaf (2,4,3,8,2))) (.node 5959 (.leaf (1,3,10,9,2)) (.node 6139 (.leaf (1,1,1,10,2)) (.leaf (1,1,2,11,2)))))) (.node 8564 (.node 6719 (.node 6305 (.leaf (2,4,9,11,2)) (.leaf (2,1,2,12,2))) (.node 7289 (.leaf (2,4,7,1,3)) (.node 8534 (.leaf (2,4,1,5,3)) (.leaf (2,4,7,12,3))))) (.node 9224 (.node 9139 (.leaf (2,4,9,12,3)) (.leaf (1,1,4,3,4))) (.node 9284 (.leaf (2,4,9,3,4)) (.node 9434 (.leaf (2,4,2,4,4)) (.leaf (2,4,1,5,4))))))) (.node 14428 (.node 12569 (.node 10619 (.node 10363 (.leaf (2,4,7,8,4)) (.leaf (1,4,8,10,4))) (.node 12509 (.leaf (2,4,3,12,4)) (.leaf (2,4,8,10,5)))) (.node 13720 (.node 13679 (.leaf (2,4,1,11,5)) (.leaf (2,4,9,4,6))) (.node 13799 (.leaf (1,3,1,5,6)) (.node 14144 (.leaf (2,4,6,5,6)) (.leaf (2,4,7,7,6)))))) (.node 16895 (.node 14788 (.node 14450 (.leaf (1,4,4,9,6)) (.leaf (2,1,6,9,6))) (.node 15584 (.leaf (1,4,6,11,6)) (.node 16889 (.leaf (2,4,4,3,7)) (.leaf (2,4,3,11,7))))) (.node 17129 (.node 17069 (.leaf (2,1,4,11,7)) (.leaf (2,4,4,12,7))) (.node 17885 (.leaf (2,4,8,12,7)) (.node 18374 (.leaf (2,1,4,4,8)) (.leaf (2,4,3,7,8)))))))) (.node 30350 (.node 25304 (.node 22933 (.node 22349 (.node 18869 (.leaf (1,1,6,9,8)) (.leaf (2,4,3,10,8))) (.node 22820 (.leaf (2,4,4,5,10)) (.leaf (2,1,3,8,10)))) (.node 23834 (.node 23129 (.leaf (1,4,10,8,10)) (.leaf (2,4,1,10,10))) (.node 25015 (.leaf (2,4,4,1,11)) (.node 25019 (.leaf (1,3,6,8,11)) (.leaf (2,4,6,8,11)))))) (.node 28409 (.node 26204 (.node 25604 (.leaf (2,4,3,10,11)) (.leaf (2,4,1,12,11))) (.node 26294 (.leaf (2,4,8,2,12)) (.node 27134 (.leaf (2,4,3,3,12)) (.leaf (2,4,4,8,12))))) (.node 29729 (.node 29504 (.leaf (2,4,1,3,13)) (.leaf (2,4,8,9,13))) (.node 29744 (.leaf (2,4,1,11,13)) (.node 30344 (.leaf (2,4,2,11,13)) (.leaf (2,4,9,1,14))))))) (.node 34304 (.node 32080 (.node 30565 (.node 30479 (.leaf (2,1,10,1,14)) (.leaf (2,4,7,2,14))) (.node 31994 (.leaf (1,3,2,3,14)) (.leaf (2,4,9,11,14)))) (.node 33479 (.node 32369 (.leaf (1,3,4,12,14)) (.leaf (2,4,1,1,15))) (.node 33944 (.leaf (2,4,9,7,15)) (.node 34063 (.leaf (2,4,7,10,15)) (.leaf (1,4,4,11,15)))))) (.node 36914 (.node 35219 (.node 35054 (.leaf (2,4,9,12,15)) (.leaf (2,4,4,4,16))) (.node 35534 (.leaf (2,4,4,5,16)) (.node 36154 (.leaf (2,4,3,7,16)) (.leaf (1,1,1,11,16))))) (.node 37904 (.node 36989 (.leaf (2,4,7,2,17)) (.leaf (2,4,1,3,17))) (.node 39295 (.leaf (2,4,7,8,17)) (.node 39823 (.leaf (1,3,1,4,18)) (.leaf (1,4,3,7,18)))))))))

set_option maxRecDepth 100000 in
private def t14 : Tree :=
  (.node 25595 (.node 13394 (.node 8300 (.leaf (2,1,6,3,1)) (.node 10616 (.leaf (2,1,3,11,3)) (.leaf (2,3,3,12,4)))) (.node 18335 (.node 17609 (.leaf (2,4,1,3,6)) (.leaf (2,4,7,2,8))) (.node 19280 (.leaf (2,1,1,7,8)) (.leaf (2,1,9,12,8))))) (.node 36284 (.node 29099 (.node 26195 (.leaf (2,1,1,12,11)) (.leaf (2,1,8,2,12))) (.node 35039 (.leaf (2,4,3,7,13)) (.leaf (2,4,3,4,16)))) (.node 37814 (.node 37364 (.leaf (2,4,9,11,16)) (.leaf (2,4,4,5,17))) (.node 38576 (.leaf (2,4,1,8,17)) (.leaf (2,3,8,12,17))))))

set_option maxRecDepth 100000 in
private def t15 : Tree :=
  (.node 25264 (.node 13844 (.node 7199 (.node 4289 (.node 3839 (.node 3599 (.leaf (1,3,4,5,1)) (.leaf (2,4,8,8,1))) (.node 4060 (.leaf (2,4,2,10,1)) (.node 4199 (.leaf (1,3,6,11,1)) (.leaf (2,4,4,12,1))))) (.node 6629 (.node 6089 (.leaf (2,4,10,12,1)) (.node 6434 (.leaf (2,4,9,10,2)) (.leaf (2,4,10,12,2)))) (.node 6764 (.leaf (2,4,1,1,3)) (.node 6805 (.leaf (2,4,10,1,3)) (.leaf (1,3,2,2,3)))))) (.node 11009 (.node 8579 (.node 8564 (.leaf (2,4,6,4,3)) (.leaf (2,4,9,12,3))) (.node 10450 (.leaf (2,4,10,12,3)) (.node 10720 (.leaf (1,3,3,11,4)) (.leaf (1,3,10,12,4))))) (.node 12179 (.node 11509 (.leaf (2,4,7,1,5)) (.node 11905 (.leaf (1,1,8,4,5)) (.leaf (1,3,1,7,5)))) (.node 12283 (.leaf (2,4,8,8,5)) (.node 13319 (.leaf (1,4,4,9,5)) (.leaf (2,4,7,2,6))))))) (.node 17129 (.node 15373 (.node 14384 (.node 13859 (.leaf (2,4,9,5,6)) (.leaf (2,4,10,5,6))) (.node 15014 (.leaf (2,4,1,9,6)) (.node 15314 (.leaf (2,4,10,12,6)) (.leaf (2,4,8,1,7))))) (.node 15674 (.node 15485 (.leaf (1,4,1,2,7)) (.node 15569 (.leaf (2,1,9,2,7)) (.leaf (2,4,3,3,7)))) (.node 15934 (.leaf (2,4,10,3,7)) (.node 16544 (.leaf (1,1,6,5,7)) (.leaf (2,4,2,9,7)))))) (.node 21710 (.node 17714 (.node 17159 (.leaf (2,4,8,12,7)) (.leaf (2,4,10,12,7))) (.node 19124 (.leaf (2,4,3,3,8)) (.node 19304 (.leaf (2,4,9,11,8)) (.leaf (2,4,10,12,8))))) (.node 23395 (.node 21763 (.leaf (2,1,6,1,10)) (.node 23339 (.leaf (1,4,9,1,10)) (.leaf (2,4,4,11,10)))) (.node 23594 (.leaf (1,3,8,11,10)) (.node 24164 (.leaf (2,4,10,12,10)) (.leaf (2,4,4,3,11)))))))) (.node 33793 (.node 30029 (.node 26954 (.node 26144 (.node 26129 (.leaf (1,1,1,10,11)) (.leaf (2,4,3,2,12))) (.node 26234 (.leaf (2,4,4,2,12)) (.node 26939 (.leaf (2,4,10,2,12)) (.leaf (2,4,2,7,12))))) (.node 28079 (.node 27764 (.leaf (2,4,3,7,12)) (.node 27884 (.leaf (2,4,2,12,12)) (.leaf (2,4,10,12,12)))) (.node 28784 (.leaf (2,4,1,1,13)) (.node 29864 (.leaf (2,4,4,5,13)) (.leaf (2,4,10,11,13)))))) (.node 32615 (.node 30974 (.node 30299 (.leaf (2,4,10,12,13)) (.leaf (2,4,6,1,14))) (.node 31370 (.leaf (2,4,7,5,14)) (.node 32174 (.leaf (2,1,1,8,14)) (.leaf (2,4,10,12,14))))) (.node 33359 (.node 32699 (.leaf (2,1,7,2,15)) (.node 32774 (.leaf (2,4,1,3,15)) (.leaf (2,4,6,3,15)))) (.node 33449 (.leaf (2,4,1,7,15)) (.node 33494 (.leaf (2,4,7,7,15)) (.leaf (2,4,10,7,15))))))) (.node 37319 (.node 36155 (.node 34319 (.node 34259 (.leaf (1,4,8,9,15)) (.leaf (2,4,6,12,15))) (.node 34709 (.leaf (2,4,10,12,15)) (.node 36019 (.leaf (2,4,3,2,16)) (.leaf (1,1,3,10,16))))) (.node 36464 (.node 36358 (.leaf (2,1,1,11,16)) (.node 36425 (.leaf (1,4,3,12,16)) (.leaf (2,1,8,12,16)))) (.node 36824 (.leaf (2,4,10,12,16)) (.node 37010 (.leaf (2,4,1,2,17)) (.leaf (2,1,3,3,17)))))) (.node 38849 (.node 38345 (.node 37649 (.leaf (2,4,1,5,17)) (.leaf (2,4,1,7,17))) (.node 38584 (.leaf (2,1,4,11,17)) (.node 38609 (.leaf (1,1,9,12,17)) (.leaf (2,4,10,12,17))))) (.node 39254 (.node 38879 (.leaf (2,4,4,1,18)) (.node 39044 (.leaf (2,4,6,1,18)) (.leaf (2,4,6,2,18)))) (.node 39899 (.leaf (2,4,9,3,18)) (.node 39979 (.leaf (2,4,8,7,18)) (.leaf (1,1,3,8,18)))))))))

set_option maxRecDepth 100000 in
private def t16 : Tree :=
  (.node 22136 (.node 12685 (.node 6725 (.node 4529 (.node 2921 (.node 2669 (.node 2465 (.leaf (2,3,2,1,1)) (.node 2591 (.leaf (2,1,10,1,1)) (.leaf (2,3,7,2,1)))) (.node 2735 (.node 2695 (.leaf (2,4,1,3,1)) (.leaf (1,3,3,3,1))) (.node 2908 (.leaf (2,1,6,3,1)) (.leaf (1,4,6,4,1))))) (.node 3605 (.node 3595 (.node 3584 (.leaf (2,3,7,4,1)) (.leaf (2,4,7,8,1))) (.node 3596 (.leaf (1,3,8,8,1)) (.leaf (2,3,8,8,1)))) (.node 4001 (.node 3701 (.leaf (2,1,9,8,1)) (.leaf (2,3,4,9,1))) (.node 4288 (.leaf (2,3,2,11,1)) (.leaf (1,4,10,12,1)))))) (.node 5630 (.node 4730 (.node 4616 (.node 4610 (.leaf (2,4,4,1,2)) (.leaf (2,1,10,1,2))) (.node 4646 (.leaf (2,3,10,1,2)) (.leaf (2,3,1,2,2)))) (.node 4849 (.node 4736 (.leaf (2,1,7,2,2)) (.leaf (2,3,7,2,2))) (.node 5189 (.leaf (1,1,4,3,2)) (.leaf (2,4,4,5,2))))) (.node 5996 (.node 5795 (.node 5735 (.leaf (2,1,1,8,2)) (.leaf (2,1,8,8,2))) (.node 5825 (.leaf (2,1,1,9,2)) (.leaf (2,1,3,9,2)))) (.node 6290 (.node 6251 (.leaf (2,3,3,10,2)) (.leaf (2,3,9,11,2))) (.node 6671 (.leaf (2,1,1,12,2)) (.leaf (2,3,4,1,3))))))) (.node 10346 (.node 8509 (.node 7091 (.node 6764 (.leaf (2,1,8,1,3)) (.node 6985 (.leaf (2,4,10,1,3)) (.leaf (1,3,3,3,3)))) (.node 7649 (.node 7325 (.leaf (2,3,10,3,3)) (.leaf (2,1,4,5,3))) (.node 7975 (.leaf (2,4,3,7,3)) (.leaf (1,3,3,9,3))))) (.node 9281 (.node 8936 (.node 8548 (.leaf (1,1,6,12,3)) (.leaf (1,4,8,12,3))) (.node 8965 (.leaf (2,3,1,2,4)) (.leaf (1,3,3,2,4)))) (.node 10001 (.node 9845 (.leaf (2,3,2,4,4)) (.leaf (2,1,7,7,4))) (.node 10085 (.leaf (2,3,6,8,4)) (.leaf (2,1,1,9,4)))))) (.node 11486 (.node 10955 (.node 10616 (.node 10391 (.leaf (2,3,7,10,4)) (.leaf (2,3,10,10,4))) (.node 10910 (.leaf (2,3,3,12,4)) (.leaf (2,1,1,1,5)))) (.node 11369 (.node 11345 (.leaf (2,1,4,1,5)) (.leaf (2,1,8,3,5))) (.node 11441 (.leaf (2,4,9,3,5)) (.leaf (2,3,3,4,5))))) (.node 11990 (.node 11576 (.node 11539 (.leaf (2,3,6,4,5)) (.leaf (1,1,10,4,5))) (.node 11621 (.leaf (2,3,1,5,5)) (.leaf (2,3,4,5,5)))) (.node 12275 (.node 12155 (.leaf (2,1,7,7,5)) (.leaf (2,1,7,8,5))) (.node 12425 (.leaf (2,1,4,9,5)) (.leaf (2,1,3,10,5)))))))) (.node 16220 (.node 14906 (.node 13655 (.node 13136 (.node 12689 (.leaf (1,3,9,11,5)) (.node 12695 (.leaf (2,4,9,11,5)) (.leaf (2,1,10,11,5)))) (.node 13301 (.node 13235 (.leaf (2,3,6,1,6)) (.leaf (2,1,2,2,6))) (.node 13511 (.leaf (2,3,6,2,6)) (.leaf (2,3,9,3,6))))) (.node 14546 (.node 14186 (.node 14066 (.leaf (2,1,8,4,6)) (.leaf (2,3,2,7,6))) (.node 14315 (.leaf (2,3,10,7,6)) (.leaf (2,1,8,8,6)))) (.node 14645 (.node 14549 (.leaf (2,3,1,10,6)) (.leaf (2,4,1,10,6))) (.node 14654 (.leaf (2,1,8,10,6)) (.leaf (2,4,8,10,6)))))) (.node 15628 (.node 15370 (.node 15005 (.node 14909 (.leaf (2,3,3,12,6)) (.leaf (2,4,3,12,6))) (.node 15275 (.leaf (2,1,10,12,6)) (.leaf (2,1,6,1,7)))) (.node 15485 (.node 15464 (.leaf (1,3,1,2,7)) (.leaf (2,4,7,2,7))) (.node 15611 (.leaf (2,1,9,2,7)) (.leaf (2,3,6,3,7))))) (.node 15770 (.node 15665 (.node 15635 (.leaf (1,4,7,3,7)) (.leaf (2,1,8,3,7))) (.node 15674 (.leaf (2,1,10,3,7)) (.leaf (2,4,10,3,7)))) (.node 15820 (.node 15800 (.leaf (2,1,6,4,7)) (.leaf (2,1,8,4,7))) (.node 15995 (.leaf (1,3,9,4,7)) (.leaf (2,1,10,5,7))))))) (.node 17864 (.node 17351 (.node 16895 (.node 16361 (.leaf (2,1,3,7,7)) (.node 16655 (.leaf (2,3,1,8,7)) (.leaf (2,1,10,9,7)))) (.node 16976 (.node 16960 (.leaf (2,1,4,11,7)) (.leaf (1,3,8,11,7))) (.node 17095 (.leaf (2,3,9,11,7)) (.leaf (1,3,6,12,7))))) (.node 17515 (.node 17471 (.node 17380 (.leaf (2,3,1,1,8)) (.leaf (1,3,3,1,8))) (.node 17510 (.leaf (2,3,9,1,8)) (.leaf (2,1,1,2,8)))) (.node 17561 (.node 17540 (.leaf (1,3,1,2,8)) (.leaf (2,1,3,2,8))) (.node 17810 (.leaf (2,3,4,2,8)) (.leaf (2,1,10,3,8)))))) (.node 18955 (.node 17950 (.node 17939 (.node 17885 (.leaf (2,4,2,4,8)) (.leaf (2,1,4,4,8))) (.node 17945 (.leaf (2,4,7,4,8)) (.leaf (2,1,8,4,8)))) (.node 18635 (.node 18515 (.leaf (1,3,8,4,8)) (.leaf (2,1,2,8,8))) (.node 18905 (.leaf (2,1,10,8,8)) (.leaf (2,1,6,10,8))))) (.node 21641 (.node 19130 (.node 19075 (.leaf (1,3,9,10,8)) (.leaf (1,3,6,11,8))) (.node 21640 (.leaf (2,1,10,11,8)) (.leaf (1,3,1,1,10)))) (.node 21899 (.node 21844 (.leaf (2,3,1,1,10)) (.leaf (1,1,4,2,10))) (.node 21965 (.leaf (2,4,7,2,10)) (.leaf (2,1,1,3,10))))))))) (.node 31010 (.node 26915 (.node 25010 (.node 23465 (.node 22751 (.node 22340 (.leaf (2,3,1,4,10)) (.node 22655 (.leaf (2,1,4,5,10)) (.leaf (2,1,3,7,10)))) (.node 23245 (.node 22886 (.leaf (2,3,9,7,10)) (.leaf (2,3,7,8,10))) (.node 23285 (.leaf (1,3,9,10,10)) (.leaf (2,1,1,11,10))))) (.node 24236 (.node 24146 (.node 23996 (.leaf (2,1,2,12,10)) (.leaf (2,3,4,2,11))) (.node 24220 (.leaf (2,3,3,3,11)) (.leaf (1,3,8,3,11)))) (.node 24469 (.node 24326 (.leaf (2,3,9,3,11)) (.leaf (2,3,4,4,11))) (.node 24851 (.leaf (1,1,3,5,11)) (.leaf (2,3,6,7,11)))))) (.node 25601 (.node 25406 (.node 25180 (.node 25031 (.leaf (2,1,6,8,11)) (.leaf (2,3,7,8,11))) (.node 25370 (.leaf (1,3,6,9,11)) (.leaf (2,1,8,10,11)))) (.node 25565 (.node 25460 (.leaf (2,3,10,10,11)) (.leaf (2,1,3,11,11))) (.node 25595 (.leaf (2,1,10,11,11)) (.leaf (2,1,1,12,11))))) (.node 26276 (.node 26065 (.node 25970 (.leaf (2,3,1,12,11)) (.leaf (2,1,4,1,12))) (.node 26126 (.leaf (1,3,10,1,12)) (.leaf (2,3,3,2,12)))) (.node 26351 (.node 26330 (.leaf (2,3,2,3,12)) (.leaf (2,1,6,3,12))) (.node 26390 (.leaf (2,3,7,3,12)) (.leaf (2,1,10,3,12))))))) (.node 28855 (.node 27749 (.node 27425 (.node 27020 (.leaf (2,1,1,7,12)) (.node 27326 (.leaf (2,1,8,7,12)) (.leaf (2,3,6,9,12)))) (.node 27704 (.node 27611 (.leaf (2,1,2,10,12)) (.leaf (2,3,3,11,12))) (.node 27740 (.leaf (2,4,9,11,12)) (.leaf (2,1,1,12,12))))) (.node 28184 (.node 28100 (.node 27860 (.leaf (2,4,1,12,12)) (.leaf (2,1,9,12,12))) (.node 28150 (.leaf (2,1,3,1,13)) (.leaf (1,3,6,1,13)))) (.node 28489 (.node 28211 (.leaf (2,4,8,1,13)) (.leaf (2,3,10,1,13))) (.node 28646 (.leaf (1,1,7,3,13)) (.leaf (2,3,6,4,13)))))) (.node 30026 (.node 29309 (.node 29264 (.node 29150 (.leaf (1,3,9,5,13)) (.leaf (2,1,7,7,13))) (.node 29306 (.leaf (2,4,3,8,13)) (.leaf (2,3,6,8,13)))) (.node 29510 (.node 29471 (.leaf (2,4,6,8,13)) (.leaf (2,3,6,9,13))) (.node 29675 (.leaf (2,1,9,9,13)) (.leaf (2,1,9,10,13))))) (.node 30641 (.node 30590 (.node 30431 (.leaf (2,3,10,12,13)) (.leaf (2,3,4,2,14))) (.node 30619 (.leaf (2,1,4,3,14)) (.leaf (1,1,6,3,14)))) (.node 30884 (.node 30674 (.leaf (2,3,7,3,14)) (.leaf (2,4,9,3,14))) (.node 31000 (.leaf (2,4,1,5,14)) (.leaf (1,3,9,5,14)))))))) (.node 34559 (.node 32960 (.node 31819 (.node 31550 (.node 31244 (.leaf (2,1,10,5,14)) (.node 31495 (.leaf (2,4,3,7,14)) (.leaf (1,3,9,8,14)))) (.node 31730 (.node 31706 (.leaf (2,1,2,9,14)) (.leaf (2,3,1,10,14))) (.node 31753 (.leaf (2,1,3,10,14)) (.leaf (1,4,4,10,14))))) (.node 32435 (.node 32384 (.node 31826 (.leaf (1,1,9,10,14)) (.leaf (2,3,9,10,14))) (.node 32390 (.leaf (2,4,2,1,15)) (.leaf (2,1,3,1,15)))) (.node 32621 (.node 32456 (.leaf (2,1,6,1,15)) (.leaf (2,3,7,1,15))) (.node 32711 (.leaf (2,3,7,2,15)) (.leaf (2,3,2,3,15)))))) (.node 33685 (.node 33350 (.node 33074 (.node 33020 (.leaf (2,1,8,4,15)) (.leaf (2,1,1,5,15))) (.node 33131 (.leaf (2,4,4,5,15)) (.leaf (2,3,8,5,15)))) (.node 33491 (.node 33431 (.leaf (2,1,1,7,15)) (.leaf (2,3,6,7,15))) (.node 33494 (.leaf (2,3,10,7,15)) (.leaf (2,4,10,7,15))))) (.node 34055 (.node 33875 (.node 33695 (.leaf (1,3,1,9,15)) (.leaf (2,1,2,9,15))) (.node 33971 (.leaf (2,1,3,10,15)) (.leaf (2,3,9,10,15)))) (.node 34190 (.node 34151 (.leaf (2,1,4,11,15)) (.leaf (2,3,10,11,15))) (.node 34535 (.leaf (2,1,2,12,15)) (.leaf (2,1,3,1,16))))))) (.node 37406 (.node 36325 (.node 35801 (.node 34844 (.node 34616 (.leaf (2,4,4,1,16)) (.leaf (2,3,8,1,16))) (.node 35585 (.leaf (2,4,1,3,16)) (.leaf (2,1,7,7,16)))) (.node 36200 (.node 35905 (.leaf (2,3,10,8,16)) (.leaf (1,3,6,9,16))) (.node 36265 (.leaf (2,1,4,11,16)) (.leaf (1,3,8,11,16))))) (.node 36986 (.node 36815 (.node 36446 (.leaf (1,3,1,12,16)) (.leaf (2,3,9,12,16))) (.node 36821 (.leaf (2,1,1,2,17)) (.leaf (2,3,1,2,17)))) (.node 37286 (.node 37154 (.leaf (2,3,1,3,17)) (.leaf (2,4,1,4,17))) (.node 37310 (.leaf (2,3,10,4,17)) (.leaf (2,1,1,5,17)))))) (.node 38801 (.node 38096 (.node 38024 (.node 37760 (.leaf (2,3,7,5,17)) (.leaf (2,1,9,7,17))) (.node 38051 (.leaf (2,4,4,9,17)) (.leaf (2,3,6,9,17)))) (.node 38276 (.node 38270 (.leaf (2,3,9,9,17)) (.leaf (2,1,10,10,17))) (.node 38510 (.leaf (2,3,10,10,17)) (.leaf (2,1,4,12,17))))) (.node 39416 (.node 39205 (.node 38840 (.leaf (2,3,1,1,18)) (.leaf (2,1,4,1,18))) (.node 39251 (.leaf (1,3,6,3,18)) (.leaf (2,3,9,3,18)))) (.node 39995 (.node 39535 (.leaf (2,3,9,4,18)) (.leaf (1,3,6,5,18))) (.node 40451 (.leaf (2,1,4,8,18)) (.leaf (2,3,1,11,18))))))))))

set_option maxRecDepth 100000 in
private def t17 : Tree :=
  (.node 16574 (.node 8519 (.node 4259 (.leaf (2,4,3,8,1)) (.node 7214 (.leaf (2,4,8,12,1)) (.leaf (2,4,7,4,3)))) (.node 12170 (.leaf (2,4,6,12,3)) (.node 14615 (.leaf (2,1,8,8,5)) (.leaf (2,1,6,10,6))))) (.node 29246 (.node 21836 (.leaf (2,4,4,9,7)) (.node 24845 (.leaf (2,3,3,2,10)) (.leaf (2,1,6,7,11)))) (.node 39425 (.node 31205 (.leaf (2,3,2,8,13)) (.leaf (2,1,1,7,14))) (.node 40256 (.leaf (2,1,10,4,18)) (.leaf (2,3,10,9,18))))))

set_option maxRecDepth 100000 in
private def t18 : Tree :=
  (.node 22105 (.node 12185 (.node 7025 (.node 3989 (.node 2924 (.node 2735 (.node 2435 (.node 2411 (.leaf (2,4,1,1,1)) (.leaf (2,3,6,1,1))) (.node 2474 (.leaf (2,1,8,1,1)) (.node 2504 (.leaf (2,4,10,1,1)) (.leaf (2,4,1,2,1))))) (.node 2800 (.node 2741 (.leaf (2,1,6,3,1)) (.node 2779 (.leaf (2,3,6,3,1)) (.leaf (1,1,9,3,1)))) (.node 2825 (.leaf (1,3,10,3,1)) (.node 2864 (.leaf (2,1,1,4,1)) (.leaf (2,4,3,4,1)))))) (.node 3539 (.node 3359 (.node 2951 (.leaf (2,4,7,4,1)) (.leaf (2,3,9,4,1))) (.node 3410 (.leaf (2,4,3,7,1)) (.node 3461 (.leaf (2,1,7,7,1)) (.leaf (2,3,10,7,1))))) (.node 3734 (.node 3596 (.leaf (2,4,4,8,1)) (.node 3614 (.leaf (2,3,8,8,1)) (.leaf (2,4,9,8,1)))) (.node 3791 (.leaf (2,4,6,9,1)) (.node 3920 (.leaf (2,3,10,9,1)) (.leaf (2,1,8,10,1))))))) (.node 5969 (.node 4970 (.node 4784 (.node 4094 (.leaf (2,4,1,11,1)) (.leaf (2,4,8,11,1))) (.node 4945 (.leaf (2,4,10,2,2)) (.node 4946 (.leaf (1,3,10,3,2)) (.leaf (2,3,10,3,2))))) (.node 5660 (.node 5249 (.leaf (2,1,1,4,2)) (.node 5594 (.leaf (2,4,8,5,2)) (.leaf (2,4,9,7,2)))) (.node 5771 (.leaf (2,1,3,8,2)) (.node 5816 (.leaf (2,3,10,8,2)) (.leaf (2,3,2,9,2)))))) (.node 6620 (.node 6170 (.node 6005 (.leaf (2,4,1,10,2)) (.node 6056 (.leaf (2,1,4,10,2)) (.leaf (2,3,7,10,2)))) (.node 6266 (.leaf (2,1,4,11,2)) (.node 6404 (.leaf (2,3,10,11,2)) (.leaf (2,4,8,12,2))))) (.node 6836 (.node 6734 (.leaf (2,1,1,1,3)) (.node 6794 (.leaf (2,4,8,1,3)) (.leaf (2,4,1,2,3)))) (.node 6884 (.leaf (2,3,4,2,3)) (.node 6989 (.leaf (2,4,7,2,3)) (.leaf (2,4,3,3,3)))))))) (.node 9806 (.node 7976 (.node 7229 (.node 7090 (.node 7031 (.leaf (2,1,6,3,3)) (.leaf (2,3,6,3,3))) (.node 7094 (.leaf (1,3,10,3,3)) (.node 7115 (.leaf (2,4,10,3,3)) (.leaf (2,1,1,4,3))))) (.node 7655 (.node 7319 (.leaf (2,4,8,4,3)) (.node 7631 (.leaf (2,4,3,5,3)) (.leaf (2,3,2,7,3)))) (.node 7856 (.leaf (2,1,4,7,3)) (.node 7894 (.leaf (2,3,6,8,3)) (.leaf (1,1,9,8,3)))))) (.node 8480 (.node 8270 (.node 8144 (.leaf (2,3,3,9,3)) (.node 8189 (.leaf (2,4,3,10,3)) (.leaf (2,4,6,10,3)))) (.node 8444 (.leaf (2,1,1,11,3)) (.node 8450 (.leaf (2,4,1,12,3)) (.leaf (2,1,2,12,3))))) (.node 9313 (.node 9235 (.leaf (2,1,4,12,3)) (.node 9260 (.leaf (1,3,10,3,4)) (.leaf (2,1,1,4,4)))) (.node 9343 (.leaf (1,4,4,4,4)) (.node 9530 (.leaf (1,4,6,4,4)) (.leaf (2,1,8,5,4))))))) (.node 11380 (.node 10391 (.node 9920 (.node 9865 (.leaf (2,3,4,7,4)) (.leaf (1,3,8,7,4))) (.node 10250 (.leaf (2,1,1,8,4)) (.node 10265 (.leaf (2,1,1,10,4)) (.leaf (2,1,2,10,4))))) (.node 10700 (.node 10421 (.leaf (2,3,10,10,4)) (.node 10631 (.leaf (2,3,1,11,4)) (.leaf (2,3,4,12,4)))) (.node 10919 (.leaf (2,1,9,12,4)) (.node 11081 (.leaf (2,4,1,1,5)) (.leaf (2,3,1,2,5)))))) (.node 11975 (.node 11501 (.node 11405 (.leaf (1,3,10,3,5)) (.node 11450 (.leaf (2,1,1,4,5)) (.leaf (2,1,4,4,5)))) (.node 11510 (.leaf (2,3,7,4,5)) (.node 11930 (.leaf (2,1,8,4,5)) (.leaf (2,1,3,7,5))))) (.node 12070 (.node 11990 (.leaf (2,1,6,7,5)) (.node 11998 (.leaf (2,1,7,7,5)) (.leaf (1,4,7,7,5)))) (.node 12074 (.leaf (1,3,1,8,5)) (.node 12104 (.leaf (2,4,1,8,5)) (.leaf (2,4,3,8,5))))))))) (.node 15614 (.node 13525 (.node 13145 (.node 12680 (.node 12521 (.node 12191 (.leaf (2,1,9,8,5)) (.leaf (2,3,9,8,5))) (.node 12566 (.leaf (2,3,9,10,5)) (.node 12644 (.leaf (2,3,1,11,5)) (.leaf (2,4,6,11,5))))) (.node 13064 (.node 12769 (.leaf (2,1,9,11,5)) (.node 12809 (.leaf (1,1,4,12,5)) (.leaf (2,4,6,12,5)))) (.node 13076 (.leaf (2,4,1,1,6)) (.node 13085 (.leaf (2,3,2,1,6)) (.leaf (2,1,3,1,6)))))) (.node 13325 (.node 13229 (.node 13196 (.leaf (2,1,7,1,6)) (.leaf (2,3,10,1,6))) (.node 13265 (.leaf (2,4,1,2,6)) (.node 13295 (.leaf (2,1,4,2,6)) (.leaf (2,1,6,2,6))))) (.node 13499 (.node 13349 (.leaf (2,1,8,2,6)) (.node 13436 (.leaf (2,4,9,2,6)) (.leaf (2,3,4,3,6)))) (.node 13505 (.leaf (2,4,8,3,6)) (.node 13514 (.leaf (2,1,9,3,6)) (.leaf (2,4,9,3,6))))))) (.node 14594 (.node 13730 (.node 13600 (.node 13550 (.leaf (1,3,10,3,6)) (.leaf (2,1,1,4,6))) (.node 13685 (.leaf (1,3,4,4,6)) (.node 13724 (.leaf (2,1,10,4,6)) (.leaf (2,4,1,5,6))))) (.node 14210 (.node 13769 (.leaf (2,1,2,5,6)) (.node 14186 (.leaf (2,4,4,5,6)) (.leaf (2,3,10,7,6)))) (.node 14264 (.leaf (2,1,1,8,6)) (.node 14339 (.leaf (2,4,4,8,6)) (.leaf (2,4,9,8,6)))))) (.node 15314 (.node 14849 (.node 14759 (.leaf (2,4,4,10,6)) (.node 14819 (.leaf (2,4,4,11,6)) (.leaf (2,4,8,11,6)))) (.node 15205 (.leaf (2,4,10,11,6)) (.node 15239 (.leaf (1,3,1,1,7)) (.leaf (2,4,3,1,7))))) (.node 15491 (.node 15344 (.leaf (2,4,8,1,7)) (.node 15374 (.leaf (2,4,10,1,7)) (.leaf (2,4,1,2,7)))) (.node 15539 (.leaf (2,3,9,2,7)) (.node 15566 (.leaf (2,4,1,3,7)) (.leaf (2,3,3,3,7)))))))) (.node 17720 (.node 16211 (.node 15905 (.node 15695 (.node 15670 (.leaf (2,4,6,3,7)) (.leaf (1,3,10,3,7))) (.node 15869 (.leaf (2,1,1,4,7)) (.node 15899 (.leaf (2,4,1,5,7)) (.leaf (2,4,3,5,7))))) (.node 15979 (.node 15914 (.leaf (2,1,4,5,7)) (.node 15950 (.leaf (2,4,4,5,7)) (.leaf (2,1,7,5,7)))) (.node 15995 (.leaf (1,1,9,5,7)) (.node 16199 (.leaf (2,1,10,5,7)) (.leaf (2,4,1,7,7)))))) (.node 16949 (.node 16529 (.node 16289 (.leaf (2,3,2,7,7)) (.node 16334 (.leaf (2,4,7,7,7)) (.leaf (2,4,10,7,7)))) (.node 16604 (.leaf (2,4,1,9,7)) (.node 16721 (.leaf (2,4,6,9,7)) (.leaf (2,3,3,10,7))))) (.node 17549 (.node 17054 (.leaf (2,4,7,11,7)) (.node 17141 (.leaf (2,4,3,12,7)) (.leaf (2,3,9,12,7)))) (.node 17636 (.leaf (2,4,3,2,8)) (.node 17705 (.leaf (2,3,9,2,8)) (.leaf (2,1,3,3,8))))))) (.node 18944 (.node 18440 (.node 17855 (.node 17815 (.leaf (2,1,4,3,8)) (.leaf (1,3,10,3,8))) (.node 17954 (.leaf (2,1,2,4,8)) (.node 18374 (.leaf (2,4,8,4,8)) (.leaf (2,4,3,7,8))))) (.node 18644 (.node 18614 (.leaf (2,1,8,7,8)) (.node 18625 (.leaf (2,4,8,8,8)) (.leaf (1,3,9,8,8)))) (.node 18740 (.leaf (2,4,10,8,8)) (.node 18749 (.leaf (2,1,6,9,8)) (.leaf (2,4,6,9,8)))))) (.node 21761 (.node 19094 (.node 18965 (.leaf (2,4,8,10,8)) (.node 19085 (.leaf (2,1,10,10,8)) (.leaf (2,1,7,11,8)))) (.node 19169 (.leaf (2,4,7,11,8)) (.node 21710 (.leaf (2,4,1,12,8)) (.leaf (2,1,6,1,10))))) (.node 21836 (.node 21770 (.leaf (2,3,9,1,10)) (.node 21809 (.leaf (2,1,10,1,10)) (.leaf (2,4,1,2,10)))) (.node 21929 (.leaf (2,3,3,2,10)) (.node 22019 (.leaf (2,4,9,2,10)) (.leaf (2,4,4,3,10)))))))))) (.node 31205 (.node 26500 (.node 24275 (.node 22990 (.node 22790 (.node 22205 (.node 22130 (.leaf (1,3,10,3,10)) (.leaf (2,1,1,4,10))) (.node 22430 (.leaf (2,1,6,4,10)) (.node 22769 (.leaf (2,1,10,5,10)) (.leaf (2,4,10,7,10))))) (.node 22886 (.node 22811 (.leaf (2,1,1,8,10)) (.node 22871 (.leaf (2,3,2,8,10)) (.leaf (2,3,6,8,10)))) (.node 22925 (.leaf (2,3,7,8,10)) (.node 22985 (.leaf (2,1,10,8,10)) (.leaf (2,1,3,9,10)))))) (.node 23411 (.node 23285 (.node 23255 (.leaf (1,3,3,9,10)) (.leaf (2,1,10,10,10))) (.node 23315 (.leaf (2,1,1,11,10)) (.node 23336 (.leaf (2,1,3,11,10)) (.leaf (2,3,4,11,10))))) (.node 23996 (.node 23579 (.leaf (2,3,9,11,10)) (.node 23810 (.leaf (2,4,9,12,10)) (.leaf (2,1,3,1,11)))) (.node 24050 (.leaf (2,3,4,2,11)) (.node 24200 (.leaf (2,1,8,2,11)) (.leaf (2,1,7,3,11))))))) (.node 25675 (.node 24776 (.node 24386 (.node 24314 (.leaf (2,1,1,4,11)) (.leaf (2,4,3,4,11))) (.node 24455 (.leaf (2,3,8,4,11)) (.node 24515 (.leaf (2,1,2,5,11)) (.leaf (2,1,6,5,11))))) (.node 25265 (.node 25106 (.leaf (2,3,1,7,11)) (.node 25226 (.leaf (2,3,1,9,11)) (.leaf (2,3,9,9,11)))) (.node 25565 (.leaf (2,1,1,10,11)) (.node 25619 (.leaf (2,1,10,11,11)) (.leaf (2,4,2,12,11)))))) (.node 26189 (.node 25979 (.node 25685 (.leaf (1,3,6,12,11)) (.node 25730 (.leaf (2,1,7,12,11)) (.leaf (2,1,10,12,11)))) (.node 26015 (.leaf (2,4,4,1,12)) (.node 26054 (.leaf (2,1,7,1,12)) (.leaf (2,4,9,1,12))))) (.node 26390 (.node 26279 (.leaf (2,4,7,2,12)) (.node 26309 (.leaf (2,4,2,3,12)) (.leaf (2,4,4,3,12)))) (.node 26396 (.leaf (2,1,10,3,12)) (.node 26420 (.leaf (2,3,10,3,12)) (.leaf (2,1,1,4,12)))))))) (.node 28769 (.node 27509 (.node 26930 (.node 26714 (.node 26684 (.leaf (1,3,6,4,12)) (.leaf (2,4,7,5,12))) (.node 26720 (.leaf (2,4,9,5,12)) (.node 26729 (.leaf (2,1,10,5,12)) (.leaf (2,4,10,5,12))))) (.node 27059 (.node 26966 (.leaf (2,1,2,7,12)) (.node 26969 (.leaf (2,3,4,7,12)) (.leaf (2,4,4,7,12)))) (.node 27283 (.leaf (2,4,10,7,12)) (.node 27464 (.leaf (1,4,3,9,12)) (.leaf (2,4,4,10,12)))))) (.node 28496 (.node 28211 (.node 27524 (.leaf (2,4,7,10,12)) (.node 27674 (.leaf (2,4,8,10,12)) (.leaf (2,4,7,11,12)))) (.node 28409 (.leaf (2,3,10,1,13)) (.node 28439 (.leaf (2,4,1,3,13)) (.leaf (2,4,3,3,13))))) (.node 28670 (.node 28565 (.leaf (2,3,7,3,13)) (.node 28601 (.leaf (2,1,1,4,13)) (.leaf (2,3,3,4,13)))) (.node 28679 (.leaf (2,1,8,4,13)) (.node 28751 (.leaf (2,4,8,4,13)) (.leaf (2,3,2,5,13))))))) (.node 29699 (.node 29069 (.node 28820 (.node 28811 (.leaf (2,4,3,5,13)) (.leaf (2,3,6,5,13))) (.node 28844 (.leaf (2,1,7,5,13)) (.node 28856 (.leaf (2,4,8,5,13)) (.leaf (2,3,9,5,13))))) (.node 29531 (.node 29105 (.leaf (2,4,1,7,13)) (.node 29354 (.leaf (2,1,4,7,13)) (.leaf (2,4,9,8,13)))) (.node 29639 (.leaf (2,3,10,9,13)) (.node 29684 (.leaf (2,4,6,10,13)) (.leaf (2,4,9,10,13)))))) (.node 30665 (.node 30314 (.node 29849 (.leaf (2,4,10,10,13)) (.node 29894 (.leaf (2,4,9,11,13)) (.leaf (2,4,1,12,13)))) (.node 30470 (.leaf (2,4,7,1,14)) (.node 30515 (.leaf (2,1,7,2,14)) (.leaf (2,1,10,2,14))))) (.node 30710 (.node 30685 (.leaf (2,1,9,3,14)) (.node 30689 (.leaf (1,3,10,3,14)) (.leaf (2,4,10,3,14)))) (.node 30920 (.leaf (2,1,1,4,14)) (.node 30965 (.leaf (2,1,4,5,14)) (.leaf (2,1,7,5,14))))))))) (.node 34975 (.node 32830 (.node 31885 (.node 31325 (.node 31250 (.node 31229 (.leaf (2,1,1,7,14)) (.leaf (2,4,2,7,14))) (.node 31259 (.leaf (2,1,4,7,14)) (.node 31316 (.leaf (2,4,4,7,14)) (.leaf (2,3,8,7,14))))) (.node 31730 (.node 31460 (.leaf (2,1,9,7,14)) (.node 31715 (.leaf (2,1,7,8,14)) (.leaf (2,1,2,10,14)))) (.node 31775 (.leaf (2,1,3,10,14)) (.node 31805 (.leaf (2,1,6,10,14)) (.leaf (2,1,8,10,14)))))) (.node 32495 (.node 32374 (.node 31945 (.leaf (1,3,2,11,14)) (.node 32084 (.leaf (1,3,6,11,14)) (.leaf (2,4,4,12,14)))) (.node 32444 (.leaf (1,1,2,1,15)) (.node 32459 (.leaf (2,4,6,1,15)) (.leaf (2,4,7,1,15))))) (.node 32669 (.node 32564 (.leaf (2,1,10,1,15)) (.node 32579 (.leaf (2,4,3,2,15)) (.leaf (2,4,4,2,15)))) (.node 32780 (.leaf (2,4,10,2,15)) (.node 32789 (.leaf (2,1,7,3,15)) (.leaf (2,4,7,3,15))))))) (.node 34061 (.node 33374 (.node 32855 (.node 32834 (.leaf (1,3,10,3,15)) (.leaf (2,4,10,3,15))) (.node 33059 (.leaf (2,1,1,4,15)) (.node 33359 (.leaf (2,4,3,5,15)) (.leaf (2,4,1,7,15))))) (.node 33716 (.node 33389 (.leaf (2,4,2,7,15)) (.node 33559 (.leaf (2,4,3,7,15)) (.leaf (1,1,4,8,15)))) (.node 33899 (.leaf (2,3,3,9,15)) (.node 34049 (.leaf (2,4,4,10,15)) (.leaf (2,4,3,11,15)))))) (.node 34649 (.node 34151 (.node 34109 (.leaf (2,3,4,11,15)) (.node 34139 (.leaf (2,4,7,11,15)) (.leaf (2,4,9,11,15)))) (.node 34294 (.leaf (2,3,10,11,15)) (.node 34556 (.leaf (1,1,9,12,15)) (.leaf (2,3,4,1,16))))) (.node 34919 (.node 34796 (.leaf (2,4,10,1,16)) (.node 34844 (.leaf (2,3,9,2,16)) (.leaf (2,4,1,3,16)))) (.node 34934 (.leaf (2,4,6,3,16)) (.node 34955 (.leaf (2,4,7,3,16)) (.leaf (2,1,9,3,16)))))))) (.node 37946 (.node 36689 (.node 36209 (.node 35600 (.node 35110 (.leaf (1,3,10,3,16)) (.leaf (1,3,8,4,16))) (.node 35789 (.leaf (2,1,8,7,16)) (.node 35906 (.leaf (2,4,9,8,16)) (.leaf (2,3,6,9,16))))) (.node 36419 (.node 36245 (.leaf (2,4,4,11,16)) (.node 36281 (.leaf (2,1,7,11,16)) (.leaf (2,3,9,11,16)))) (.node 36461 (.leaf (2,4,7,12,16)) (.node 36650 (.leaf (2,3,10,12,16)) (.leaf (2,1,1,1,17)))))) (.node 37409 (.node 37120 (.node 36764 (.leaf (2,4,3,1,17)) (.node 36896 (.leaf (2,4,8,1,17)) (.leaf (2,3,6,2,17)))) (.node 37250 (.leaf (1,3,10,3,17)) (.node 37355 (.leaf (2,1,8,4,17)) (.leaf (2,1,4,5,17))))) (.node 37766 (.node 37685 (.leaf (2,4,7,5,17)) (.node 37736 (.leaf (2,1,4,7,17)) (.leaf (2,3,7,7,17)))) (.node 37805 (.leaf (2,3,9,7,17)) (.node 37889 (.leaf (2,1,1,8,17)) (.leaf (2,4,6,8,17))))))) (.node 39431 (.node 38600 (.node 38189 (.node 38186 (.leaf (2,3,10,8,17)) (.leaf (2,3,4,10,17))) (.node 38474 (.leaf (2,4,4,10,17)) (.node 38504 (.leaf (2,4,1,12,17)) (.leaf (2,4,3,12,17))))) (.node 39265 (.node 38960 (.leaf (2,1,10,12,17)) (.node 38981 (.leaf (2,1,1,2,18)) (.leaf (2,3,2,2,18)))) (.node 39290 (.leaf (1,3,10,3,18)) (.node 39386 (.leaf (2,1,1,4,18)) (.leaf (2,3,7,4,18)))))) (.node 40151 (.node 39860 (.node 39530 (.leaf (2,3,10,4,18)) (.node 39580 (.leaf (2,1,6,5,18)) (.leaf (1,3,9,5,18)))) (.node 39980 (.leaf (2,1,6,7,18)) (.node 40085 (.leaf (2,1,3,8,18)) (.leaf (2,1,10,8,18))))) (.node 40580 (.node 40316 (.leaf (2,3,3,9,18)) (.node 40445 (.leaf (2,3,3,10,18)) (.leaf (2,1,1,11,18)))) (.node 40631 (.leaf (2,1,10,11,18)) (.node 40685 (.leaf (2,3,2,12,18)) (.leaf (2,1,6,12,18)))))))))))

set_option maxRecDepth 100000 in
private def t19 : Tree :=
  (.node 29224 (.node 4580 (.node 3920 (.leaf (1,1,9,5,1)) (.leaf (2,1,8,10,1))) (.node 7856 (.leaf (2,1,8,1,2)) (.node 15905 (.leaf (2,3,6,8,3)) (.leaf (2,1,4,5,7))))) (.node 31714 (.node 29396 (.leaf (1,1,1,8,13)) (.leaf (2,3,1,9,13))) (.node 34136 (.leaf (1,1,2,10,14)) (.node 38884 (.leaf (2,3,9,11,15)) (.leaf (1,1,7,1,18))))))

set_option maxRecDepth 100000 in
private def t20 : Tree :=
  (.node 22634 (.node 11654 (.node 6014 (.node 4094 (.node 2834 (.leaf (2,4,4,2,1)) (.node 4079 (.leaf (2,4,1,4,1)) (.leaf (2,4,7,11,1)))) (.node 4754 (.node 4679 (.leaf (2,4,8,11,1)) (.leaf (2,4,3,2,2))) (.node 5234 (.leaf (2,4,8,2,2)) (.leaf (2,4,7,5,2))))) (.node 8159 (.node 7409 (.node 6149 (.leaf (2,4,4,10,2)) (.leaf (2,4,2,11,2))) (.node 7979 (.leaf (2,4,9,5,3)) (.leaf (2,4,3,9,3)))) (.node 8779 (.node 8555 (.leaf (2,4,4,10,3)) (.leaf (2,1,9,12,3))) (.node 11458 (.leaf (1,1,2,1,4)) (.leaf (1,4,4,4,5)))))) (.node 16484 (.node 14225 (.node 12194 (.node 12163 (.leaf (2,4,6,5,5)) (.leaf (1,4,7,8,5))) (.node 12614 (.leaf (2,4,9,8,5)) (.leaf (2,4,4,11,5)))) (.node 14924 (.node 14594 (.leaf (2,1,2,8,6)) (.leaf (2,4,4,10,6))) (.node 15374 (.leaf (2,4,4,12,6)) (.leaf (2,4,1,2,7))))) (.node 18374 (.node 17024 (.node 16964 (.leaf (2,4,9,8,7)) (.leaf (2,4,8,11,7))) (.node 17444 (.leaf (2,4,1,12,7)) (.leaf (2,4,7,1,8)))) (.node 21839 (.node 19274 (.leaf (2,4,3,7,8)) (.leaf (2,4,8,12,8))) (.node 22379 (.leaf (2,4,3,2,10)) (.leaf (2,4,6,5,10))))))) (.node 32969 (.node 27839 (.node 25394 (.node 23384 (.node 22754 (.leaf (2,4,1,7,10)) (.leaf (2,4,9,7,10))) (.node 24389 (.leaf (2,4,7,11,10)) (.leaf (2,4,8,4,11)))) (.node 27329 (.node 26420 (.leaf (2,4,9,10,11)) (.leaf (2,1,1,4,12))) (.node 27674 (.leaf (2,4,6,9,12)) (.leaf (2,4,7,11,12))))) (.node 30494 (.node 29354 (.node 28409 (.leaf (2,4,7,12,12)) (.leaf (2,4,1,3,13))) (.node 30014 (.leaf (2,4,9,8,13)) (.leaf (2,4,9,12,13)))) (.node 30914 (.node 30599 (.leaf (2,4,8,2,14)) (.leaf (2,4,4,3,14))) (.node 31214 (.leaf (2,4,3,5,14)) (.leaf (2,4,1,7,14)))))) (.node 35219 (.node 34219 (.node 33929 (.node 33059 (.leaf (2,4,8,4,15)) (.leaf (2,4,3,5,15))) (.node 34214 (.leaf (2,4,6,10,15)) (.leaf (2,4,3,12,15)))) (.node 34679 (.node 34604 (.leaf (1,1,4,12,15)) (.leaf (2,4,7,1,16))) (.node 34949 (.leaf (2,4,1,2,16)) (.leaf (2,4,8,3,16))))) (.node 36914 (.node 36779 (.node 35624 (.leaf (2,4,4,5,16)) (.leaf (2,4,9,7,16))) (.node 36824 (.leaf (2,4,9,1,17)) (.leaf (2,4,1,2,17)))) (.node 38549 (.node 37034 (.leaf (2,4,7,2,17)) (.leaf (2,4,4,3,17))) (.node 38804 (.leaf (2,4,6,12,17)) (.leaf (2,4,1,1,18))))))))

set_option maxRecDepth 100000 in
private def t21 : Tree :=
  (.node 22729 (.node 14984 (.node 9569 (.node 4949 (.leaf (2,4,1,12,1)) (.node 8474 (.leaf (2,4,10,3,2)) (.leaf (2,4,3,12,3)))) (.node 12695 (.node 12044 (.leaf (2,4,10,5,4)) (.leaf (2,4,10,7,5))) (.node 13274 (.leaf (2,1,10,11,5)) (.leaf (2,4,4,2,6))))) (.node 17060 (.node 15209 (.leaf (2,4,8,12,6)) (.node 16888 (.leaf (2,4,1,1,7)) (.leaf (1,4,3,11,7)))) (.node 17804 (.node 17114 (.leaf (2,1,4,12,7)) (.leaf (2,4,7,12,7))) (.node 21779 (.leaf (2,4,9,3,8)) (.leaf (2,4,10,1,10)))))) (.node 28175 (.node 27014 (.node 24089 (.leaf (1,1,8,7,10)) (.node 25439 (.leaf (2,4,10,2,11)) (.leaf (2,4,1,11,11)))) (.node 27869 (.node 27094 (.leaf (2,4,7,7,12)) (.leaf (1,1,2,8,12))) (.node 28124 (.leaf (2,4,9,12,12)) (.leaf (2,4,4,1,13))))) (.node 32729 (.node 29969 (.node 28859 (.leaf (2,1,8,1,13)) (.leaf (2,4,9,5,13))) (.node 31213 (.leaf (2,4,6,12,13)) (.leaf (1,4,1,7,14)))) (.node 35944 (.node 34229 (.leaf (2,4,3,3,15)) (.leaf (2,4,4,12,15))) (.node 37754 (.leaf (1,1,9,9,16)) (.leaf (2,4,8,7,17)))))))

set_option maxRecDepth 100000 in
private def t22 : Tree :=
  (.node 19204 (.node 11579 (.node 6049 (.node 3134 (.node 2594 (.leaf (2,4,1,1,1)) (.node 2999 (.leaf (2,4,7,2,1)) (.leaf (2,4,1,5,1)))) (.node 4715 (.leaf (2,4,10,5,1)) (.node 5480 (.leaf (2,1,6,2,2)) (.leaf (2,1,2,7,2))))) (.node 7334 (.node 6125 (.leaf (1,1,7,10,2)) (.node 6989 (.leaf (2,1,1,11,2)) (.leaf (2,4,3,3,3)))) (.node 8414 (.node 8309 (.leaf (2,4,4,5,3)) (.leaf (2,4,3,11,3))) (.node 10349 (.leaf (2,4,10,11,3)) (.leaf (2,4,7,10,4)))))) (.node 14969 (.node 13364 (.node 12440 (.leaf (2,4,1,5,5)) (.node 13259 (.leaf (2,1,4,10,5)) (.leaf (2,4,3,2,6)))) (.node 14090 (.leaf (2,4,10,2,6)) (.node 14489 (.leaf (2,1,4,7,6)) (.leaf (2,4,8,9,6))))) (.node 16784 (.node 15344 (.leaf (2,4,7,12,6)) (.node 16289 (.leaf (2,4,10,1,7)) (.leaf (2,4,7,7,7)))) (.node 16979 (.node 16829 (.leaf (2,4,7,10,7)) (.leaf (2,4,10,10,7))) (.node 19049 (.leaf (2,4,9,11,7)) (.leaf (2,4,4,11,8))))))) (.node 28874 (.node 26549 (.node 22243 (.node 19234 (.leaf (1,1,4,12,8)) (.node 22183 (.leaf (1,1,6,12,8)) (.leaf (1,4,4,4,10)))) (.node 25061 (.leaf (1,4,8,4,10)) (.node 25469 (.leaf (2,3,9,8,11)) (.leaf (2,4,3,11,11))))) (.node 27059 (.node 26714 (.leaf (2,4,9,4,12)) (.node 26924 (.leaf (2,4,9,5,12)) (.leaf (2,4,1,7,12)))) (.node 28361 (.node 27779 (.leaf (2,4,10,7,12)) (.leaf (2,4,3,12,12))) (.node 28829 (.leaf (2,3,9,2,13)) (.leaf (2,4,7,5,13)))))) (.node 33659 (.node 32579 (.node 29234 (.leaf (2,4,10,5,13)) (.node 30794 (.leaf (2,4,1,8,13)) (.leaf (2,4,6,4,14)))) (.node 32834 (.leaf (2,4,4,2,15)) (.node 33569 (.leaf (2,4,10,3,15)) (.leaf (2,4,4,8,15))))) (.node 35774 (.node 34184 (.leaf (2,4,10,8,15)) (.node 34916 (.leaf (2,4,1,12,15)) (.leaf (2,3,6,3,16)))) (.node 36755 (.node 36130 (.leaf (2,4,8,8,16)) (.leaf (1,3,10,10,16))) (.node 38264 (.leaf (2,1,8,1,17)) (.leaf (2,4,9,10,17))))))))

set_option maxRecDepth 100000 in
private def t23 : Tree :=
  (.node 28829 (.node 25369 (.node 17804 (.node 10721 (.leaf (2,3,9,10,1)) (.node 13259 (.leaf (2,3,10,12,4)) (.leaf (2,4,3,2,6)))) (.node 19049 (.leaf (2,4,9,3,8)) (.node 22979 (.leaf (2,4,4,11,8)) (.leaf (2,4,2,9,10))))) (.node 26924 (.node 25730 (.leaf (1,1,8,10,11)) (.node 25934 (.leaf (2,1,10,12,11)) (.leaf (2,4,1,1,12)))) (.node 27614 (.leaf (2,4,1,7,12)) (.node 28124 (.leaf (2,4,3,11,12)) (.leaf (2,4,4,1,13)))))) (.node 38225 (.node 35774 (.node 30794 (.leaf (2,4,7,5,13)) (.node 33029 (.leaf (2,4,6,4,14)) (.leaf (2,4,1,5,15)))) (.node 37760 (.leaf (2,4,8,8,16)) (.node 38015 (.leaf (2,1,9,7,17)) (.leaf (2,1,4,9,17))))) (.node 38909 (.node 38264 (.leaf (2,1,7,10,17)) (.node 38804 (.leaf (2,4,9,10,17)) (.leaf (2,4,1,1,18)))) (.node 39260 (.node 39164 (.leaf (2,4,8,1,18)) (.leaf (2,4,3,3,18))) (.node 39926 (.leaf (2,1,10,3,18)) (.leaf (2,3,10,7,18)))))))

set_option maxRecDepth 100000 in
private def t24 : Tree :=
  (.node 18806 (.node 10331 (.node 6005 (.node 3655 (.node 2801 (.leaf (2,3,10,2,1)) (.node 3095 (.leaf (2,3,10,3,1)) (.leaf (2,1,8,5,1)))) (.node 5516 (.node 5510 (.leaf (1,3,1,9,1)) (.leaf (2,1,4,7,2))) (.node 5630 (.leaf (2,3,4,7,2)) (.leaf (2,1,1,8,2))))) (.node 8351 (.node 6655 (.leaf (2,1,4,10,2)) (.node 6955 (.leaf (1,3,3,1,3)) (.leaf (1,3,1,3,3)))) (.node 9026 (.node 8780 (.leaf (2,3,6,11,3)) (.leaf (2,1,2,1,4))) (.node 10255 (.leaf (2,3,7,2,4)) (.leaf (1,3,1,10,4)))))) (.node 13661 (.node 11315 (.node 11030 (.leaf (2,3,6,10,4)) (.node 11201 (.leaf (2,1,9,1,5)) (.leaf (2,3,9,2,5)))) (.node 12191 (.node 12109 (.leaf (2,1,6,3,5)) (.leaf (1,1,4,8,5))) (.node 13241 (.leaf (2,3,9,8,5)) (.leaf (2,3,2,2,6))))) (.node 14840 (.node 14225 (.leaf (2,3,8,4,6)) (.node 14456 (.leaf (2,1,2,8,6)) (.leaf (2,3,6,9,6)))) (.node 15380 (.node 14900 (.leaf (2,1,10,11,6)) (.leaf (2,1,3,12,6))) (.node 17950 (.leaf (2,1,2,2,7)) (.leaf (1,3,8,4,8))))))) (.node 27200 (.node 24221 (.node 22091 (.node 19000 (.leaf (2,3,10,9,8)) (.node 22055 (.leaf (1,3,1,11,8)) (.leaf (2,1,7,3,10)))) (.node 23455 (.node 22661 (.leaf (2,3,9,3,10)) (.leaf (2,3,3,7,10))) (.node 24116 (.leaf (1,3,1,12,10)) (.leaf (2,3,1,3,11))))) (.node 26525 (.node 24800 (.leaf (2,3,8,3,11)) (.node 25535 (.leaf (2,1,3,7,11)) (.leaf (2,1,8,11,11)))) (.node 26930 (.node 26636 (.leaf (2,1,8,4,12)) (.leaf (2,3,4,5,12))) (.node 26990 (.leaf (2,1,2,7,12)) (.leaf (2,1,6,7,12)))))) (.node 30545 (.node 28700 (.node 28244 (.leaf (2,1,9,8,12)) (.node 28580 (.leaf (2,4,1,2,13)) (.leaf (2,1,2,4,13)))) (.node 29981 (.node 29696 (.leaf (2,1,10,4,13)) (.leaf (2,3,10,10,13))) (.node 30260 (.leaf (2,3,7,12,13)) (.leaf (2,1,4,1,14))))) (.node 32366 (.node 31886 (.leaf (2,1,1,3,14)) (.node 32030 (.leaf (2,3,2,11,14)) (.leaf (2,1,1,12,14)))) (.node 33680 (.node 32615 (.leaf (2,3,1,1,15)) (.leaf (2,1,7,2,15))) (.node 35240 (.leaf (2,1,1,9,15)) (.leaf (2,1,6,5,16))))))))

set_option maxRecDepth 100000 in
private def t25 : Tree :=
  (.node 11680 (.node 6965 (.leaf (1,3,9,12,2)) (.node 9100 (.leaf (2,1,2,3,3)) (.leaf (1,3,1,3,4)))) (.node 36125 (.node 14375 (.leaf (1,3,8,5,5)) (.leaf (2,1,1,9,6))) (.node 37180 (.leaf (2,1,10,10,16)) (.leaf (1,3,3,4,17)))))

set_option maxRecDepth 100000 in
private def t26 : Tree :=
  (.node 32444 (.leaf (2,1,3,9,6)) (.leaf (2,4,6,1,15)))

set_option maxRecDepth 100000 in
private def t27 : Tree :=
  (.node 32831 (.node 15455 (.leaf (2,1,10,1,7)) (.node 16370 (.leaf (2,1,7,2,7)) (.leaf (2,1,2,8,7)))) (.node 33359 (.node 33071 (.leaf (2,3,10,3,15)) (.leaf (2,3,4,5,15))) (.node 40564 (.leaf (2,4,1,7,15)) (.leaf (1,1,9,11,18)))))

set_option maxRecDepth 100000 in
private def t28 : Tree :=
  (.node 23899 (.node 13835 (.node 12748 (.node 11533 (.leaf (2,4,6,9,2)) (.leaf (1,4,9,4,5))) (.node 13094 (.leaf (1,4,2,12,5)) (.leaf (2,4,3,1,6)))) (.node 18044 (.node 14744 (.leaf (2,1,9,5,6)) (.leaf (2,4,3,11,6))) (.node 18389 (.leaf (2,4,3,5,8)) (.node 22244 (.leaf (2,4,4,7,8)) (.leaf (2,4,8,4,10)))))) (.node 31949 (.node 28244 (.node 26594 (.leaf (1,1,9,1,11)) (.leaf (2,4,1,5,12))) (.node 28499 (.leaf (2,4,1,2,13)) (.node 31499 (.leaf (2,4,7,3,13)) (.leaf (2,4,9,8,14))))) (.node 36044 (.node 35279 (.leaf (2,4,6,11,14)) (.leaf (2,4,8,5,16))) (.node 36944 (.leaf (2,4,4,10,16)) (.node 38399 (.leaf (2,4,9,2,17)) (.leaf (2,4,7,11,17)))))))

set_option maxRecDepth 100000 in
private def t29 : Tree :=
  (.node 30350 (.leaf (2,3,9,4,10)) (.node 31415 (.leaf (2,1,10,1,14)) (.leaf (2,1,4,8,14))))

set_option maxRecDepth 100000 in
private def t30 : Tree :=
  (.node 16469 (.node 13094 (.node 8234 (.leaf (2,4,4,11,1)) (.leaf (2,4,9,10,3))) (.node 15665 (.leaf (2,4,3,1,6)) (.leaf (2,1,10,3,7)))) (.node 28499 (.node 18389 (.leaf (2,4,8,8,7)) (.leaf (2,4,4,7,8))) (.node 36944 (.leaf (2,4,7,3,13)) (.leaf (2,4,9,2,17)))))

set_option maxRecDepth 100000 in
private def t31 : Tree :=
  (.node 37810 (.leaf (2,1,1,5,3)) (.leaf (1,3,1,8,17)))

set_option maxRecDepth 100000 in
private def t32 : Tree :=
  (.node 22430 (.node 12685 (.node 7300 (.node 5831 (.node 4235 (.node 4105 (.leaf (1,3,4,7,1)) (.leaf (1,3,9,11,1))) (.node 5479 (.leaf (2,1,7,12,1)) (.leaf (1,1,2,7,2)))) (.node 6250 (.node 5869 (.leaf (2,3,3,9,2)) (.leaf (1,1,6,9,2))) (.node 6266 (.leaf (1,3,9,11,2)) (.node 7115 (.leaf (2,3,10,11,2)) (.leaf (2,1,1,4,3)))))) (.node 9065 (.node 8395 (.node 7610 (.leaf (1,3,2,5,3)) (.leaf (2,1,1,7,3))) (.node 8486 (.leaf (1,3,9,11,3)) (.leaf (2,3,4,12,3)))) (.node 10540 (.node 9235 (.leaf (2,1,10,2,4)) (.leaf (1,3,10,3,4))) (.node 12065 (.leaf (1,3,9,11,4)) (.node 12185 (.leaf (2,1,1,8,5)) (.leaf (2,1,9,8,5))))))) (.node 15401 (.node 13769 (.node 13468 (.node 12799 (.leaf (1,3,9,11,5)) (.leaf (1,1,6,12,5))) (.node 13520 (.leaf (1,4,6,3,6)) (.leaf (2,1,10,3,6)))) (.node 14660 (.node 14456 (.leaf (2,4,4,5,6)) (.leaf (2,3,6,9,6))) (.node 14830 (.leaf (2,1,9,10,6)) (.node 14945 (.leaf (1,3,9,11,6)) (.leaf (2,1,6,12,6)))))) (.node 17705 (.node 16880 (.node 15539 (.leaf (2,3,3,2,7)) (.leaf (2,4,1,3,7))) (.node 16975 (.leaf (2,1,3,11,7)) (.leaf (1,3,9,11,7)))) (.node 19120 (.node 18131 (.leaf (2,1,3,3,8)) (.leaf (2,3,9,5,8))) (.node 19240 (.leaf (1,3,9,11,8)) (.node 22130 (.leaf (1,3,6,12,8)) (.leaf (2,1,1,4,10)))))))) (.node 33389 (.node 28280 (.node 26189 (.node 24311 (.node 23410 (.leaf (2,1,10,5,10)) (.leaf (1,3,9,11,10))) (.node 25555 (.leaf (2,3,3,4,11)) (.leaf (1,3,9,11,11)))) (.node 26525 (.node 26291 (.leaf (2,4,7,2,12)) (.leaf (2,3,3,3,12))) (.node 27649 (.leaf (2,1,8,4,12)) (.node 27700 (.leaf (1,1,6,11,12)) (.leaf (1,3,9,11,12)))))) (.node 30251 (.node 29201 (.node 28835 (.leaf (2,1,4,2,13)) (.leaf (2,1,8,5,13))) (.node 29336 (.leaf (2,3,10,7,13)) (.leaf (2,3,8,8,13)))) (.node 32360 (.node 31990 (.leaf (2,3,3,1,14)) (.leaf (1,3,9,11,14))) (.node 32503 (.leaf (2,1,1,1,15)) (.node 33359 (.leaf (1,4,10,1,15)) (.leaf (2,4,1,7,15))))))) (.node 36356 (.node 35569 (.node 34721 (.node 33941 (.leaf (2,4,3,7,15)) (.leaf (2,3,7,10,15))) (.node 34856 (.leaf (2,3,4,2,16)) (.leaf (2,3,2,3,16)))) (.node 35756 (.node 35576 (.leaf (1,1,6,7,16)) (.leaf (2,3,6,7,16))) (.node 35996 (.leaf (2,3,7,8,16)) (.node 36280 (.leaf (2,3,1,10,16)) (.leaf (1,3,9,11,16)))))) (.node 38465 (.node 37085 (.node 36725 (.leaf (2,3,3,12,16)) (.leaf (2,1,6,1,17))) (.node 37730 (.leaf (2,1,8,3,17)) (.node 38165 (.leaf (2,1,7,7,17)) (.leaf (2,1,3,10,17))))) (.node 40316 (.node 39590 (.leaf (2,1,1,12,17)) (.leaf (2,1,10,5,18))) (.node 40445 (.leaf (2,3,3,10,18)) (.node 40570 (.leaf (2,1,1,11,18)) (.leaf (1,3,9,11,18)))))))))

set_option maxRecDepth 100000 in
private def t33 : Tree :=
  (.node 18125 (.node 12869 (.node 6434 (.node 4289 (.leaf (2,4,3,5,1)) (.leaf (2,4,10,12,1))) (.node 8369 (.leaf (2,4,10,12,2)) (.node 8579 (.leaf (2,4,7,11,3)) (.leaf (2,4,10,12,3))))) (.node 15014 (.node 14459 (.leaf (2,4,10,12,5)) (.leaf (2,4,6,9,6))) (.node 16739 (.leaf (2,4,10,12,6)) (.node 17159 (.leaf (2,4,4,10,7)) (.leaf (2,4,10,12,7)))))) (.node 30029 (.node 23594 (.node 19304 (.leaf (2,1,9,5,8)) (.leaf (2,4,10,12,8))) (.node 26534 (.leaf (2,4,10,12,10)) (.node 27884 (.leaf (2,4,8,4,12)) (.leaf (2,4,10,12,12))))) (.node 34319 (.node 32174 (.leaf (2,4,10,12,13)) (.node 33644 (.leaf (2,4,10,12,14)) (.leaf (2,4,9,8,15)))) (.node 36464 (.leaf (2,4,10,12,15)) (.node 38609 (.leaf (2,4,10,12,16)) (.leaf (2,4,10,12,17)))))))

set_option maxRecDepth 100000 in
private def t34 : Tree :=
  (.node 39074 (.node 30665 (.node 24485 (.leaf (1,4,2,5,11)) (.leaf (2,1,4,5,11))) (.node 38894 (.leaf (2,1,9,3,14)) (.leaf (2,4,7,1,18)))) (.node 39298 (.node 39179 (.leaf (2,4,8,2,18)) (.leaf (2,4,4,3,18))) (.node 39539 (.leaf (1,4,1,4,18)) (.node 39914 (.leaf (2,4,6,5,18)) (.leaf (2,4,9,7,18))))))

set_option maxRecDepth 100000 in
private def t35 : Tree :=
  (.node 36035 (.leaf (2,3,1,3,6)) (.leaf (2,1,4,10,16)))

set_option maxRecDepth 100000 in
private def t36 : Tree :=
  (.node 14675 (.node 9095 (.node 3319 (.leaf (2,4,1,5,1)) (.node 8309 (.leaf (1,1,1,7,1)) (.leaf (2,4,3,11,3)))) (.node 9148 (.leaf (2,1,1,3,4)) (.node 14489 (.leaf (1,4,4,3,4)) (.leaf (2,4,8,9,6))))) (.node 26549 (.node 15254 (.leaf (2,1,10,10,6)) (.node 16784 (.leaf (2,4,4,1,7)) (.leaf (2,4,7,10,7)))) (.node 32819 (.leaf (2,4,9,4,12)) (.node 33569 (.leaf (2,4,9,3,15)) (.leaf (2,4,4,8,15))))))

set_option maxRecDepth 100000 in
private def t37 : Tree :=
  (.node 24230 (.node 13520 (.node 7004 (.node 3334 (.leaf (2,4,7,1,1)) (.node 5015 (.leaf (1,1,2,7,1)) (.leaf (2,1,4,4,2)))) (.node 11900 (.node 9191 (.leaf (2,4,4,3,3)) (.leaf (2,3,7,3,4))) (.node 12356 (.leaf (2,1,1,7,5)) (.leaf (2,3,9,9,5))))) (.node 23246 (.node 16319 (.node 15415 (.leaf (2,1,10,3,6)) (.leaf (1,3,4,2,7))) (.node 22895 (.leaf (2,4,9,7,7)) (.leaf (2,1,8,8,10)))) (.node 23810 (.node 23321 (.leaf (2,3,9,10,10)) (.leaf (2,3,3,11,10))) (.node 23981 (.leaf (2,1,3,1,11)) (.leaf (2,3,3,2,11)))))) (.node 30875 (.node 26669 (.node 25150 (.leaf (2,1,9,3,11)) (.node 25975 (.leaf (1,3,4,9,11)) (.leaf (1,3,4,1,12)))) (.node 28835 (.node 28166 (.leaf (2,4,6,5,12)) (.leaf (2,3,7,1,13))) (.node 29201 (.leaf (2,1,8,5,13)) (.leaf (2,3,10,7,13))))) (.node 33686 (.node 31910 (.node 31895 (.leaf (2,1,1,5,14)) (.leaf (2,1,3,11,14))) (.node 32639 (.leaf (2,1,4,11,14)) (.leaf (2,4,8,2,15)))) (.node 36920 (.node 36205 (.leaf (2,3,1,9,15)) (.leaf (1,3,4,11,16))) (.node 40000 (.leaf (2,1,8,2,17)) (.leaf (1,3,4,8,18)))))))

set_option maxRecDepth 100000 in
private def t38 : Tree :=
  (.leaf (2,1,1,5,1))

set_option maxRecDepth 100000 in
private def t39 : Tree :=
  (.node 22331 (.leaf (1,1,6,2,8)) (.node 30380 (.leaf (2,3,3,5,10)) (.leaf (2,1,1,2,14))))

set_option maxRecDepth 100000 in
private def t40 : Tree :=
  (.node 28664 (.node 14249 (.node 5840 (.leaf (1,4,6,5,1)) (.leaf (2,1,4,9,2))) (.node 17549 (.leaf (2,4,3,8,6)) (.node 27419 (.leaf (2,4,3,2,8)) (.leaf (2,4,1,10,12))))) (.node 31829 (.node 29069 (.leaf (2,4,7,4,13)) (.leaf (2,4,1,7,13))) (.node 36209 (.leaf (2,4,9,10,14)) (.node 37409 (.leaf (2,4,4,11,16)) (.leaf (2,4,7,5,17))))))

set_option maxRecDepth 100000 in
private def t41 : Tree :=
  (.leaf (2,1,1,2,17))

set_option maxRecDepth 100000 in
private def t42 : Tree :=
  (.node 16955 (.leaf (1,3,4,7,6)) (.leaf (2,1,8,11,7)))

set_option maxRecDepth 100000 in
private def t43 : Tree :=
  (.node 19288 (.node 11365 (.node 6370 (.node 4265 (.node 3089 (.node 2455 (.node 2405 (.node 2366 (.leaf (1,3,1,1,1)) (.leaf (2,3,3,1,1))) (.node 2420 (.leaf (2,1,6,1,1)) (.node 2444 (.leaf (2,1,7,1,1)) (.leaf (2,4,8,1,1))))) (.node 2875 (.node 2464 (.leaf (1,3,9,1,1)) (.node 2524 (.leaf (1,1,10,1,1)) (.leaf (1,1,3,2,1)))) (.node 3010 (.leaf (1,3,4,4,1)) (.node 3044 (.leaf (1,3,2,5,1)) (.leaf (2,4,4,5,1)))))) (.node 3904 (.node 3620 (.node 3590 (.leaf (2,4,7,5,1)) (.node 3604 (.leaf (2,1,8,8,1)) (.leaf (1,1,9,8,1)))) (.node 3649 (.leaf (2,1,10,8,1)) (.node 3815 (.leaf (1,1,1,9,1)) (.leaf (2,1,1,10,1))))) (.node 4054 (.node 4016 (.leaf (1,1,7,10,1)) (.node 4030 (.leaf (2,3,3,11,1)) (.leaf (1,3,4,11,1)))) (.node 4063 (.leaf (1,1,6,11,1)) (.node 4079 (.leaf (1,4,6,11,1)) (.leaf (2,4,7,11,1))))))) (.node 5144 (.node 4670 (.node 4520 (.node 4288 (.leaf (2,1,9,12,1)) (.leaf (1,4,10,12,1))) (.node 4571 (.leaf (2,1,4,1,2)) (.node 4595 (.leaf (2,3,7,1,2)) (.leaf (2,1,9,1,2))))) (.node 5089 (.node 4931 (.leaf (2,1,3,2,2)) (.node 5051 (.leaf (2,3,9,3,2)) (.leaf (2,3,6,4,2)))) (.node 5095 (.leaf (1,1,9,4,2)) (.node 5111 (.leaf (1,3,9,4,2)) (.leaf (2,3,10,4,2)))))) (.node 5815 (.node 5260 (.node 5234 (.leaf (2,4,1,5,2)) (.node 5254 (.leaf (2,4,7,5,2)) (.leaf (1,1,9,5,2)))) (.node 5516 (.leaf (1,3,9,5,2)) (.node 5660 (.leaf (2,3,4,7,2)) (.leaf (2,1,3,8,2))))) (.node 6101 (.node 5869 (.leaf (1,3,2,9,2)) (.node 5935 (.leaf (1,1,6,9,2)) (.leaf (1,3,10,9,2)))) (.node 6125 (.leaf (2,3,10,10,2)) (.node 6295 (.leaf (2,1,1,11,2)) (.leaf (1,3,1,12,2)))))))) (.node 8399 (.node 7639 (.node 7256 (.node 6665 (.node 6425 (.leaf (1,3,6,12,2)) (.leaf (2,1,10,12,2))) (.node 6755 (.leaf (2,1,4,1,3)) (.node 7196 (.leaf (2,1,10,1,3)) (.leaf (2,3,6,4,3))))) (.node 7399 (.node 7285 (.leaf (2,3,10,4,3)) (.node 7315 (.leaf (1,3,1,5,3)) (.leaf (1,3,3,5,3)))) (.node 7415 (.leaf (1,1,9,5,3)) (.node 7610 (.leaf (2,1,10,5,3)) (.leaf (2,1,1,7,3)))))) (.node 8065 (.node 7789 (.node 7660 (.leaf (1,1,3,7,3)) (.node 7745 (.leaf (1,3,4,7,3)) (.leaf (2,1,10,7,3)))) (.node 7811 (.leaf (1,1,2,8,3)) (.node 7990 (.leaf (2,3,3,8,3)) (.leaf (1,3,4,9,3))))) (.node 8290 (.node 8159 (.leaf (1,3,9,9,3)) (.node 8239 (.leaf (2,4,4,10,3)) (.leaf (1,1,10,10,3)))) (.node 8324 (.leaf (1,3,2,11,3)) (.node 8390 (.leaf (2,4,4,11,3)) (.leaf (2,1,9,11,3))))))) (.node 9536 (.node 9005 (.node 8525 (.node 8404 (.leaf (2,4,9,11,3)) (.leaf (1,1,10,11,3))) (.node 8546 (.leaf (2,1,7,12,3)) (.node 8575 (.leaf (2,3,8,12,3)) (.leaf (1,3,10,12,3))))) (.node 9221 (.node 9056 (.leaf (2,1,6,2,4)) (.node 9115 (.leaf (2,3,9,2,4)) (.leaf (1,3,2,3,4)))) (.node 9310 (.leaf (2,3,9,3,4)) (.node 9385 (.leaf (1,3,4,4,4)) (.leaf (1,3,9,4,4)))))) (.node 10460 (.node 10001 (.node 9925 (.leaf (2,3,8,5,4)) (.node 9974 (.leaf (1,3,1,8,4)) (.leaf (2,4,4,8,4)))) (.node 10031 (.leaf (2,3,6,8,4)) (.node 10390 (.leaf (2,3,8,8,4)) (.leaf (1,3,10,10,4))))) (.node 10660 (.node 10511 (.leaf (2,1,4,11,4)) (.node 10555 (.leaf (2,3,7,11,4)) (.leaf (1,3,10,11,4)))) (.node 10924 (.leaf (1,3,6,12,4)) (.node 11248 (.leaf (1,1,2,1,5)) (.leaf (1,4,1,3,5))))))))) (.node 15341 (.node 13184 (.node 12364 (.node 11578 (.node 11375 (.node 11366 (.leaf (1,3,9,3,5)) (.leaf (2,3,9,3,5))) (.node 11413 (.leaf (2,1,10,3,5)) (.node 11501 (.leaf (1,4,1,4,5)) (.leaf (2,3,7,4,5))))) (.node 11908 (.node 11600 (.leaf (1,4,1,5,5)) (.node 11666 (.leaf (2,1,3,5,5)) (.leaf (2,3,7,5,5)))) (.node 12034 (.leaf (1,4,1,7,5)) (.node 12238 (.leaf (1,1,10,7,5)) (.leaf (1,4,1,9,5)))))) (.node 12599 (.node 12431 (.node 12403 (.leaf (1,1,10,9,5)) (.node 12415 (.leaf (1,4,1,10,5)) (.leaf (1,3,2,10,5)))) (.node 12530 (.leaf (2,3,3,10,5)) (.node 12569 (.leaf (2,1,10,10,5)) (.leaf (2,4,1,11,5))))) (.node 12830 (.node 12733 (.leaf (2,4,3,11,5)) (.node 12755 (.leaf (1,4,1,12,5)) (.leaf (2,1,3,12,5)))) (.node 12866 (.leaf (2,1,8,12,5)) (.node 13145 (.leaf (2,3,10,12,5)) (.leaf (2,1,7,1,6))))))) (.node 14399 (.node 13555 (.node 13364 (.node 13325 (.leaf (2,4,9,1,6)) (.leaf (2,1,8,2,6))) (.node 13430 (.leaf (2,4,10,2,6)) (.node 13519 (.leaf (2,1,4,3,6)) (.leaf (1,1,10,3,6))))) (.node 14066 (.node 13850 (.leaf (1,3,1,4,6)) (.node 14054 (.leaf (2,1,10,5,6)) (.leaf (2,4,1,7,6)))) (.node 14125 (.leaf (2,3,2,7,6)) (.node 14345 (.leaf (1,3,6,7,6)) (.leaf (2,1,10,8,6)))))) (.node 14890 (.node 14501 (.node 14411 (.leaf (2,4,2,9,6)) (.node 14494 (.leaf (2,3,3,9,6)) (.leaf (1,1,9,9,6)))) (.node 14665 (.leaf (2,3,9,9,6)) (.node 14666 (.leaf (1,3,9,10,6)) (.leaf (2,3,9,10,6))))) (.node 14996 (.node 14914 (.leaf (1,3,2,12,6)) (.node 14995 (.leaf (1,1,4,12,6)) (.leaf (1,3,9,12,6)))) (.node 14998 (.leaf (2,3,9,12,6)) (.node 15230 (.leaf (1,4,9,12,6)) (.leaf (2,1,3,1,7)))))))) (.node 17540 (.node 16280 (.node 15650 (.node 15344 (.node 15343 (.leaf (2,3,10,1,7)) (.leaf (1,4,10,1,7))) (.node 15401 (.leaf (2,4,10,1,7)) (.node 15506 (.leaf (2,3,3,2,7)) (.leaf (2,3,10,2,7))))) (.node 16190 (.node 15656 (.leaf (2,1,9,3,7)) (.node 15671 (.leaf (2,3,9,3,7)) (.leaf (2,3,10,3,7)))) (.node 16225 (.leaf (2,1,1,7,7)) (.node 16270 (.leaf (1,3,3,7,7)) (.leaf (1,3,6,7,7)))))) (.node 16991 (.node 16799 (.node 16759 (.leaf (2,1,7,7,7)) (.node 16760 (.leaf (1,1,6,10,7)) (.leaf (2,1,6,10,7)))) (.node 16814 (.leaf (2,4,8,10,7)) (.node 16940 (.leaf (2,4,9,10,7)) (.leaf (2,1,7,11,7))))) (.node 17350 (.node 17015 (.leaf (2,3,10,11,7)) (.node 17068 (.leaf (2,1,1,12,7)) (.leaf (1,4,4,12,7)))) (.node 17395 (.leaf (1,3,1,1,8)) (.node 17464 (.leaf (1,3,4,1,8)) (.leaf (1,1,9,1,8))))))) (.node 18355 (.node 17930 (.node 17815 (.node 17615 (.leaf (2,1,3,2,8)) (.node 17809 (.leaf (2,1,8,2,8)) (.leaf (1,1,10,3,8)))) (.node 17854 (.leaf (1,3,10,3,8)) (.node 17885 (.leaf (1,1,2,4,8)) (.leaf (2,1,4,4,8))))) (.node 18095 (.node 17959 (.leaf (2,1,7,4,8)) (.node 18028 (.leaf (1,1,9,4,8)) (.leaf (1,4,2,5,8)))) (.node 18104 (.leaf (2,1,7,5,8)) (.node 18340 (.leaf (2,4,7,5,8)) (.leaf (1,3,1,7,8)))))) (.node 18949 (.node 18419 (.node 18365 (.leaf (1,3,2,7,8)) (.node 18410 (.leaf (2,1,3,7,8)) (.leaf (2,1,6,7,8)))) (.node 18425 (.leaf (2,4,6,7,8)) (.node 18460 (.leaf (2,1,7,7,8)) (.leaf (1,3,9,7,8))))) (.node 19139 (.node 19009 (.leaf (1,1,9,10,8)) (.node 19075 (.leaf (1,1,2,11,8)) (.leaf (1,3,6,11,8)))) (.node 19210 (.leaf (2,4,10,11,8)) (.node 19270 (.leaf (1,3,4,12,8)) (.leaf (1,3,8,12,8)))))))))) (.node 31660 (.node 26420 (.node 24304 (.node 22925 (.node 22055 (.node 21680 (.node 21644 (.leaf (1,4,9,12,8)) (.leaf (2,4,1,1,10))) (.node 21710 (.leaf (2,1,4,1,10)) (.node 21839 (.leaf (2,1,6,1,10)) (.leaf (2,4,3,2,10))))) (.node 22345 (.node 22106 (.leaf (2,1,7,3,10)) (.node 22256 (.leaf (2,3,10,3,10)) (.leaf (2,3,9,4,10)))) (.node 22870 (.leaf (1,3,4,5,10)) (.node 22895 (.leaf (1,3,6,8,10)) (.leaf (2,1,8,8,10)))))) (.node 23420 (.node 23125 (.node 22960 (.leaf (2,1,10,8,10)) (.node 23099 (.leaf (1,3,1,9,10)) (.leaf (2,4,10,9,10)))) (.node 23245 (.leaf (1,3,1,10,10)) (.node 23260 (.leaf (1,3,9,10,10)) (.leaf (1,3,10,10,10))))) (.node 23825 (.node 23426 (.leaf (2,1,10,11,10)) (.node 23479 (.leaf (2,3,10,11,10)) (.leaf (1,1,3,12,10)))) (.node 23980 (.leaf (2,1,4,1,11)) (.node 24065 (.leaf (1,3,3,2,11)) (.leaf (2,1,9,2,11))))))) (.node 25370 (.node 24895 (.node 24470 (.node 24415 (.leaf (1,1,3,4,11)) (.leaf (1,3,10,4,11))) (.node 24799 (.leaf (2,1,3,5,11)) (.node 24815 (.leaf (1,1,3,7,11)) (.leaf (2,1,4,7,11))))) (.node 25100 (.node 24911 (.leaf (1,3,9,7,11)) (.node 25076 (.leaf (2,3,10,7,11)) (.leaf (2,3,10,8,11)))) (.node 25240 (.leaf (2,1,1,9,11)) (.node 25364 (.leaf (1,3,10,9,11)) (.leaf (2,4,7,10,11)))))) (.node 25729 (.node 25601 (.node 25385 (.leaf (2,1,8,10,11)) (.node 25526 (.leaf (2,1,9,10,11)) (.leaf (2,3,7,11,11)))) (.node 25676 (.leaf (2,3,1,12,11)) (.node 25691 (.leaf (2,3,6,12,11)) (.leaf (2,3,7,12,11))))) (.node 26051 (.node 25949 (.leaf (1,1,10,12,11)) (.node 26044 (.leaf (2,4,2,1,12)) (.leaf (1,1,9,1,12)))) (.node 26231 (.leaf (2,3,9,1,12)) (.node 26330 (.leaf (2,3,10,2,12)) (.leaf (2,1,6,3,12)))))))) (.node 28451 (.node 27176 (.node 26584 (.node 26503 (.node 26465 (.leaf (2,1,1,4,12)) (.leaf (2,1,4,4,12))) (.node 26504 (.leaf (1,4,6,4,12)) (.node 26540 (.leaf (2,4,6,4,12)) (.leaf (2,1,9,4,12))))) (.node 27059 (.node 26624 (.leaf (1,1,1,5,12)) (.node 27026 (.leaf (2,4,3,5,12)) (.leaf (2,3,8,7,12)))) (.node 27101 (.leaf (2,4,10,7,12)) (.node 27109 (.leaf (2,3,2,8,12)) (.leaf (1,1,3,8,12)))))) (.node 27499 (.node 27365 (.node 27265 (.leaf (2,3,7,8,12)) (.node 27325 (.leaf (1,3,2,9,12)) (.leaf (1,3,6,9,12)))) (.node 27371 (.leaf (2,1,9,9,12)) (.node 27431 (.leaf (2,3,9,9,12)) (.leaf (2,3,2,10,12))))) (.node 27716 (.node 27620 (.leaf (1,1,7,10,12)) (.node 27701 (.leaf (2,1,4,11,12)) (.leaf (2,3,9,11,12)))) (.node 27785 (.leaf (2,3,10,11,12)) (.node 28274 (.leaf (2,1,4,12,12)) (.leaf (2,4,3,2,13))))))) (.node 30350 (.node 28874 (.node 28618 (.node 28514 (.leaf (2,3,4,3,13)) (.leaf (2,4,8,3,13))) (.node 28708 (.leaf (1,4,4,4,13)) (.node 28811 (.leaf (1,4,10,4,13)) (.leaf (2,3,6,5,13))))) (.node 29861 (.node 29180 (.leaf (2,4,10,5,13)) (.node 29186 (.leaf (2,1,9,7,13)) (.leaf (2,3,9,7,13)))) (.node 30265 (.leaf (2,3,10,11,13)) (.node 30296 (.leaf (1,3,4,1,14)) (.leaf (2,3,6,1,14)))))) (.node 31010 (.node 30520 (.node 30355 (.leaf (2,1,10,1,14)) (.node 30416 (.leaf (1,3,10,1,14)) (.leaf (2,3,3,2,14)))) (.node 30854 (.leaf (1,3,10,2,14)) (.node 30980 (.leaf (2,4,10,4,14)) (.leaf (2,1,8,5,14))))) (.node 31415 (.node 31214 (.leaf (2,1,10,5,14)) (.node 31289 (.leaf (2,4,1,7,14)) (.leaf (2,4,6,7,14)))) (.node 31451 (.leaf (2,1,4,8,14)) (.node 31535 (.leaf (2,3,6,8,14)) (.leaf (2,1,1,9,14))))))))) (.node 36446 (.node 33610 (.node 32561 (.node 32081 (.node 31871 (.node 31750 (.leaf (1,3,9,9,14)) (.leaf (1,3,4,10,14))) (.node 31955 (.leaf (2,3,1,11,14)) (.node 31969 (.leaf (2,1,7,11,14)) (.leaf (1,1,8,11,14))))) (.node 32404 (.node 32359 (.leaf (2,3,4,12,14)) (.node 32389 (.leaf (1,1,1,1,15)) (.leaf (1,1,3,1,15)))) (.node 32441 (.leaf (1,1,4,1,15)) (.node 32534 (.leaf (2,3,6,1,15)) (.leaf (2,4,1,2,15)))))) (.node 33065 (.node 32810 (.node 32623 (.leaf (2,3,3,2,15)) (.node 32786 (.leaf (1,4,7,2,15)) (.leaf (2,3,7,3,15)))) (.node 32834 (.leaf (2,1,9,3,15)) (.node 32900 (.leaf (2,4,10,3,15)) (.leaf (2,1,4,4,15))))) (.node 33485 (.node 33155 (.leaf (2,1,4,5,15)) (.node 33461 (.leaf (2,1,10,5,15)) (.leaf (2,3,8,7,15)))) (.node 33536 (.leaf (2,1,10,7,15)) (.node 33599 (.leaf (2,3,2,8,15)) (.leaf (2,4,6,8,15))))))) (.node 34945 (.node 33920 (.node 33629 (.node 33625 (.leaf (1,3,7,8,15)) (.leaf (1,3,8,8,15))) (.node 33875 (.leaf (2,4,8,8,15)) (.node 33896 (.leaf (2,1,3,10,15)) (.leaf (2,3,4,10,15))))) (.node 34211 (.node 34085 (.leaf (2,1,6,10,15)) (.node 34205 (.leaf (2,1,6,11,15)) (.leaf (2,1,3,12,15)))) (.node 34870 (.leaf (2,3,3,12,15)) (.node 34871 (.leaf (1,3,3,3,16)) (.leaf (2,3,3,3,16)))))) (.node 35804 (.node 35495 (.node 34949 (.leaf (1,3,8,3,16)) (.node 35261 (.leaf (2,4,8,3,16)) (.leaf (2,3,7,5,16)))) (.node 35795 (.leaf (2,1,1,7,16)) (.node 35801 (.leaf (2,1,10,8,16)) (.leaf (2,3,10,8,16))))) (.node 36176 (.node 35951 (.leaf (2,4,10,8,16)) (.node 36095 (.leaf (2,3,9,9,16)) (.leaf (2,1,8,10,16)))) (.node 36410 (.leaf (2,3,2,11,16)) (.node 36425 (.leaf (2,1,7,12,16)) (.leaf (2,1,8,12,16)))))))) (.node 38389 (.node 37190 (.node 36839 (.node 36700 (.node 36650 (.leaf (2,3,9,12,16)) (.leaf (2,1,1,1,17))) (.node 36746 (.leaf (1,3,4,1,17)) (.node 36779 (.leaf (2,3,7,1,17)) (.leaf (2,4,9,1,17))))) (.node 36866 (.node 36844 (.leaf (2,4,2,2,17)) (.node 36845 (.leaf (1,1,3,2,17)) (.leaf (2,1,3,2,17)))) (.node 36911 (.leaf (2,3,4,2,17)) (.node 36950 (.leaf (2,3,7,2,17)) (.leaf (2,1,10,2,17)))))) (.node 38021 (.node 37391 (.node 37285 (.leaf (2,1,4,4,17)) (.node 37385 (.leaf (1,3,10,4,17)) (.leaf (2,1,6,5,17)))) (.node 37640 (.leaf (2,3,6,5,17)) (.node 37811 (.leaf (2,1,1,7,17)) (.leaf (2,3,1,8,17))))) (.node 38270 (.node 38096 (.leaf (2,3,4,9,17)) (.node 38165 (.leaf (2,3,9,9,17)) (.leaf (2,1,3,10,17)))) (.node 38279 (.leaf (2,1,10,10,17)) (.node 38306 (.leaf (2,4,10,10,17)) (.leaf (2,3,1,11,17))))))) (.node 39430 (.node 39175 (.node 38539 (.node 38488 (.leaf (1,1,7,11,17)) (.node 38510 (.leaf (1,4,2,12,17)) (.leaf (2,1,4,12,17)))) (.node 38555 (.leaf (1,1,6,12,17)) (.node 38891 (.leaf (2,1,7,12,17)) (.leaf (2,3,7,1,18))))) (.node 39295 (.node 39199 (.leaf (1,3,4,3,18)) (.node 39250 (.leaf (1,1,6,3,18)) (.leaf (1,3,9,3,18)))) (.node 39320 (.leaf (1,3,1,4,18)) (.node 39340 (.leaf (2,1,3,4,18)) (.leaf (1,3,4,4,18)))))) (.node 40243 (.node 40160 (.node 39529 (.leaf (1,3,10,4,18)) (.node 39784 (.leaf (1,1,6,5,18)) (.leaf (1,1,1,7,18)))) (.node 40189 (.leaf (2,1,4,9,18)) (.node 40211 (.leaf (1,1,6,9,18)) (.leaf (2,3,7,9,18))))) (.node 40363 (.node 40249 (.leaf (1,4,9,9,18)) (.node 40288 (.leaf (1,1,10,9,18)) (.leaf (1,4,1,10,18)))) (.node 40408 (.leaf (1,4,6,10,18)) (.node 40480 (.leaf (1,4,9,10,18)) (.leaf (1,3,3,11,18)))))))))))

set_option maxRecDepth 100000 in
private def t44 : Tree :=
  (.node 22796 (.node 14315 (.node 7709 (.node 4184 (.node 2921 (.node 2474 (.leaf (2,4,1,1,1)) (.node 2699 (.leaf (2,4,10,1,1)) (.leaf (2,4,3,3,1)))) (.node 3614 (.node 3044 (.leaf (2,3,7,4,1)) (.leaf (2,4,4,5,1))) (.node 3776 (.leaf (2,4,9,8,1)) (.leaf (2,3,9,9,1))))) (.node 4916 (.node 4754 (.leaf (2,4,3,12,1)) (.node 4769 (.leaf (2,4,8,2,2)) (.leaf (2,4,9,2,2)))) (.node 6989 (.node 5630 (.leaf (2,3,8,3,2)) (.leaf (2,1,1,8,2))) (.node 7094 (.leaf (2,4,3,3,3)) (.leaf (2,4,10,3,3)))))) (.node 11441 (.node 8534 (.node 8114 (.leaf (2,4,7,7,3)) (.node 8399 (.leaf (2,4,1,10,3)) (.leaf (2,4,9,11,3)))) (.node 8795 (.node 8765 (.leaf (2,4,7,12,3)) (.leaf (2,1,1,1,4))) (.node 11006 (.leaf (2,1,3,1,4)) (.leaf (2,3,7,1,5))))) (.node 13361 (.node 11684 (.node 11654 (.leaf (2,3,3,4,5)) (.leaf (2,4,6,5,5))) (.node 13310 (.leaf (2,4,8,5,5)) (.leaf (2,1,7,2,6)))) (.node 13484 (.node 13394 (.leaf (2,3,10,2,6)) (.leaf (2,4,1,3,6))) (.node 13715 (.leaf (2,4,7,3,6)) (.leaf (2,1,1,5,6))))))) (.node 17639 (.node 15770 (.node 14849 (.node 14594 (.leaf (2,1,8,8,6)) (.node 14744 (.leaf (2,4,4,10,6)) (.leaf (2,4,3,11,6)))) (.node 15374 (.node 14954 (.leaf (2,4,10,11,6)) (.leaf (2,4,6,12,6))) (.node 15740 (.leaf (2,4,1,2,7)) (.leaf (2,1,4,4,7))))) (.node 16394 (.node 16289 (.node 16199 (.leaf (2,1,6,4,7)) (.leaf (2,4,1,7,7))) (.node 16334 (.leaf (2,4,7,7,7)) (.leaf (2,4,10,7,7)))) (.node 17069 (.node 16799 (.leaf (2,4,3,8,7)) (.leaf (2,4,8,10,7))) (.node 17609 (.leaf (2,4,4,12,7)) (.leaf (2,4,7,2,8)))))) (.node 21755 (.node 17954 (.node 17819 (.leaf (2,4,9,2,8)) (.node 17849 (.leaf (2,4,10,3,8)) (.leaf (2,4,1,4,8)))) (.node 18635 (.node 18554 (.leaf (2,4,8,4,8)) (.leaf (2,4,4,8,8))) (.node 18644 (.leaf (2,1,10,8,8)) (.leaf (2,4,10,8,8))))) (.node 22301 (.node 21971 (.node 21806 (.leaf (2,1,9,1,10)) (.leaf (2,3,1,2,10))) (.node 22136 (.leaf (2,3,1,3,10)) (.leaf (2,3,1,4,10)))) (.node 22679 (.node 22631 (.leaf (2,3,1,5,10)) (.leaf (2,3,1,7,10))) (.node 22754 (.leaf (2,4,4,7,10)) (.leaf (2,4,9,7,10)))))))) (.node 30599 (.node 26594 (.node 25934 (.node 25115 (.node 22961 (.leaf (2,3,1,8,10)) (.node 23291 (.leaf (2,3,1,9,10)) (.leaf (2,3,1,11,10)))) (.node 25454 (.node 25190 (.leaf (2,1,2,9,11)) (.leaf (2,1,7,9,11))) (.node 25514 (.leaf (2,4,2,11,11)) (.leaf (2,4,6,11,11))))) (.node 26390 (.node 25964 (.leaf (2,4,1,1,12)) (.node 26375 (.leaf (2,4,3,1,12)) (.leaf (2,1,9,3,12)))) (.node 26459 (.node 26444 (.leaf (2,1,10,3,12)) (.leaf (2,4,2,4,12))) (.node 26561 (.leaf (2,4,3,4,12)) (.leaf (2,3,10,4,12)))))) (.node 28646 (.node 27206 (.node 26729 (.leaf (2,4,1,5,12)) (.node 27050 (.leaf (2,4,10,5,12)) (.leaf (2,1,10,7,12)))) (.node 27854 (.node 27674 (.leaf (2,3,9,8,12)) (.leaf (2,4,7,11,12))) (.node 28214 (.leaf (2,4,8,12,12)) (.leaf (2,4,10,1,13))))) (.node 29354 (.node 29099 (.node 28781 (.leaf (2,3,6,4,13)) (.leaf (2,3,4,5,13))) (.node 29114 (.leaf (2,4,3,7,13)) (.leaf (2,4,4,7,13)))) (.node 29699 (.node 29654 (.leaf (2,4,9,8,13)) (.leaf (2,4,7,10,13))) (.node 29756 (.leaf (2,4,10,10,13)) (.leaf (2,3,3,11,13))))))) (.node 34814 (.node 33440 (.node 31019 (.node 30644 (.leaf (2,4,4,3,14)) (.node 30800 (.leaf (2,4,7,3,14)) (.leaf (2,1,7,4,14)))) (.node 32669 (.node 32579 (.leaf (2,4,10,5,14)) (.leaf (2,4,4,2,15))) (.node 33059 (.leaf (2,4,10,2,15)) (.leaf (2,4,3,5,15))))) (.node 33890 (.node 33599 (.node 33524 (.leaf (2,1,7,7,15)) (.leaf (2,4,1,8,15))) (.node 33650 (.leaf (2,4,6,8,15)) (.leaf (2,1,10,8,15)))) (.node 34544 (.node 34304 (.leaf (2,1,4,10,15)) (.leaf (2,4,9,12,15))) (.node 34604 (.leaf (2,4,3,1,16)) (.leaf (2,4,7,1,16)))))) (.node 37274 (.node 35921 (.node 35045 (.leaf (2,4,10,2,16)) (.node 35534 (.leaf (2,1,4,4,16)) (.leaf (2,4,3,7,16)))) (.node 36989 (.node 35939 (.leaf (2,3,7,9,16)) (.leaf (2,4,8,9,16))) (.node 37175 (.leaf (2,4,1,3,17)) (.leaf (2,1,3,4,17))))) (.node 38834 (.node 37784 (.node 37286 (.leaf (2,4,9,4,17)) (.leaf (2,3,10,4,17))) (.node 38009 (.leaf (2,4,10,7,17)) (.leaf (2,4,3,9,17)))) (.node 39416 (.node 39224 (.leaf (2,4,3,1,18)) (.leaf (2,4,7,3,18))) (.node 39995 (.leaf (2,3,9,4,18)) (.leaf (2,1,4,8,18)))))))))

set_option maxRecDepth 100000 in
private def t45 : Tree :=
  (.node 21719 (.node 12569 (.node 8114 (.node 5885 (.node 4829 (.leaf (2,4,1,2,1)) (.node 5735 (.leaf (2,4,2,3,2)) (.leaf (2,1,8,8,2)))) (.node 7319 (.leaf (2,1,7,9,2)) (.node 7780 (.leaf (2,4,3,5,3)) (.leaf (1,3,1,8,3))))) (.node 9830 (.node 8279 (.leaf (2,4,1,10,3)) (.node 8320 (.leaf (2,4,1,11,3)) (.leaf (1,3,4,11,3)))) (.node 10429 (.leaf (2,1,6,7,4)) (.node 10519 (.leaf (1,1,2,11,4)) (.leaf (1,1,8,11,4)))))) (.node 16724 (.node 16189 (.node 13394 (.leaf (2,4,1,11,5)) (.node 14944 (.leaf (2,4,1,3,6)) (.leaf (1,1,6,12,6)))) (.node 16234 (.leaf (1,1,1,7,7)) (.node 16394 (.leaf (1,1,4,7,7)) (.leaf (2,4,3,8,7))))) (.node 18014 (.node 16850 (.leaf (2,4,3,10,7)) (.node 16855 (.leaf (2,1,1,11,7)) (.leaf (1,3,1,11,7)))) (.node 18055 (.leaf (2,4,1,5,8)) (.node 19135 (.leaf (1,3,4,5,8)) (.leaf (1,3,10,11,8))))))) (.node 32954 (.node 27709 (.node 22394 (.node 22010 (.leaf (2,4,6,1,10)) (.node 22259 (.leaf (2,1,4,3,10)) (.leaf (2,4,9,4,10)))) (.node 23290 (.leaf (2,4,7,5,10)) (.node 26540 (.leaf (1,3,1,11,10)) (.leaf (2,1,9,4,12))))) (.node 31289 (.node 29698 (.leaf (1,1,10,11,12)) (.node 30419 (.leaf (1,4,10,10,13)) (.leaf (2,4,3,2,14)))) (.node 31424 (.leaf (2,4,6,7,14)) (.node 32899 (.leaf (2,4,4,8,14)) (.leaf (1,1,4,4,15)))))) (.node 34978 (.node 34513 (.node 33530 (.leaf (2,4,7,4,15)) (.node 33614 (.leaf (2,1,2,8,15)) (.leaf (2,4,7,8,15)))) (.node 34888 (.leaf (1,4,1,1,16)) (.node 34949 (.leaf (1,4,4,3,16)) (.leaf (2,4,8,3,16))))) (.node 36779 (.node 35504 (.leaf (1,4,10,3,16)) (.node 36089 (.leaf (2,4,1,7,16)) (.leaf (2,4,7,10,16)))) (.node 38804 (.node 38339 (.leaf (2,4,9,1,17)) (.leaf (2,4,3,11,17))) (.node 40750 (.leaf (2,4,1,1,18)) (.leaf (1,3,10,12,18))))))))

set_option maxRecDepth 100000 in
private def t46 : Tree :=
  (.node 23786 (.node 11600 (.node 9125 (.node 6671 (.leaf (2,1,7,12,2)) (.leaf (2,3,4,1,3))) (.node 11570 (.leaf (2,1,3,3,4)) (.leaf (2,1,1,5,5)))) (.node 14924 (.node 13649 (.leaf (2,1,3,5,5)) (.leaf (2,4,7,4,6))) (.node 17024 (.leaf (2,4,4,12,6)) (.leaf (2,4,1,12,7))))) (.node 33854 (.node 27119 (.node 25526 (.leaf (2,3,1,1,11)) (.leaf (2,3,7,11,11))) (.node 27839 (.leaf (2,4,3,8,12)) (.leaf (2,4,7,12,12)))) (.node 37190 (.node 34214 (.leaf (2,4,1,10,15)) (.leaf (2,4,3,12,15))) (.node 37250 (.leaf (2,1,4,4,17)) (.leaf (2,1,8,4,17))))))

set_option maxRecDepth 100000 in
private def t47 : Tree :=
  (.node 25949 (.node 13580 (.node 11084 (.node 4529 (.node 3065 (.leaf (1,3,10,4,1)) (.node 3823 (.leaf (2,1,6,5,1)) (.leaf (1,4,1,10,1)))) (.node 7690 (.node 4694 (.leaf (2,4,4,1,2)) (.leaf (2,4,4,2,2))) (.node 8279 (.leaf (1,3,6,7,3)) (.leaf (2,4,1,11,3))))) (.node 13055 (.node 11369 (.leaf (2,4,1,2,5)) (.node 11699 (.leaf (2,4,9,3,5)) (.leaf (2,4,9,5,5)))) (.node 13414 (.node 13108 (.leaf (2,1,1,1,6)) (.leaf (1,4,4,1,6))) (.node 13489 (.leaf (1,1,3,3,6)) (.leaf (1,1,8,3,6)))))) (.node 17954 (.node 15374 (.node 14504 (.leaf (2,1,3,4,6)) (.node 14594 (.leaf (2,4,9,9,6)) (.leaf (2,4,4,10,6)))) (.node 17444 (.node 16724 (.leaf (2,4,1,2,7)) (.leaf (2,4,3,10,7))) (.node 17710 (.leaf (2,4,7,1,8)) (.leaf (1,3,3,3,8))))) (.node 22975 (.node 18574 (.leaf (2,4,8,4,8)) (.node 22724 (.leaf (1,1,6,8,8)) (.leaf (2,4,7,7,10)))) (.node 24479 (.node 23549 (.leaf (1,3,2,9,10)) (.leaf (2,4,7,12,10))) (.node 25544 (.leaf (2,4,3,5,11)) (.leaf (2,4,8,11,11))))))) (.node 34859 (.node 31468 (.node 27674 (.node 26474 (.leaf (2,4,2,1,12)) (.node 27365 (.leaf (2,4,4,4,12)) (.leaf (2,1,9,9,12)))) (.node 30584 (.node 29354 (.leaf (2,4,7,11,12)) (.leaf (2,4,9,8,13))) (.node 30715 (.leaf (2,4,3,3,14)) (.leaf (1,3,1,4,14))))) (.node 32069 (.node 31483 (.leaf (1,4,7,8,14)) (.node 31669 (.leaf (1,4,8,8,14)) (.leaf (1,1,10,9,14)))) (.node 33614 (.node 33059 (.leaf (2,4,3,12,14)) (.leaf (2,4,3,5,15))) (.node 34514 (.leaf (2,4,7,8,15)) (.leaf (2,4,1,1,16)))))) (.node 37435 (.node 36734 (.node 35990 (.leaf (2,4,2,3,16)) (.node 36329 (.leaf (2,1,1,10,16)) (.leaf (2,4,1,12,16)))) (.node 37105 (.node 36775 (.leaf (2,4,6,1,17)) (.leaf (1,3,9,1,17))) (.node 37270 (.leaf (1,3,9,3,17)) (.leaf (1,3,9,4,17))))) (.node 38095 (.node 37930 (.node 37765 (.leaf (1,3,9,5,17)) (.leaf (1,3,9,7,17))) (.node 38054 (.leaf (1,3,9,8,17)) (.leaf (2,4,6,9,17)))) (.node 39493 (.node 38260 (.leaf (1,3,9,9,17)) (.leaf (1,3,9,10,17))) (.node 39545 (.leaf (1,4,3,5,18)) (.leaf (2,1,7,5,18))))))))

set_option maxRecDepth 100000 in
private def t48 : Tree :=
  (.node 21770 (.node 11270 (.node 6311 (.node 4034 (.node 3104 (.node 2570 (.node 2441 (.leaf (2,3,6,1,1)) (.node 2450 (.leaf (2,3,8,1,1)) (.leaf (2,1,9,1,1)))) (.node 2696 (.node 2684 (.leaf (2,1,6,2,1)) (.leaf (2,4,2,3,1))) (.node 2945 (.leaf (2,3,3,3,1)) (.leaf (2,1,9,4,1))))) (.node 3614 (.node 3530 (.node 3416 (.leaf (2,4,8,5,1)) (.leaf (2,3,7,7,1))) (.node 3566 (.leaf (2,1,4,8,1)) (.leaf (2,3,6,8,1)))) (.node 3850 (.node 3755 (.leaf (2,4,9,8,1)) (.leaf (2,1,8,9,1))) (.node 3935 (.leaf (1,3,3,10,1)) (.leaf (2,1,9,10,1)))))) (.node 5240 (.node 4640 (.node 4565 (.leaf (2,4,4,11,1)) (.node 4600 (.leaf (2,1,7,1,2)) (.leaf (1,3,9,1,2)))) (.node 4754 (.node 4721 (.leaf (2,1,1,2,2)) (.leaf (2,3,6,2,2))) (.node 4946 (.leaf (2,4,8,2,2)) (.leaf (2,3,10,3,2))))) (.node 5720 (.node 5486 (.node 5279 (.leaf (2,1,8,5,2)) (.leaf (2,4,10,5,2))) (.node 5570 (.leaf (2,3,2,7,2)) (.leaf (2,1,8,7,2)))) (.node 5996 (.node 5975 (.leaf (2,1,7,8,2)) (.leaf (2,1,2,10,2))) (.node 6260 (.leaf (2,3,3,10,2)) (.leaf (2,1,10,11,2))))))) (.node 8570 (.node 7241 (.node 6905 (.node 6395 (.leaf (2,3,2,12,2)) (.node 6425 (.leaf (2,1,8,12,2)) (.leaf (2,1,10,12,2)))) (.node 7025 (.node 6959 (.leaf (2,1,9,2,3)) (.leaf (2,4,1,3,3))) (.node 7040 (.leaf (2,1,6,3,3)) (.leaf (2,1,7,3,3))))) (.node 8150 (.node 7655 (.node 7330 (.leaf (2,3,9,4,3)) (.leaf (1,3,4,5,3))) (.node 8051 (.leaf (2,1,4,7,3)) (.leaf (2,3,8,9,3)))) (.node 8360 (.node 8354 (.leaf (2,1,4,10,3)) (.leaf (2,4,6,11,3))) (.node 8405 (.leaf (2,1,7,11,3)) (.leaf (2,1,10,11,3)))))) (.node 9761 (.node 9386 (.node 8945 (.leaf (2,1,10,12,3)) (.node 9065 (.leaf (2,1,2,2,4)) (.leaf (2,1,10,2,4)))) (.node 9460 (.node 9455 (.leaf (2,3,9,4,4)) (.leaf (2,1,3,5,4))) (.node 9566 (.leaf (1,3,3,5,4)) (.leaf (2,3,10,5,4))))) (.node 10580 (.node 9970 (.node 9850 (.leaf (2,3,1,7,4)) (.leaf (1,3,7,7,4))) (.node 10505 (.leaf (1,3,4,8,4)) (.leaf (2,1,7,11,4)))) (.node 11000 (.node 10585 (.leaf (2,1,1,12,4)) (.leaf (1,3,1,12,4))) (.node 11156 (.leaf (2,1,7,1,5)) (.leaf (2,3,6,2,5)))))))) (.node 15223 (.node 12866 (.node 12536 (.node 12020 (.node 11456 (.leaf (2,1,3,3,5)) (.node 11495 (.leaf (2,3,4,4,5)) (.leaf (2,1,7,4,5)))) (.node 12200 (.node 12085 (.leaf (2,1,9,7,5)) (.leaf (1,3,2,8,5))) (.node 12425 (.leaf (2,1,10,8,5)) (.leaf (2,1,3,10,5))))) (.node 12635 (.node 12575 (.node 12566 (.leaf (2,3,10,10,5)) (.leaf (2,3,1,11,5))) (.node 12590 (.leaf (2,1,2,11,5)) (.leaf (2,1,3,11,5)))) (.node 12731 (.node 12704 (.leaf (2,1,6,11,5)) (.leaf (2,4,10,11,5))) (.node 12806 (.leaf (2,3,1,12,5)) (.leaf (2,3,6,12,5)))))) (.node 13555 (.node 13241 (.node 13090 (.leaf (2,3,10,12,5)) (.node 13100 (.leaf (1,3,3,1,6)) (.leaf (2,1,4,1,6)))) (.node 13430 (.node 13349 (.leaf (2,3,2,2,6)) (.leaf (2,4,9,2,6))) (.node 13460 (.leaf (2,1,4,3,6)) (.leaf (2,1,6,3,6))))) (.node 14540 (.node 14345 (.node 14336 (.leaf (1,3,1,4,6)) (.leaf (2,3,9,8,6))) (.node 14479 (.leaf (2,1,10,8,6)) (.leaf (1,1,8,9,6)))) (.node 14891 (.node 14750 (.leaf (2,1,1,10,6)) (.leaf (2,1,4,11,6))) (.node 14906 (.leaf (2,3,2,12,6)) (.leaf (2,3,3,12,6))))))) (.node 17156 (.node 16229 (.node 15329 (.node 15239 (.leaf (1,4,2,1,7)) (.node 15245 (.leaf (2,4,3,1,7)) (.leaf (2,1,4,1,7)))) (.node 15491 (.node 15415 (.leaf (2,4,9,1,7)) (.leaf (1,3,4,2,7))) (.node 15635 (.leaf (2,3,9,2,7)) (.leaf (2,1,8,3,7))))) (.node 16625 (.node 16445 (.node 16241 (.leaf (2,4,3,7,7)) (.leaf (2,3,4,7,7))) (.node 16481 (.leaf (2,1,7,8,7)) (.leaf (2,3,9,8,7)))) (.node 16736 (.node 16730 (.leaf (2,1,8,9,7)) (.leaf (2,1,4,10,7))) (.node 16826 (.leaf (2,3,4,10,7)) (.leaf (2,3,10,10,7)))))) (.node 18476 (.node 17600 (.node 17474 (.leaf (2,3,10,12,7)) (.node 17561 (.leaf (2,4,9,1,8)) (.leaf (2,3,4,2,8)))) (.node 17935 (.node 17720 (.leaf (2,1,7,2,8)) (.leaf (2,1,4,3,8))) (.node 17960 (.leaf (1,3,7,4,8)) (.leaf (2,1,9,4,8))))) (.node 19079 (.node 18875 (.node 18596 (.leaf (2,3,10,7,8)) (.leaf (2,3,7,8,8))) (.node 18965 (.leaf (2,1,4,10,8)) (.leaf (2,1,10,10,8)))) (.node 19160 (.node 19115 (.leaf (2,4,6,11,8)) (.leaf (2,1,9,11,8))) (.node 19174 (.leaf (2,1,1,12,8)) (.leaf (1,1,2,12,8))))))))) (.node 31706 (.node 26021 (.node 23285 (.node 22730 (.node 21944 (.node 21874 (.leaf (2,1,10,1,10)) (.node 21905 (.leaf (1,1,6,2,10)) (.leaf (2,1,8,2,10)))) (.node 22271 (.node 22040 (.leaf (2,4,10,2,10)) (.leaf (2,1,6,3,10))) (.node 22715 (.leaf (2,3,10,4,10)) (.leaf (2,1,7,7,10))))) (.node 22895 (.node 22835 (.node 22754 (.leaf (2,1,8,7,10)) (.leaf (2,4,9,7,10))) (.node 22841 (.leaf (2,1,4,8,10)) (.leaf (2,3,4,8,10)))) (.node 23210 (.node 23050 (.leaf (2,1,8,8,10)) (.leaf (1,3,7,9,10))) (.node 23216 (.leaf (2,1,7,10,10)) (.leaf (2,3,7,10,10)))))) (.node 24200 (.node 23531 (.node 23396 (.leaf (2,1,1,11,10)) (.node 23525 (.leaf (2,3,8,11,10)) (.leaf (2,1,6,12,10)))) (.node 23831 (.node 23560 (.leaf (2,3,6,12,10)) (.leaf (1,3,8,12,10))) (.node 24080 (.leaf (2,3,4,1,11)) (.leaf (2,1,10,2,11))))) (.node 25286 (.node 24980 (.node 24470 (.leaf (2,1,7,3,11)) (.leaf (2,1,3,5,11))) (.node 25031 (.leaf (2,1,4,8,11)) (.leaf (2,3,7,8,11)))) (.node 25445 (.node 25409 (.leaf (2,3,2,10,11)) (.leaf (2,4,10,10,11))) (.node 25955 (.leaf (2,1,2,11,11)) (.leaf (2,1,3,1,12))))))) (.node 28850 (.node 27455 (.node 26969 (.node 26224 (.leaf (2,3,7,1,12)) (.node 26276 (.leaf (1,1,10,2,12)) (.leaf (2,3,2,3,12)))) (.node 27041 (.node 26990 (.leaf (2,4,4,7,12)) (.leaf (2,1,6,7,12))) (.node 27425 (.leaf (2,3,9,7,12)) (.leaf (2,1,2,10,12))))) (.node 28196 (.node 27740 (.node 27551 (.leaf (2,1,4,10,12)) (.leaf (2,3,10,10,12))) (.node 27815 (.leaf (2,1,1,12,12)) (.leaf (2,1,6,12,12)))) (.node 28535 (.node 28526 (.leaf (2,3,9,1,13)) (.leaf (2,3,9,3,13))) (.node 28844 (.leaf (2,1,10,3,13)) (.leaf (2,4,8,5,13)))))) (.node 30995 (.node 29186 (.node 29081 (.leaf (2,1,9,5,13)) (.node 29150 (.leaf (2,3,2,7,13)) (.leaf (2,1,7,7,13)))) (.node 29585 (.node 29261 (.leaf (2,3,9,7,13)) (.leaf (2,3,3,8,13))) (.node 30599 (.leaf (2,1,3,10,13)) (.leaf (2,4,4,3,14))))) (.node 31405 (.node 31300 (.node 31009 (.leaf (2,1,9,5,14)) (.leaf (1,1,10,5,14))) (.node 31349 (.leaf (1,3,7,7,14)) (.leaf (2,4,10,7,14)))) (.node 31505 (.node 31496 (.leaf (1,3,3,8,14)) (.leaf (2,3,9,8,14))) (.node 31640 (.leaf (2,1,10,8,14)) (.leaf (2,1,8,9,14)))))))) (.node 36658 (.node 33439 (.node 32570 (.node 31915 (.node 31790 (.leaf (2,3,1,10,14)) (.node 31895 (.leaf (2,1,7,10,14)) (.leaf (2,1,3,11,14)))) (.node 32435 (.node 32135 (.leaf (1,3,4,11,14)) (.leaf (2,1,8,12,14))) (.node 32501 (.leaf (2,1,6,1,15)) (.leaf (2,3,10,1,15))))) (.node 32795 (.node 32735 (.node 32624 (.leaf (2,1,4,2,15)) (.leaf (2,4,7,2,15))) (.node 32789 (.leaf (2,1,4,3,15)) (.leaf (2,4,7,3,15)))) (.node 32906 (.node 32804 (.leaf (2,1,8,3,15)) (.leaf (2,4,8,3,15))) (.node 33431 (.leaf (2,3,4,4,15)) (.leaf (2,3,6,7,15)))))) (.node 34604 (.node 33775 (.node 33493 (.leaf (1,1,7,7,15)) (.node 33695 (.leaf (1,4,10,7,15)) (.leaf (2,1,2,9,15)))) (.node 34145 (.node 33965 (.leaf (1,3,7,9,15)) (.leaf (2,1,9,10,15))) (.node 34586 (.leaf (2,1,10,11,15)) (.leaf (2,3,6,1,16))))) (.node 35756 (.node 35306 (.node 34979 (.leaf (2,4,7,1,16)) (.leaf (2,4,10,3,16))) (.node 35576 (.leaf (2,3,10,5,16)) (.leaf (2,3,6,7,16)))) (.node 36035 (.node 35996 (.leaf (2,3,7,8,16)) (.leaf (2,3,1,10,16))) (.node 36356 (.leaf (2,1,4,10,16)) (.leaf (2,3,3,12,16))))))) (.node 38465 (.node 37766 (.node 36865 (.node 36794 (.leaf (1,4,1,1,17)) (.node 36845 (.leaf (2,4,10,1,17)) (.leaf (2,1,3,2,17)))) (.node 37085 (.node 36950 (.leaf (1,3,4,2,17)) (.leaf (2,1,10,2,17))) (.node 37094 (.leaf (2,1,8,3,17)) (.leaf (2,4,8,3,17))))) (.node 38165 (.node 37946 (.node 37931 (.leaf (2,3,9,7,17)) (.leaf (2,3,9,8,17))) (.node 38081 (.leaf (2,3,10,8,17)) (.leaf (2,3,8,9,17)))) (.node 38246 (.node 38185 (.leaf (2,1,3,10,17)) (.leaf (1,3,4,10,17))) (.node 38353 (.leaf (2,3,8,10,17)) (.leaf (1,4,4,11,17)))))) (.node 39890 (.node 39290 (.node 39041 (.node 38810 (.leaf (2,1,1,12,17)) (.leaf (2,1,2,1,18))) (.node 39043 (.leaf (2,3,6,2,18)) (.leaf (1,4,6,2,18)))) (.node 39490 (.node 39295 (.leaf (2,1,1,4,18)) (.leaf (1,3,1,4,18))) (.node 39815 (.leaf (1,3,3,5,18)) (.leaf (2,1,3,7,18))))) (.node 40475 (.node 40295 (.node 40151 (.leaf (2,1,8,7,18)) (.leaf (2,3,3,9,18))) (.node 40376 (.leaf (2,1,2,10,18)) (.leaf (2,3,7,10,18)))) (.node 40705 (.node 40655 (.leaf (2,1,3,11,18)) (.leaf (2,1,4,12,18))) (.node 40736 (.leaf (1,3,7,12,18)) (.leaf (2,3,9,12,18))))))))))

set_option maxRecDepth 100000 in
private def t49 : Tree :=
  (.node 38315 (.node 30926 (.node 15494 (.node 7664 (.leaf (2,4,7,3,1)) (.leaf (2,4,4,7,3))) (.node 27515 (.leaf (2,4,9,2,7)) (.leaf (2,1,8,10,12)))) (.node 34760 (.node 33134 (.leaf (2,3,4,5,14)) (.leaf (2,4,8,5,15))) (.node 36011 (.leaf (2,1,7,2,16)) (.leaf (2,3,2,10,16))))) (.node 39269 (.node 38939 (.node 38375 (.leaf (2,1,2,11,17)) (.leaf (2,1,6,11,17))) (.node 39104 (.leaf (2,4,10,1,18)) (.leaf (2,4,10,2,18)))) (.node 39929 (.node 39599 (.leaf (2,4,10,3,18)) (.leaf (2,4,10,5,18))) (.node 40424 (.leaf (2,4,10,7,18)) (.node 40589 (.leaf (2,4,10,10,18)) (.leaf (2,4,10,11,18)))))))

set_option maxRecDepth 100000 in
private def t50 : Tree :=
  (.node 33469 (.node 16609 (.node 12095 (.leaf (2,3,10,1,4)) (.leaf (2,1,3,8,5))) (.node 24371 (.leaf (1,1,7,9,7)) (.node 31406 (.leaf (2,3,7,4,11)) (.leaf (2,3,3,8,14))))) (.node 35990 (.node 35734 (.leaf (1,1,9,7,15)) (.leaf (1,1,6,8,16))) (.node 39065 (.leaf (2,1,1,10,16)) (.node 39536 (.leaf (2,1,8,2,18)) (.leaf (2,3,6,5,18))))))

set_option maxRecDepth 100000 in
private def t51 : Tree :=
  (.node 17804 (.node 8309 (.node 3589 (.node 2999 (.node 2744 (.leaf (1,1,10,1,1)) (.leaf (2,4,6,3,1))) (.node 3134 (.leaf (2,4,1,5,1)) (.node 3404 (.leaf (2,4,10,5,1)) (.leaf (2,4,6,7,1))))) (.node 6959 (.node 4754 (.leaf (1,1,8,8,1)) (.node 6800 (.leaf (2,4,8,2,2)) (.leaf (2,1,2,2,3)))) (.node 7634 (.leaf (2,4,1,3,3)) (.node 7894 (.leaf (2,4,2,7,3)) (.leaf (1,1,9,8,3)))))) (.node 13499 (.node 11654 (.node 8414 (.leaf (2,4,3,11,3)) (.node 11450 (.leaf (2,4,10,11,3)) (.leaf (2,1,4,4,5)))) (.node 13229 (.leaf (2,4,6,5,5)) (.node 13394 (.leaf (2,4,1,2,6)) (.leaf (2,4,1,3,6))))) (.node 16229 (.node 14519 (.leaf (2,4,8,3,6)) (.node 15209 (.leaf (2,4,10,9,6)) (.leaf (2,4,1,1,7)))) (.node 16784 (.leaf (2,4,3,7,7)) (.node 16829 (.leaf (2,4,7,10,7)) (.leaf (2,4,10,10,7))))))) (.node 29099 (.node 24779 (.node 19303 (.node 19169 (.leaf (2,4,9,3,8)) (.leaf (2,4,1,12,8))) (.node 22754 (.leaf (1,4,10,12,8)) (.node 24215 (.leaf (2,4,9,7,10)) (.leaf (2,1,8,3,11))))) (.node 26564 (.node 26054 (.leaf (2,4,1,7,11)) (.node 26549 (.leaf (2,4,9,1,12)) (.leaf (2,4,9,4,12)))) (.node 26639 (.leaf (2,4,10,4,12)) (.node 28124 (.leaf (2,4,4,5,12)) (.leaf (2,4,4,1,13)))))) (.node 33659 (.node 32729 (.node 30599 (.leaf (2,4,3,7,13)) (.node 32624 (.leaf (2,4,4,3,14)) (.leaf (2,4,7,2,15)))) (.node 32930 (.leaf (2,4,3,3,15)) (.node 33569 (.leaf (2,1,6,4,15)) (.leaf (2,4,4,8,15))))) (.node 38894 (.node 34604 (.leaf (2,4,10,8,15)) (.node 37754 (.leaf (2,4,7,1,16)) (.leaf (2,4,8,7,17)))) (.node 39179 (.leaf (2,4,7,1,18)) (.node 39914 (.leaf (2,4,4,3,18)) (.leaf (2,4,9,7,18))))))))

set_option maxRecDepth 100000 in
private def t52 : Tree :=
  (.node 24284 (.node 14549 (.node 6995 (.node 4739 (.node 2909 (.leaf (2,4,6,3,1)) (.leaf (2,4,6,4,1))) (.node 6959 (.leaf (2,4,7,2,2)) (.leaf (2,4,1,3,3)))) (.node 10325 (.node 7964 (.leaf (2,1,4,3,3)) (.leaf (2,4,2,9,3))) (.node 11624 (.leaf (2,1,6,10,4)) (.node 11945 (.leaf (2,4,4,5,5)) (.leaf (2,1,4,7,5)))))) (.node 16229 (.node 14834 (.node 14629 (.leaf (2,4,1,10,6)) (.leaf (1,1,7,10,6))) (.node 14969 (.leaf (2,4,9,11,6)) (.leaf (2,4,7,12,6)))) (.node 22664 (.node 19289 (.leaf (2,4,3,7,7)) (.leaf (2,4,9,12,8))) (.node 23054 (.leaf (2,4,3,7,10)) (.node 24119 (.leaf (2,4,7,9,10)) (.leaf (2,4,1,3,11))))))) (.node 30749 (.node 29264 (.node 26639 (.node 25559 (.leaf (2,4,1,4,11)) (.leaf (2,4,9,11,11))) (.node 27779 (.leaf (2,4,4,5,12)) (.leaf (2,4,3,12,12)))) (.node 29939 (.node 29669 (.leaf (2,4,3,8,13)) (.leaf (2,4,8,10,13))) (.node 30544 (.leaf (2,4,4,12,13)) (.node 30554 (.leaf (1,1,1,3,14)) (.leaf (2,4,1,3,14)))))) (.node 35669 (.node 32728 (.node 32624 (.leaf (2,4,3,4,14)) (.leaf (2,4,7,2,15))) (.node 34184 (.leaf (1,4,3,3,15)) (.leaf (2,4,1,12,15)))) (.node 38579 (.node 36103 (.leaf (2,4,1,8,16)) (.leaf (1,4,8,10,16))) (.node 38924 (.leaf (2,4,8,12,17)) (.node 39343 (.leaf (2,4,9,1,18)) (.leaf (1,4,4,4,18))))))))

set_option maxRecDepth 100000 in
private def t53 : Tree :=
  (.node 25645 (.node 14060 (.node 10355 (.leaf (1,3,3,2,3)) (.leaf (2,1,8,10,4))) (.node 18670 (.leaf (2,1,2,7,6)) (.leaf (1,3,1,9,8)))) (.node 29585 (.node 26020 (.leaf (1,3,4,12,11)) (.leaf (1,3,7,1,12))) (.node 36935 (.leaf (2,1,3,10,13)) (.leaf (2,1,9,2,17)))))

set_option maxRecDepth 100000 in
private def t54 : Tree :=
  (.node 26989 (.node 14999 (.node 9401 (.node 5735 (.node 4529 (.node 3134 (.node 2525 (.leaf (1,1,9,1,1)) (.node 2669 (.leaf (2,1,3,2,1)) (.leaf (2,4,1,3,1)))) (.node 4001 (.node 3584 (.leaf (2,4,10,5,1)) (.leaf (2,4,7,8,1))) (.node 4289 (.leaf (2,3,2,11,1)) (.leaf (2,4,10,12,1))))) (.node 4736 (.node 4646 (.leaf (2,4,4,1,2)) (.node 4730 (.leaf (2,3,1,2,2)) (.leaf (2,1,7,2,2)))) (.node 5500 (.node 4784 (.leaf (2,3,7,2,2)) (.leaf (2,4,10,2,2))) (.node 5585 (.leaf (1,3,3,7,2)) (.leaf (2,1,9,7,2)))))) (.node 7376 (.node 6209 (.node 5795 (.leaf (2,1,8,8,2)) (.node 6094 (.leaf (2,1,1,9,2)) (.leaf (1,1,10,10,2)))) (.node 6365 (.node 6290 (.leaf (2,4,6,11,2)) (.leaf (2,1,1,12,2))) (.node 6694 (.leaf (2,1,6,12,2)) (.leaf (1,1,6,1,3))))) (.node 8414 (.node 7649 (.leaf (2,3,7,5,3)) (.node 8389 (.leaf (2,4,3,7,3)) (.leaf (1,1,9,11,3)))) (.node 8579 (.node 8444 (.leaf (2,4,10,11,3)) (.leaf (2,4,1,12,3))) (.node 8936 (.leaf (2,4,10,12,3)) (.leaf (2,3,1,2,4))))))) (.node 12746 (.node 11576 (.node 10721 (.node 10121 (.leaf (2,3,10,4,4)) (.node 10391 (.leaf (2,3,3,9,4)) (.leaf (2,3,10,10,4)))) (.node 11249 (.node 10955 (.leaf (2,3,10,12,4)) (.leaf (2,1,4,1,5))) (.node 11369 (.leaf (2,4,1,3,5)) (.leaf (2,4,9,3,5))))) (.node 11714 (.node 11621 (.leaf (2,3,1,5,5)) (.node 11690 (.leaf (2,3,4,5,5)) (.leaf (2,1,9,5,5)))) (.node 12110 (.node 11975 (.leaf (2,4,10,5,5)) (.leaf (2,1,6,7,5))) (.node 12169 (.leaf (2,1,4,8,5)) (.leaf (1,1,8,8,5)))))) (.node 14215 (.node 13805 (.node 13646 (.leaf (2,3,2,12,5)) (.node 13684 (.leaf (2,3,7,4,6)) (.leaf (1,1,10,4,6)))) (.node 13856 (.node 13811 (.leaf (2,1,7,5,6)) (.leaf (2,3,7,5,6))) (.node 14186 (.leaf (2,3,10,5,6)) (.leaf (2,3,10,7,6))))) (.node 14654 (.node 14351 (.leaf (1,3,1,8,6)) (.node 14479 (.leaf (2,3,10,8,6)) (.leaf (1,1,8,9,6)))) (.node 14900 (.node 14714 (.leaf (2,4,8,10,6)) (.leaf (2,4,1,11,6))) (.node 14909 (.leaf (2,1,3,12,6)) (.leaf (2,4,3,12,6)))))))) (.node 21854 (.node 17449 (.node 16759 (.node 15464 (.node 15014 (.leaf (2,4,9,12,6)) (.node 15299 (.leaf (2,4,10,12,6)) (.leaf (2,4,7,1,7)))) (.node 16355 (.node 15860 (.leaf (2,4,7,2,7)) (.leaf (2,1,1,5,7))) (.node 16361 (.leaf (2,1,1,8,7)) (.leaf (2,3,1,8,7))))) (.node 17054 (.node 16895 (.leaf (1,1,6,10,7)) (.node 16969 (.leaf (2,1,4,11,7)) (.leaf (1,1,9,11,7)))) (.node 17159 (.node 17060 (.leaf (2,4,3,12,7)) (.leaf (2,1,4,12,7))) (.node 17384 (.leaf (2,4,10,12,7)) (.leaf (2,4,3,1,8)))))) (.node 17879 (.node 17774 (.node 17480 (.leaf (1,1,8,1,8)) (.node 17756 (.leaf (2,1,10,1,8)) (.leaf (2,3,6,3,8)))) (.node 17861 (.node 17800 (.leaf (2,4,7,3,8)) (.leaf (1,3,9,3,8))) (.node 17864 (.leaf (2,3,2,4,8)) (.leaf (2,4,2,4,8))))) (.node 18599 (.node 17945 (.leaf (2,4,3,4,8)) (.node 18005 (.leaf (2,1,8,4,8)) (.leaf (2,1,1,5,8)))) (.node 19099 (.node 18860 (.leaf (2,4,7,8,8)) (.leaf (2,1,3,10,8))) (.node 19304 (.leaf (1,1,8,11,8)) (.leaf (2,4,10,12,8))))))) (.node 25070 (.node 23336 (.node 22409 (.node 22016 (.leaf (2,4,4,2,10)) (.node 22265 (.leaf (2,3,4,3,10)) (.leaf (2,1,10,4,10)))) (.node 22769 (.node 22655 (.leaf (2,4,8,5,10)) (.leaf (2,1,3,7,10))) (.node 22895 (.leaf (2,4,10,7,10)) (.leaf (2,1,8,8,10))))) (.node 23785 (.node 23465 (.leaf (2,3,4,11,10)) (.node 23594 (.leaf (2,1,2,12,10)) (.leaf (2,4,10,12,10)))) (.node 24275 (.node 24236 (.leaf (1,3,1,1,11)) (.leaf (2,3,9,3,11))) (.node 24401 (.leaf (2,1,1,4,11)) (.leaf (2,3,9,4,11)))))) (.node 26120 (.node 25574 (.node 25541 (.leaf (2,1,10,8,11)) (.node 25565 (.leaf (2,3,8,11,11)) (.leaf (2,1,10,11,11)))) (.node 25949 (.node 25730 (.leaf (2,4,10,11,11)) (.leaf (2,1,10,12,11))) (.node 25961 (.leaf (2,4,2,1,12)) (.leaf (2,3,3,1,12))))) (.node 26390 (.node 26194 (.node 26126 (.leaf (2,1,3,2,12)) (.leaf (2,3,3,2,12))) (.node 26225 (.leaf (1,1,8,2,12)) (.leaf (2,1,10,2,12)))) (.node 26554 (.node 26426 (.leaf (2,1,10,3,12)) (.leaf (2,3,1,4,12))) (.node 26636 (.leaf (1,1,10,4,12)) (.leaf (2,3,4,5,12))))))))) (.node 34010 (.node 30341 (.node 28195 (.node 27545 (.node 27131 (.node 27080 (.leaf (1,1,6,7,12)) (.node 27110 (.leaf (2,1,1,8,12)) (.leaf (2,1,3,8,12)))) (.node 27446 (.node 27386 (.leaf (2,3,4,8,12)) (.leaf (2,3,10,9,12))) (.node 27529 (.leaf (2,3,3,10,12)) (.leaf (1,1,9,10,12))))) (.node 27794 (.node 27704 (.leaf (2,1,10,10,12)) (.node 27749 (.leaf (2,4,9,11,12)) (.leaf (2,4,1,12,12)))) (.node 28109 (.node 27884 (.leaf (2,4,4,12,12)) (.leaf (2,4,10,12,12))) (.node 28175 (.leaf (2,4,3,1,13)) (.leaf (2,1,8,1,13)))))) (.node 29564 (.node 28864 (.node 28415 (.leaf (1,3,9,1,13)) (.node 28705 (.leaf (2,1,2,3,13)) (.leaf (1,3,10,4,13)))) (.node 29300 (.node 29234 (.leaf (1,1,10,5,13)) (.leaf (2,4,1,8,13))) (.node 29309 (.leaf (2,1,6,8,13)) (.leaf (2,4,6,8,13))))) (.node 29981 (.node 29594 (.leaf (2,4,1,10,13)) (.node 29771 (.leaf (2,4,3,10,13)) (.leaf (2,3,4,11,13)))) (.node 30305 (.node 30029 (.leaf (2,3,7,12,13)) (.leaf (2,4,10,12,13))) (.node 30319 (.leaf (2,1,7,1,14)) (.leaf (1,1,8,1,14))))))) (.node 31865 (.node 30884 (.node 30641 (.node 30425 (.leaf (2,3,9,1,14)) (.node 30509 (.leaf (2,1,4,2,14)) (.leaf (2,4,9,2,14)))) (.node 30791 (.node 30689 (.leaf (2,3,7,3,14)) (.leaf (2,4,10,3,14))) (.node 30836 (.leaf (2,3,6,4,14)) (.leaf (2,3,9,4,14))))) (.node 30989 (.node 30949 (.leaf (2,4,1,5,14)) (.node 30965 (.leaf (1,1,6,5,14)) (.leaf (2,1,7,5,14)))) (.node 31301 (.node 31016 (.leaf (2,4,8,5,14)) (.leaf (2,3,10,5,14))) (.node 31304 (.leaf (2,3,7,7,14)) (.leaf (2,4,7,7,14)))))) (.node 33074 (.node 32615 (.node 31874 (.leaf (2,1,1,11,14)) (.node 32174 (.leaf (2,4,1,11,14)) (.leaf (2,4,10,12,14)))) (.node 32891 (.node 32809 (.leaf (2,1,7,2,15)) (.leaf (1,1,9,3,15))) (.node 32990 (.leaf (2,3,3,4,15)) (.leaf (2,1,10,4,15))))) (.node 33875 (.node 33350 (.leaf (2,4,4,5,15)) (.node 33484 (.leaf (2,1,1,7,15)) (.leaf (1,1,10,7,15)))) (.node 33935 (.node 33919 (.leaf (2,1,3,10,15)) (.leaf (1,1,6,10,15))) (.node 33971 (.leaf (2,1,7,10,15)) (.leaf (2,3,9,10,15)))))))) (.node 36659 (.node 34865 (.node 34535 (.node 34274 (.node 34046 (.leaf (2,1,1,11,15)) (.node 34055 (.leaf (2,3,3,11,15)) (.leaf (2,1,4,11,15)))) (.node 34319 (.node 34301 (.leaf (2,4,7,12,15)) (.leaf (2,3,9,12,15))) (.node 34525 (.leaf (2,4,10,12,15)) (.leaf (1,3,2,1,16))))) (.node 34781 (.node 34649 (.leaf (2,1,3,1,16)) (.node 34766 (.leaf (2,4,10,1,16)) (.leaf (2,3,7,2,16)))) (.node 34799 (.node 34789 (.leaf (2,3,8,2,16)) (.leaf (1,1,9,2,16))) (.node 34805 (.leaf (2,4,9,2,16)) (.leaf (2,1,10,2,16)))))) (.node 35696 (.node 35141 (.node 34874 (.leaf (2,1,3,3,16)) (.node 34886 (.leaf (2,4,3,3,16)) (.leaf (2,3,4,3,16)))) (.node 35549 (.node 35501 (.leaf (2,3,10,4,16)) (.leaf (2,3,1,7,16))) (.node 35584 (.leaf (2,4,4,7,16)) (.leaf (1,1,7,7,16))))) (.node 36011 (.node 35705 (.leaf (2,3,3,8,16)) (.node 35765 (.leaf (2,1,4,8,16)) (.leaf (2,1,8,8,16)))) (.node 36401 (.node 36296 (.leaf (2,3,2,10,16)) (.leaf (2,3,10,11,16))) (.node 36464 (.leaf (2,3,6,12,16)) (.leaf (2,4,10,12,16))))))) (.node 38051 (.node 37310 (.node 37024 (.node 36740 (.leaf (2,4,1,1,17)) (.node 36986 (.leaf (2,1,7,1,17)) (.leaf (2,3,1,3,17)))) (.node 37121 (.node 37079 (.leaf (1,1,4,3,17)) (.leaf (2,4,7,3,17))) (.node 37199 (.leaf (2,3,10,3,17)) (.leaf (2,4,4,4,17))))) (.node 37694 (.node 37445 (.leaf (2,1,1,5,17)) (.node 37670 (.leaf (2,1,10,5,17)) (.leaf (2,1,3,7,17)))) (.node 37901 (.node 37760 (.leaf (2,4,4,7,17)) (.leaf (2,1,9,7,17))) (.node 37940 (.leaf (2,3,7,8,17)) (.leaf (2,1,10,8,17)))))) (.node 38801 (.node 38336 (.node 38069 (.leaf (2,3,6,9,17)) (.node 38135 (.leaf (2,4,7,9,17)) (.leaf (2,1,1,10,17)))) (.node 38570 (.node 38375 (.leaf (2,3,3,11,17)) (.leaf (2,1,6,11,17))) (.node 38609 (.leaf (2,1,8,12,17)) (.leaf (2,4,10,12,17))))) (.node 40070 (.node 39866 (.node 39230 (.leaf (2,3,1,1,18)) (.leaf (2,1,8,3,18))) (.node 40001 (.leaf (2,3,6,7,18)) (.leaf (2,3,4,8,18)))) (.node 40451 (.node 40370 (.leaf (2,1,9,8,18)) (.leaf (2,1,7,10,18))) (.node 40655 (.leaf (2,3,1,11,18)) (.leaf (2,1,4,12,18))))))))))

set_option maxRecDepth 100000 in
private def t55 : Tree :=
  (.node 23504 (.node 11125 (.node 5564 (.node 4124 (.node 4094 (.leaf (2,4,7,11,1)) (.leaf (2,4,8,11,1))) (.node 5234 (.leaf (2,4,10,11,1)) (.leaf (2,4,7,5,2)))) (.node 8159 (.node 6419 (.leaf (2,4,7,7,2)) (.leaf (2,4,9,12,2))) (.node 10438 (.leaf (2,4,4,10,3)) (.node 11083 (.leaf (1,4,2,11,4)) (.leaf (1,4,1,2,5)))))) (.node 16484 (.node 12614 (.node 11129 (.leaf (1,3,4,2,5)) (.leaf (2,4,4,2,5))) (.node 12839 (.leaf (2,4,4,11,5)) (.node 14165 (.leaf (2,4,8,12,5)) (.leaf (2,1,9,7,6))))) (.node 21895 (.node 21839 (.leaf (2,4,9,8,7)) (.leaf (2,4,3,2,10))) (.node 21970 (.leaf (1,3,7,2,10)) (.node 22004 (.leaf (1,3,1,3,10)) (.leaf (2,4,3,3,10))))))) (.node 32969 (.node 27329 (.node 25394 (.node 24569 (.leaf (2,4,4,12,10)) (.leaf (2,4,9,5,11))) (.node 25679 (.leaf (2,4,9,10,11)) (.leaf (2,4,6,12,11)))) (.node 30224 (.node 28805 (.leaf (2,4,6,9,12)) (.leaf (2,1,6,5,13))) (.node 31214 (.leaf (2,4,1,1,14)) (.node 32129 (.leaf (2,4,1,7,14)) (.leaf (2,4,7,12,14)))))) (.node 38849 (.node 36824 (.node 36359 (.leaf (2,4,8,4,15)) (.leaf (2,4,3,12,16))) (.node 37933 (.leaf (2,4,1,2,17)) (.node 38474 (.leaf (1,4,9,8,17)) (.leaf (2,4,1,12,17))))) (.node 39254 (.node 39044 (.leaf (2,4,4,1,18)) (.leaf (2,4,6,2,18))) (.node 39479 (.leaf (2,4,9,3,18)) (.node 39899 (.leaf (2,4,2,5,18)) (.leaf (2,4,8,7,18))))))))

set_option maxRecDepth 100000 in
private def t56 : Tree :=
  (.node 19303 (.node 12044 (.node 8128 (.node 4949 (.leaf (2,4,7,2,1)) (.leaf (2,4,10,3,2))) (.node 9569 (.leaf (1,4,2,10,3)) (.leaf (2,4,10,5,4)))) (.node 16655 (.node 14950 (.leaf (2,4,10,7,5)) (.leaf (1,3,6,12,6))) (.node 16990 (.leaf (2,1,10,9,7)) (.leaf (1,3,10,11,7))))) (.node 27133 (.node 22829 (.node 21779 (.leaf (1,4,10,12,8)) (.leaf (2,4,10,1,10))) (.node 24089 (.leaf (2,4,3,8,10)) (.leaf (2,4,10,2,11)))) (.node 31709 (.node 28175 (.leaf (1,4,4,8,12)) (.leaf (2,1,8,1,13))) (.node 36779 (.leaf (2,4,1,10,14)) (.node 39245 (.leaf (2,4,9,1,17)) (.leaf (2,1,9,3,18)))))))

set_option maxRecDepth 100000 in
private def t57 : Tree :=
  (.node 17953 (.node 11425 (.node 7780 (.node 6649 (.node 4969 (.leaf (1,3,7,7,1)) (.leaf (1,1,1,4,2))) (.node 7330 (.leaf (1,1,3,1,3)) (.leaf (1,3,4,5,3)))) (.node 8770 (.node 8245 (.leaf (1,3,1,8,3)) (.leaf (1,3,10,10,3))) (.node 9265 (.leaf (1,3,1,1,4)) (.node 11290 (.leaf (1,3,1,4,4)) (.leaf (1,3,4,3,5)))))) (.node 13570 (.node 12493 (.node 12238 (.leaf (1,3,2,4,5)) (.leaf (1,4,1,9,5))) (.node 13243 (.leaf (1,4,7,10,5)) (.leaf (1,4,2,2,6)))) (.node 14539 (.node 14230 (.leaf (1,3,2,4,6)) (.leaf (1,3,2,8,6))) (.node 14593 (.leaf (1,1,1,10,6)) (.node 16609 (.leaf (1,4,4,10,6)) (.leaf (1,1,7,9,7))))))) (.node 25135 (.node 21649 (.node 18835 (.node 18055 (.leaf (1,4,8,4,8)) (.leaf (1,3,4,5,8))) (.node 19300 (.leaf (1,3,1,10,8)) (.leaf (1,3,10,12,8)))) (.node 22795 (.node 22180 (.leaf (1,1,2,1,10)) (.leaf (1,3,4,4,10))) (.node 24379 (.leaf (1,3,1,8,10)) (.node 24775 (.leaf (1,1,8,4,11)) (.leaf (1,3,1,7,11)))))) (.node 36340 (.node 31780 (.node 27220 (.leaf (1,3,3,9,11)) (.leaf (1,3,10,8,12))) (.node 32974 (.leaf (1,3,6,10,14)) (.leaf (1,1,9,4,15)))) (.node 39805 (.node 39460 (.leaf (1,3,2,12,16)) (.leaf (1,3,1,5,18))) (.node 40165 (.leaf (1,3,2,7,18)) (.node 40750 (.leaf (1,3,4,9,18)) (.leaf (1,3,10,12,18))))))))

set_option maxRecDepth 100000 in
private def t58 : Tree :=
  (.node 26519 (.node 16694 (.node 13259 (.node 6629 (.leaf (2,4,7,10,2)) (.node 12119 (.leaf (2,4,1,1,3)) (.leaf (2,4,4,8,5)))) (.node 14429 (.node 13649 (.leaf (2,4,3,2,6)) (.leaf (2,4,7,4,6))) (.node 15569 (.leaf (2,4,4,9,6)) (.leaf (2,4,3,3,7))))) (.node 18710 (.node 17399 (.leaf (2,4,1,10,7)) (.node 17675 (.leaf (2,4,4,1,8)) (.leaf (2,1,1,3,8)))) (.node 23324 (.node 19049 (.leaf (2,1,4,9,8)) (.leaf (2,4,4,11,8))) (.node 26144 (.leaf (2,4,3,11,10)) (.leaf (2,4,4,2,12)))))) (.node 30884 (.node 28700 (.node 26924 (.leaf (2,4,7,4,12)) (.node 27119 (.leaf (2,4,1,7,12)) (.leaf (2,4,3,8,12)))) (.node 30269 (.node 28829 (.leaf (2,1,10,4,13)) (.leaf (2,4,7,5,13))) (.node 30560 (.leaf (2,4,4,1,14)) (.leaf (2,1,2,3,14))))) (.node 33554 (.node 32435 (.leaf (2,4,1,5,14)) (.node 33449 (.leaf (2,1,6,1,15)) (.leaf (2,4,7,7,15)))) (.node 35609 (.node 33854 (.leaf (2,4,3,8,15)) (.leaf (2,4,1,10,15))) (.node 37109 (.leaf (2,4,8,7,16)) (.leaf (2,4,9,3,17)))))))

set_option maxRecDepth 100000 in
private def t59 : Tree :=
  (.node 23125 (.node 13460 (.node 5215 (.node 5140 (.leaf (2,3,6,7,1)) (.leaf (1,3,1,5,2))) (.node 7295 (.leaf (1,3,6,5,2)) (.node 7990 (.leaf (2,1,2,5,3)) (.leaf (1,3,4,9,3))))) (.node 16804 (.node 14291 (.leaf (2,1,6,3,6)) (.node 16400 (.leaf (2,3,6,8,6)) (.leaf (2,1,4,8,7)))) (.node 16963 (.leaf (1,1,9,10,7)) (.node 18475 (.leaf (1,4,8,11,7)) (.leaf (1,3,10,7,8)))))) (.node 32981 (.node 27515 (.node 27461 (.leaf (1,3,1,10,10)) (.leaf (2,3,4,10,12))) (.node 27604 (.leaf (2,1,8,10,12)) (.node 31226 (.leaf (1,1,3,11,12)) (.leaf (2,3,2,7,14))))) (.node 34910 (.node 34100 (.leaf (2,3,9,4,15)) (.node 34181 (.leaf (2,1,7,11,15)) (.leaf (2,3,1,12,15)))) (.node 35833 (.leaf (2,1,6,3,16)) (.node 35953 (.leaf (1,4,1,9,16)) (.leaf (1,4,9,9,16)))))))

set_option maxRecDepth 100000 in
private def t60 : Tree :=
  (.node 17396 (.node 9859 (.leaf (2,1,1,8,3)) (.node 15731 (.leaf (1,1,8,7,4)) (.leaf (2,3,3,4,7)))) (.node 27671 (.node 24244 (.leaf (2,3,4,1,8)) (.leaf (1,1,10,3,11))) (.node 33050 (.leaf (2,3,7,11,12)) (.leaf (2,1,3,5,15)))))

set_option maxRecDepth 100000 in
private def t61 : Tree :=
  (.node 16199 (.node 12035 (.leaf (2,1,6,12,2)) (.node 14759 (.leaf (2,1,10,7,5)) (.leaf (2,4,4,11,6)))) (.node 29684 (.node 26684 (.leaf (2,4,1,7,7)) (.leaf (2,4,7,5,12))) (.node 32564 (.leaf (2,4,9,10,13)) (.leaf (2,4,3,2,15)))))

set_option maxRecDepth 100000 in
private def t62 : Tree :=
  (.node 27529 (.node 16648 (.leaf (1,4,8,3,7)) (.node 26944 (.leaf (1,4,9,9,7)) (.leaf (1,1,3,7,12)))) (.node 32728 (.leaf (1,1,9,10,12)) (.node 35569 (.leaf (1,4,3,3,15)) (.leaf (1,1,6,7,16)))))

set_option maxRecDepth 100000 in
private def t63 : Tree :=
  (.node 10496 (.node 5600 (.leaf (2,1,6,5,2)) (.leaf (2,1,10,7,2))) (.node 11216 (.leaf (2,3,6,11,4)) (.node 24545 (.leaf (2,3,10,2,5)) (.leaf (2,1,8,5,11)))))

set_option maxRecDepth 100000 in
private def t64 : Tree :=
  (.node 9958 (.node 6268 (.leaf (1,1,6,3,1)) (.leaf (1,4,10,11,2))) (.node 18028 (.leaf (1,4,3,8,4)) (.leaf (1,4,2,5,8))))

set_option maxRecDepth 100000 in
private def t65 : Tree :=
  (.node 30344 (.node 22079 (.leaf (2,4,6,7,2)) (.leaf (2,4,8,3,10))) (.node 40279 (.leaf (2,4,9,1,14)) (.node 40399 (.leaf (1,1,1,10,18)) (.leaf (1,1,9,10,18)))))

set_option maxRecDepth 100000 in
private def t66 : Tree :=
  (.node 27206 (.node 8186 (.leaf (2,1,8,11,1)) (.node 19256 (.leaf (2,3,6,10,3)) (.leaf (2,3,7,12,8)))) (.node 29915 (.leaf (2,3,9,8,12)) (.node 33890 (.leaf (2,1,3,12,13)) (.leaf (2,1,4,10,15)))))

set_option maxRecDepth 100000 in
private def t67 : Tree :=
  (.node 14180 (.leaf (2,1,1,7,6)) (.node 28271 (.leaf (2,1,10,7,6)) (.leaf (2,3,3,2,13))))

set_option maxRecDepth 100000 in
private def t68 : Tree :=
  (.node 6928 (.leaf (2,1,3,2,3)) (.node 29564 (.leaf (1,4,10,2,3)) (.leaf (2,4,1,10,13))))

set_option maxRecDepth 100000 in
private def t69 : Tree :=
  (.node 22226 (.node 12205 (.node 8240 (.node 4475 (.node 3860 (.leaf (2,3,3,10,1)) (.leaf (2,1,4,10,1))) (.node 5765 (.leaf (2,1,1,1,2)) (.node 7901 (.leaf (2,1,10,8,2)) (.leaf (2,3,9,8,3))))) (.node 11210 (.node 9296 (.leaf (2,1,10,10,3)) (.leaf (2,3,3,4,4))) (.node 11546 (.leaf (2,1,10,2,5)) (.node 12170 (.leaf (2,3,10,4,5)) (.leaf (2,1,8,8,5)))))) (.node 15649 (.node 13556 (.node 12560 (.leaf (1,3,10,8,5)) (.leaf (2,1,1,11,5))) (.node 13690 (.leaf (2,3,1,4,6)) (.node 14255 (.leaf (1,3,10,4,6)) (.leaf (2,1,4,8,6))))) (.node 16430 (.node 16295 (.leaf (1,1,9,3,7)) (.leaf (2,1,8,7,7))) (.node 16496 (.leaf (2,1,6,8,7)) (.node 19205 (.leaf (2,3,10,8,7)) (.leaf (2,1,4,12,8))))))) (.node 31379 (.node 24935 (.node 24356 (.node 22955 (.leaf (2,3,7,4,10)) (.leaf (2,1,1,9,10))) (.node 24440 (.leaf (2,3,6,4,11)) (.node 24581 (.leaf (2,1,1,5,11)) (.leaf (2,3,10,5,11))))) (.node 27575 (.node 27356 (.leaf (2,1,1,8,11)) (.leaf (2,3,8,9,12))) (.node 28691 (.leaf (2,1,1,11,12)) (.node 30761 (.leaf (2,3,9,4,13)) (.leaf (2,3,4,4,14)))))) (.node 35750 (.node 32606 (.node 31400 (.leaf (2,4,1,8,14)) (.leaf (2,1,3,8,14))) (.node 32876 (.leaf (2,3,6,2,15)) (.node 32975 (.leaf (2,3,2,4,15)) (.leaf (2,1,9,4,15))))) (.node 39155 (.node 38591 (.leaf (2,1,7,8,16)) (.leaf (2,3,9,12,17))) (.node 39595 (.leaf (2,1,3,3,18)) (.node 39881 (.leaf (1,3,10,5,18)) (.leaf (2,3,7,7,18))))))))

set_option maxRecDepth 100000 in
private def t70 : Tree :=
  (.leaf (2,1,3,9,7))

set_option maxRecDepth 100000 in
private def t71 : Tree :=
  (.node 29410 (.leaf (1,3,4,1,7)) (.node 35140 (.leaf (1,3,2,9,13)) (.leaf (1,3,10,4,16))))

set_option maxRecDepth 100000 in
private def t72 : Tree :=
  (.node 10949 (.leaf (2,4,4,7,4)) (.node 24209 (.leaf (2,4,3,1,5)) (.leaf (2,4,7,3,11))))

set_option maxRecDepth 100000 in
private def t73 : Tree :=
  (.node 29924 (.node 15569 (.node 14879 (.leaf (2,4,1,1,3)) (.leaf (2,4,1,12,6))) (.node 19259 (.leaf (2,4,3,3,7)) (.node 23534 (.leaf (2,4,7,12,8)) (.leaf (2,4,6,12,10))))) (.node 33449 (.node 32144 (.leaf (2,4,3,12,13)) (.leaf (2,4,8,12,14))) (.node 36449 (.leaf (2,4,7,7,15)) (.node 38519 (.leaf (2,4,9,12,16)) (.leaf (2,4,4,12,17))))))

set_option maxRecDepth 100000 in
private def t74 : Tree :=
  (.node 34640 (.node 17609 (.leaf (2,4,1,3,6)) (.node 29099 (.leaf (2,4,7,2,8)) (.leaf (2,4,3,7,13)))) (.node 36284 (.leaf (2,1,10,1,16)) (.node 37364 (.leaf (2,4,9,11,16)) (.leaf (2,4,4,5,17)))))

set_option maxRecDepth 100000 in
private def t75 : Tree :=
  (.node 39290 (.leaf (1,3,10,3,13)) (.leaf (2,1,1,4,18)))

set_option maxRecDepth 100000 in
private def t76 : Tree :=
  (.node 17450 (.node 10001 (.node 5015 (.node 2429 (.leaf (2,4,3,1,1)) (.node 2989 (.leaf (2,4,7,1,1)) (.leaf (1,1,1,5,1)))) (.node 7049 (.node 7004 (.leaf (2,1,4,4,2)) (.leaf (2,4,4,3,3))) (.node 8269 (.leaf (2,4,7,3,3)) (.leaf (1,1,1,11,3))))) (.node 14789 (.node 13796 (.node 12356 (.leaf (2,3,6,8,4)) (.leaf (2,3,9,9,5))) (.node 14645 (.leaf (2,3,6,5,6)) (.leaf (2,1,8,10,6)))) (.node 16319 (.node 16244 (.leaf (2,4,6,11,6)) (.leaf (2,4,4,7,7))) (.node 16684 (.leaf (2,4,9,7,7)) (.leaf (1,1,1,10,7)))))) (.node 29579 (.node 26195 (.node 24230 (.node 23321 (.leaf (2,1,8,1,8)) (.leaf (2,3,3,11,10))) (.node 25370 (.leaf (2,1,9,3,11)) (.leaf (2,1,8,10,11)))) (.node 26699 (.node 26669 (.leaf (2,1,8,2,12)) (.leaf (2,4,6,5,12))) (.node 28166 (.leaf (2,4,8,5,12)) (.leaf (2,3,7,1,13))))) (.node 32639 (.node 31895 (.node 30875 (.leaf (2,4,2,10,13)) (.leaf (2,1,1,5,14))) (.node 32080 (.leaf (2,1,3,11,14)) (.leaf (1,3,4,12,14)))) (.node 33514 (.node 32654 (.leaf (2,4,8,2,15)) (.leaf (2,4,9,2,15))) (.node 37061 (.leaf (1,1,1,8,15)) (.leaf (2,3,6,3,17)))))))

set_option maxRecDepth 100000 in
private def t77 : Tree :=
  (.node 21718 (.node 14249 (.leaf (2,1,4,9,2)) (.leaf (2,4,3,8,6))) (.node 27419 (.leaf (1,4,6,1,10)) (.node 28664 (.leaf (2,4,1,10,12)) (.leaf (2,4,7,4,13)))))

set_option maxRecDepth 100000 in
private def t78 : Tree :=
  (.node 36815 (.leaf (1,4,9,4,16)) (.leaf (2,1,1,2,17)))

set_option maxRecDepth 100000 in
private def t79 : Tree :=
  (.node 12634 (.node 7405 (.leaf (1,3,9,7,1)) (.node 9220 (.leaf (1,3,9,5,3)) (.leaf (1,3,9,3,4)))) (.node 19285 (.leaf (1,1,6,11,5)) (.node 22915 (.leaf (1,3,9,12,8)) (.leaf (1,3,9,8,10)))))

set_option maxRecDepth 100000 in
private def t80 : Tree :=
  (.node 16829 (.node 8414 (.leaf (2,4,10,5,1)) (.leaf (2,4,10,11,3))) (.node 33659 (.leaf (2,4,10,10,7)) (.leaf (2,4,10,8,15))))

set_option maxRecDepth 100000 in
private def t81 : Tree :=
  (.node 33926 (.leaf (2,1,8,11,7)) (.node 40609 (.leaf (2,3,6,10,15)) (.leaf (1,1,1,12,18))))

set_option maxRecDepth 100000 in
private def t82 : Tree :=
  (.leaf (1,4,1,1,5))

set_option maxRecDepth 100000 in
private def t83 : Tree :=
  (.leaf (2,3,1,1,10))

set_option maxRecDepth 100000 in
private def t84 : Tree :=
  (.leaf (1,3,9,11,17))

set_option maxRecDepth 100000 in
private def t85 : Tree :=
  (.leaf (2,4,10,12,18))

set_option maxRecDepth 100000 in
private def tree (r : ℕ) : Tree :=
  if r < 359687424377961714750891763743933975334959200103759485840227631801 then
    if r < 92746004826161811 then
      if r < 165768537521 then
        if r < 12169 then
          if r < 283 then
            if r < 43 then
              if r < 3 then
                .nil
              else
                .nil
            else
              if r < 129 then
                t0
              else
                .nil
          else
            if r < 849 then
              if r < 659 then
                t1
              else
                t2
            else
              if r < 1977 then
                .nil
              else
                t3
        else
          if r < 186497 then
            if r < 36507 then
              if r < 28337 then
                t4
              else
                t5
            else
              if r < 85011 then
                .nil
              else
                t6
          else
            if r < 8019371 then
              if r < 559491 then
                t7
              else
                t8
            else
              if r < 24058113 then
                t9
              else
                t10
      else
        if r < 762394321774681 then
          if r < 46912496118443 then
            if r < 7128047113403 then
              if r < 497305612563 then
                t11
              else
                t12
            else
              if r < 21384141340209 then
                t13
              else
                t14
          else
            if r < 140737488355329 then
              if r < 109241466226339 then
                t15
              else
                t16
            else
              if r < 327724398679017 then
                t17
              else
                .nil
        else
          if r < 6051711999279147 then
            if r < 2287182965324043 then
              if r < 2017237333093049 then
                t18
              else
                t19
            else
              if r < 4697383047732577 then
                .nil
              else
                t20
          else
            if r < 30915334942053937 then
              if r < 14092149143197731 then
                .nil
              else
                .nil
            else
              if r < 32782955836311283 then
                t21
              else
                t22
    else
      if r < 126380991734903554656305801 then
        if r < 9277576501676093089 then
          if r < 647272779186704169 then
            if r < 215757593062234723 then
              if r < 98348867508933849 then
                .nil
              else
                .nil
            else
              if r < 502417858049514779 then
                t23
              else
                t24
          else
            if r < 1507253574148544337 then
              if r < 1329359402508319291 then
                .nil
              else
                t25
            else
              if r < 3988078207524957873 then
                t26
              else
                .nil
        else
          if r < 142184253828012682457 then
            if r < 27832729505028279267 then
              if r < 21603967896129135497 then
                t27
              else
                t28
            else
              if r < 64811903688387406491 then
                .nil
              else
                t29
          else
            if r < 6113922914604545345651 then
              if r < 426552761484038047371 then
                t30
              else
                .nil
            else
              if r < 18341768743813636036953 then
                t31
              else
                .nil
      else
        if r < 1537930288422041356612585292369 then
          if r < 35765820660977705967734541683 then
            if r < 5434382644600852850221149443 then
              if r < 379142975204710663968917403 then
                t32
              else
                t33
            else
              if r < 16303147933802558550663448329 then
                t34
              else
                t35
          else
            if r < 107297461982933117903203625049 then
              if r < 83285073553301442518505522859 then
                t36
              else
                t37
            else
              if r < 249855220659904327555516568577 then
                t38
              else
                .nil
        else
          if r < 23569675815584308232737062969097 then
            if r < 4613790865266124069837755877107 then
              if r < 3581258162791962028295737482937 then
                t39
              else
                t40
            else
              if r < 10743774488375886084887212448811 then
                .nil
              else
                .nil
          else
            if r < 1013496060070125254007693707671171 then
              if r < 70709027446752924698211188907291 then
                t41
              else
                .nil
            else
              if r < 3040488180210375762023081123013513 then
                t42
              else
                .nil
  else
    if r < 33359571597268148626155465271024108851824660639819302057609020030117390144955351611 then
      if r < 59624858303829996597184700506396186626459872705404201421665442393385041305321 then
        if r < 4377036267255416106803601872999932545851118506062649183189730051386369 then
          if r < 101791541098963165274502369139533315019793453629363934492784419799683 then
            if r < 15466559248252353734288345840989160939403245604461657891129788167443 then
              if r < 1079062273133885144252675291231801926004877600311278457520682895403 then
                t43
              else
                t44
            else
              if r < 46399677744757061202865037522967482818209736813384973673389364502329 then
                t45
              else
                t46
          else
            if r < 305374623296889495823507107418599945059380360888091803478353259399049 then
              if r < 237034012665076770020837672307252489745738112868377501168710009356859 then
                t47
              else
                t48
            else
              if r < 711102037995230310062513016921757469237214338605132503506130028070577 then
                t49
              else
                .nil
        else
          if r < 67080625584216725915897061262952454598043885941750832830744932647991097 then
            if r < 13131108801766248320410805618999797637553355518187947549569190154159107 then
              if r < 10192462544598301110896019909211857059066738853340232550254530402344937 then
                t50
              else
                t51
            else
              if r < 30577387633794903332688059727635571177200216560020697650763591207034811 then
                .nil
              else
                .nil
          else
            if r < 2884466900121319214383573634306955547715887095495285811722032103863617171 then
              if r < 201241876752650177747691183788857363794131657825252498492234797943973291 then
                t52
              else
                .nil
            else
              if r < 8653400700363957643150720902920866643147661286485857435166096311590851513 then
                t53
              else
                .nil
      else
        if r < 274223649959517982486045569508984543423241482872270370850049962082554784152230481 then
          if r < 16873834899983889037003270243310120815288143975629389002331320197327966689405843 then
            if r < 2563868907064689853678942121775036024937774526332380661131614022915556776128803 then
              if r < 178874574911489989791554101519188559879379618116212604264996327180155123915963 then
                t54
              else
                .nil
            else
              if r < 7691606721194069561036826365325108074813323578997141983394842068746670328386409 then
                t55
              else
                .nil
          else
            if r < 50621504699951667111009810729930362445864431926888167006993960591983900068217529 then
              if r < 39292781622223967757544717633715086986837056112861368736877526537240742220206539 then
                t56
              else
                t57
            else
              if r < 117878344866671903272634152901145260960511168338584106210632579611722226660619617 then
                .nil
              else
                t58
        else
          if r < 2176724702097921685773421861387005585172170572856191181300740305455307702933353747 then
            if r < 822670949878553947458136708526953630269724448616811112550149886247664352456691443 then
              if r < 725574900699307228591140620462335195057390190952063727100246768485102567644451249 then
                t59
              else
                t60
            else
              if r < 1689589609755630613574422858249748740433993412853038855685733641101351915468881177 then
                t61
              else
                t62
          else
            if r < 11119857199089382875385155090341369617274886879939767352536340010039130048318450537 then
              if r < 5068768829266891840723268574749246221301980238559116567057200923304055746406643531 then
                .nil
              else
                t63
            else
              if r < 11791616948259273246899959488886335367199383763507625946552148369549855718545910683 then
                t64
              else
                t65
    else
      if r < 45457653407459926810812265848065917833064659536955629820713091804206610036277074665488377601 then
        if r < 3337027596357374328872688535354832908917425605072658142874257988582609168348492723289 then
          if r < 232815878815630767130652688513127877366332018958557544851692417808089011745243678369 then
            if r < 77605292938543589043550896171042625788777339652852514950564139269363003915081226123 then
              if r < 35374850844777819740699878466659006101598151290522877839656445108649567155637732049 then
                t66
              else
                t67
            else
              if r < 180713385323322350458304030306420814115916137212826174390182925012403602756319886979 then
                t68
              else
                t69
          else
            if r < 542140155969967051374912090919262442347748411638478523170548775037210808268959660937 then
              if r < 478153859560843463641561668884678893542820135837409996159062620431682592077693373091 then
                t70
              else
                t71
            else
              if r < 1434461578682530390924685006654036680628460407512229988477187861295047776233080119273 then
                .nil
              else
                t72
        else
          if r < 51141888046500225179700040576717090394804266831229807352421767778510219580038528015057 then
            if r < 10011082789072122986618065606064498726752276815217974428622773965747827505045478169867 then
              if r < 7770675568902861069707073303176095006984393900151525498777865775533354918521755140097 then
                .nil
              else
                t73
            else
              if r < 23312026706708583209121219909528285020953181700454576496333597326600064755565265420291 then
                .nil
              else
                .nil
          else
            if r < 2199101185999509682727101744798834886976583473742881716154136014475939441941656704647451 then
              if r < 153425664139500675539100121730151271184412800493689422057265303335530658740115584045171 then
                t74
              else
                .nil
            else
              if r < 6597303557998529048181305234396504660929750421228645148462408043427818325824970113942353 then
                t75
              else
                .nil
      else
        if r < 553174184315379849360774463105114154110563841905213059288257614165390237531455721604328067026569 then
          if r < 12864515914311159287459871235002654746757298648958443239261804980590470640266412130333210861083 then
            if r < 1954679096520776852864927431466834466821780360089092082290662947580884231559914210616000236843 then
              if r < 136372960222379780432436797544197753499193978610866889462139275412619830108831223996465132803 then
                t76
              else
                .nil
            else
              if r < 5864037289562330558594782294400503400465341080267276246871988842742652694679742631848000710529 then
                t77
              else
                .nil
          else
            if r < 38593547742933477862379613705007964240271895946875329717785414941771411920799236390999632583249 then
              if r < 29956593595516091768325283193875439851989610634853760051849927498972156013906592204556840839059 then
                t78
              else
                t79
            else
              if r < 89869780786548275304975849581626319555968831904561280155549782496916468041719776613670522517177 then
                .nil
              else
                t80
        else
          if r < 8477715987531053970436055143866749478113059809663614094673529482209120151935565593889585957453697 then
            if r < 1659522552946139548082323389315342462331691525715639177864772842496170712594367164812984201079707 then
              if r < 1288133524607191946037987177336643913635553257298711682229546882455802708597983464795944156079537 then
                t81
              else
                t82
            else
              if r < 3864400573821575838113961532009931740906659771896135046688640647367408125793950394387832468238611 then
                .nil
              else
                t83
          else
            if r < 364541787463835320728750371186270227558861571815535406070961767734992166533229320537252196170508971 then
              if r < 25433147962593161911308165431600248434339179428990842284020588446627360455806696781668757872361091 then
                .nil
              else
                .nil
            else
              if r < 1093625362391505962186251113558810682676584715446606218212885303204976499599687961611756588511526913 then
                t84
              else
                t85

private theorem mem_divisors {ι : Type*} [DecidableEq ι] (pos : Fin primes.length → ι) (i : ι) :
    tokenMultiplier primes pos i ∈ divisors := by
  let flags : Fin 7 → Bool := fun j => decide (pos j = i)
  have enumerated : ∀ b : Fin 7 → Bool,
      (∏ j : Fin 7, if b j then primes[j] else 1) ∈ divisors := by decide +kernel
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
private theorem s2 : ((tree 43).toList).all (closedRow 43) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : ((tree 283).toList).all (closedRow 283) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s5 : ((tree 659).toList).all (closedRow 659) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s7 : ((tree 1977).toList).all (closedRow 1977) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : ((tree 12169).toList).all (closedRow 12169) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s9 : ((tree 28337).toList).all (closedRow 28337) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s11 : ((tree 85011).toList).all (closedRow 85011) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : ((tree 186497).toList).all (closedRow 186497) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s13 : ((tree 559491).toList).all (closedRow 559491) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : ((tree 8019371).toList).all (closedRow 8019371) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s15 : ((tree 24058113).toList).all (closedRow 24058113) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : ((tree 165768537521).toList).all (closedRow 165768537521) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s17 : ((tree 497305612563).toList).all (closedRow 497305612563) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : ((tree 7128047113403).toList).all (closedRow 7128047113403) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s19 : ((tree 21384141340209).toList).all (closedRow 21384141340209) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : ((tree 46912496118443).toList).all (closedRow 46912496118443) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s21 : ((tree 109241466226339).toList).all (closedRow 109241466226339) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : ((tree 140737488355329).toList).all (closedRow 140737488355329) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : ((tree 762394321774681).toList).all (closedRow 762394321774681) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s25 : ((tree 2017237333093049).toList).all (closedRow 2017237333093049) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s27 : ((tree 4697383047732577).toList).all (closedRow 4697383047732577) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : ((tree 30915334942053937).toList).all (closedRow 30915334942053937) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s31 : ((tree 32782955836311283).toList).all (closedRow 32782955836311283) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s34 : ((tree 215757593062234723).toList).all (closedRow 215757593062234723) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s35 : ((tree 502417858049514779).toList).all (closedRow 502417858049514779) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s37 : ((tree 1329359402508319291).toList).all (closedRow 1329359402508319291) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : ((tree 1507253574148544337).toList).all (closedRow 1507253574148544337) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : ((tree 9277576501676093089).toList).all (closedRow 9277576501676093089) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s41 : ((tree 21603967896129135497).toList).all (closedRow 21603967896129135497) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s43 : ((tree 64811903688387406491).toList).all (closedRow 64811903688387406491) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : ((tree 142184253828012682457).toList).all (closedRow 142184253828012682457) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s46 : ((tree 6113922914604545345651).toList).all (closedRow 6113922914604545345651) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : ((tree 126380991734903554656305801).toList).all (closedRow 126380991734903554656305801) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s49 : ((tree 379142975204710663968917403).toList).all (closedRow 379142975204710663968917403) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : ((tree 5434382644600852850221149443).toList).all (closedRow 5434382644600852850221149443) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s51 : ((tree 16303147933802558550663448329).toList).all (closedRow 16303147933802558550663448329) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s52 : ((tree 35765820660977705967734541683).toList).all (closedRow 35765820660977705967734541683) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s53 : ((tree 83285073553301442518505522859).toList).all (closedRow 83285073553301442518505522859) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s54 : ((tree 107297461982933117903203625049).toList).all (closedRow 107297461982933117903203625049) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : ((tree 1537930288422041356612585292369).toList).all (closedRow 1537930288422041356612585292369) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s57 : ((tree 3581258162791962028295737482937).toList).all (closedRow 3581258162791962028295737482937) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : ((tree 23569675815584308232737062969097).toList).all (closedRow 23569675815584308232737062969097) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s62 : ((tree 1013496060070125254007693707671171).toList).all (closedRow 1013496060070125254007693707671171) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s64 : ((tree 359687424377961714750891763743933975334959200103759485840227631801).toList).all (closedRow 359687424377961714750891763743933975334959200103759485840227631801) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s65 : ((tree 1079062273133885144252675291231801926004877600311278457520682895403).toList).all (closedRow 1079062273133885144252675291231801926004877600311278457520682895403) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s66 : ((tree 15466559248252353734288345840989160939403245604461657891129788167443).toList).all (closedRow 15466559248252353734288345840989160939403245604461657891129788167443) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s67 : ((tree 46399677744757061202865037522967482818209736813384973673389364502329).toList).all (closedRow 46399677744757061202865037522967482818209736813384973673389364502329) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s68 : ((tree 101791541098963165274502369139533315019793453629363934492784419799683).toList).all (closedRow 101791541098963165274502369139533315019793453629363934492784419799683) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s69 : ((tree 237034012665076770020837672307252489745738112868377501168710009356859).toList).all (closedRow 237034012665076770020837672307252489745738112868377501168710009356859) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s70 : ((tree 305374623296889495823507107418599945059380360888091803478353259399049).toList).all (closedRow 305374623296889495823507107418599945059380360888091803478353259399049) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s72 : ((tree 4377036267255416106803601872999932545851118506062649183189730051386369).toList).all (closedRow 4377036267255416106803601872999932545851118506062649183189730051386369) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s73 : ((tree 10192462544598301110896019909211857059066738853340232550254530402344937).toList).all (closedRow 10192462544598301110896019909211857059066738853340232550254530402344937) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s76 : ((tree 67080625584216725915897061262952454598043885941750832830744932647991097).toList).all (closedRow 67080625584216725915897061262952454598043885941750832830744932647991097) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s78 : ((tree 2884466900121319214383573634306955547715887095495285811722032103863617171).toList).all (closedRow 2884466900121319214383573634306955547715887095495285811722032103863617171) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s80 : ((tree 59624858303829996597184700506396186626459872705404201421665442393385041305321).toList).all (closedRow 59624858303829996597184700506396186626459872705404201421665442393385041305321) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s82 : ((tree 2563868907064689853678942121775036024937774526332380661131614022915556776128803).toList).all (closedRow 2563868907064689853678942121775036024937774526332380661131614022915556776128803) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s84 : ((tree 16873834899983889037003270243310120815288143975629389002331320197327966689405843).toList).all (closedRow 16873834899983889037003270243310120815288143975629389002331320197327966689405843) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s85 : ((tree 39292781622223967757544717633715086986837056112861368736877526537240742220206539).toList).all (closedRow 39292781622223967757544717633715086986837056112861368736877526537240742220206539) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s87 : ((tree 117878344866671903272634152901145260960511168338584106210632579611722226660619617).toList).all (closedRow 117878344866671903272634152901145260960511168338584106210632579611722226660619617) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s88 : ((tree 274223649959517982486045569508984543423241482872270370850049962082554784152230481).toList).all (closedRow 274223649959517982486045569508984543423241482872270370850049962082554784152230481) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s89 : ((tree 725574900699307228591140620462335195057390190952063727100246768485102567644451249).toList).all (closedRow 725574900699307228591140620462335195057390190952063727100246768485102567644451249) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s90 : ((tree 822670949878553947458136708526953630269724448616811112550149886247664352456691443).toList).all (closedRow 822670949878553947458136708526953630269724448616811112550149886247664352456691443) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s91 : ((tree 1689589609755630613574422858249748740433993412853038855685733641101351915468881177).toList).all (closedRow 1689589609755630613574422858249748740433993412853038855685733641101351915468881177) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s93 : ((tree 5068768829266891840723268574749246221301980238559116567057200923304055746406643531).toList).all (closedRow 5068768829266891840723268574749246221301980238559116567057200923304055746406643531) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s94 : ((tree 11119857199089382875385155090341369617274886879939767352536340010039130048318450537).toList).all (closedRow 11119857199089382875385155090341369617274886879939767352536340010039130048318450537) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s95 : ((tree 11791616948259273246899959488886335367199383763507625946552148369549855718545910683).toList).all (closedRow 11791616948259273246899959488886335367199383763507625946552148369549855718545910683) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s96 : ((tree 33359571597268148626155465271024108851824660639819302057609020030117390144955351611).toList).all (closedRow 33359571597268148626155465271024108851824660639819302057609020030117390144955351611) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s97 : ((tree 35374850844777819740699878466659006101598151290522877839656445108649567155637732049).toList).all (closedRow 35374850844777819740699878466659006101598151290522877839656445108649567155637732049) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s98 : ((tree 77605292938543589043550896171042625788777339652852514950564139269363003915081226123).toList).all (closedRow 77605292938543589043550896171042625788777339652852514950564139269363003915081226123) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s99 : ((tree 180713385323322350458304030306420814115916137212826174390182925012403602756319886979).toList).all (closedRow 180713385323322350458304030306420814115916137212826174390182925012403602756319886979) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s100 : ((tree 232815878815630767130652688513127877366332018958557544851692417808089011745243678369).toList).all (closedRow 232815878815630767130652688513127877366332018958557544851692417808089011745243678369) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s101 : ((tree 478153859560843463641561668884678893542820135837409996159062620431682592077693373091).toList).all (closedRow 478153859560843463641561668884678893542820135837409996159062620431682592077693373091) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s103 : ((tree 1434461578682530390924685006654036680628460407512229988477187861295047776233080119273).toList).all (closedRow 1434461578682530390924685006654036680628460407512229988477187861295047776233080119273) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s105 : ((tree 7770675568902861069707073303176095006984393900151525498777865775533354918521755140097).toList).all (closedRow 7770675568902861069707073303176095006984393900151525498777865775533354918521755140097) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s108 : ((tree 51141888046500225179700040576717090394804266831229807352421767778510219580038528015057).toList).all (closedRow 51141888046500225179700040576717090394804266831229807352421767778510219580038528015057) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s110 : ((tree 2199101185999509682727101744798834886976583473742881716154136014475939441941656704647451).toList).all (closedRow 2199101185999509682727101744798834886976583473742881716154136014475939441941656704647451) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s112 : ((tree 45457653407459926810812265848065917833064659536955629820713091804206610036277074665488377601).toList).all (closedRow 45457653407459926810812265848065917833064659536955629820713091804206610036277074665488377601) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s114 : ((tree 1954679096520776852864927431466834466821780360089092082290662947580884231559914210616000236843).toList).all (closedRow 1954679096520776852864927431466834466821780360089092082290662947580884231559914210616000236843) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s116 : ((tree 12864515914311159287459871235002654746757298648958443239261804980590470640266412130333210861083).toList).all (closedRow 12864515914311159287459871235002654746757298648958443239261804980590470640266412130333210861083) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s117 : ((tree 29956593595516091768325283193875439851989610634853760051849927498972156013906592204556840839059).toList).all (closedRow 29956593595516091768325283193875439851989610634853760051849927498972156013906592204556840839059) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s119 : ((tree 89869780786548275304975849581626319555968831904561280155549782496916468041719776613670522517177).toList).all (closedRow 89869780786548275304975849581626319555968831904561280155549782496916468041719776613670522517177) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s120 : ((tree 553174184315379849360774463105114154110563841905213059288257614165390237531455721604328067026569).toList).all (closedRow 553174184315379849360774463105114154110563841905213059288257614165390237531455721604328067026569) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s121 : ((tree 1288133524607191946037987177336643913635553257298711682229546882455802708597983464795944156079537).toList).all (closedRow 1288133524607191946037987177336643913635553257298711682229546882455802708597983464795944156079537) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s123 : ((tree 3864400573821575838113961532009931740906659771896135046688640647367408125793950394387832468238611).toList).all (closedRow 3864400573821575838113961532009931740906659771896135046688640647367408125793950394387832468238611) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s126 : ((tree 364541787463835320728750371186270227558861571815535406070961767734992166533229320537252196170508971).toList).all (closedRow 364541787463835320728750371186270227558861571815535406070961767734992166533229320537252196170508971) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s127 : ((tree 1093625362391505962186251113558810682676584715446606218212885303204976499599687961611756588511526913).toList).all (closedRow 1093625362391505962186251113558810682676584715446606218212885303204976499599687961611756588511526913) = true := by decide +kernel

private theorem closed {r : ℕ} (hr : r ∈ divisors) (h1 : r ≠ 1) :
    ((tree r).toList).all (closedRow r) = true := by
  simp only [divisors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · rfl
  · exact s2
  · rfl
  · exact s4
  · exact s5
  · rfl
  · exact s7
  · exact s8
  · exact s9
  · rfl
  · exact s11
  · exact s12
  · exact s13
  · exact s14
  · exact s15
  · exact s16
  · exact s17
  · exact s18
  · exact s19
  · exact s20
  · exact s21
  · exact s22
  · rfl
  · exact s24
  · exact s25
  · rfl
  · exact s27
  · rfl
  · rfl
  · exact s30
  · exact s31
  · rfl
  · rfl
  · exact s34
  · exact s35
  · rfl
  · exact s37
  · exact s38
  · rfl
  · exact s40
  · exact s41
  · rfl
  · exact s43
  · exact s44
  · rfl
  · exact s46
  · rfl
  · exact s48
  · exact s49
  · exact s50
  · exact s51
  · exact s52
  · exact s53
  · exact s54
  · rfl
  · exact s56
  · exact s57
  · rfl
  · rfl
  · exact s60
  · rfl
  · exact s62
  · rfl
  · exact s64
  · exact s65
  · exact s66
  · exact s67
  · exact s68
  · exact s69
  · exact s70
  · rfl
  · exact s72
  · exact s73
  · rfl
  · rfl
  · exact s76
  · rfl
  · exact s78
  · rfl
  · exact s80
  · rfl
  · exact s82
  · rfl
  · exact s84
  · exact s85
  · rfl
  · exact s87
  · exact s88
  · exact s89
  · exact s90
  · exact s91
  · rfl
  · exact s93
  · exact s94
  · exact s95
  · exact s96
  · exact s97
  · exact s98
  · exact s99
  · exact s100
  · exact s101
  · rfl
  · exact s103
  · rfl
  · exact s105
  · rfl
  · rfl
  · exact s108
  · rfl
  · exact s110
  · rfl
  · exact s112
  · rfl
  · exact s114
  · rfl
  · exact s116
  · exact s117
  · rfl
  · exact s119
  · exact s120
  · exact s121
  · rfl
  · exact s123
  · rfl
  · rfl
  · exact s126
  · exact s127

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

private theorem quietBlock (pos : Fin primes.length → Fin 329) :
    ∃ t : ℕ, t < 8 ∧ ∀ j : Fin primes.length, (pos j).val / 17 ≠ t := by
  let used := Finset.univ.image (fun i : Fin primes.length => (pos i).val / 17)
  have size : used.card ≤ 7 := (Finset.card_image_le.trans (by decide))
  by_contra! h
  have sub : Finset.range 8 ⊆ used := by
    intro t ht
    obtain ⟨j,hj⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have := Finset.card_le_card sub
  simp at this
  omega

theorem obstruction (primes_prime : ∀ p ∈ primes, Nat.Prime p) (d : Fin 329 → ℕ) (hprod : (∏ i, d i) = total)
    (xs : ∀ q ∈ ({3,5,11,13,19} : Finset ℕ), ∃ x : Fin 329 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i+1) + 1 = (d i : ZMod q) * x i)) : False := by
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes primes_prime d (hprod.trans (by decide +kernel))
  obtain ⟨t, ht, hquiet⟩ := quietBlock pos
  let s : Fin 329 := ⟨17*t, by omega⟩
  let idx (j : ℕ) : Fin 329 := ⟨(17*t+j)%329, Nat.mod_lt _ (by decide)⟩
  have quiet (j : ℕ) (hj : j < 17) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 17*t+j := by
        change ((17*t+j)%329) = _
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
      change (17*t+(i+1))%329 = ((17*t+i)%329+1)%329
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
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k 329, d (idx j)
  have rzero : rem 0 = total := by
    change (∏ j ∈ Finset.Ico 0 329, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin 329, d (s+j) := by rfl
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  have trace (k : ℕ) (hk : k ≤ 329) : allowed (rem k) (X k) := by
    induction k with
    | zero => simpa [rzero,seed] using initial
    | succ k ih =>
      have hk' : k < 329 := by omega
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
  have last := trace 329 (by omega)
  have endx : X 329 = X 0 := by simp [X,idx]
  have endr : rem 329 = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact final_bad last

end Case329

end CountsH2


theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 :=
  CountsH2.join (CountsH2.Case329.obstruction (CountsH2.certified (by decide)))
