import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

namespace A245211New

/-- A modular coefficient from prime tokens and their assigned positions. -/
def coefficient (q : Nat) (spec : List (Nat × Nat)) (j : Nat) : Nat :=
  spec.foldr (fun tp acc => if tp.2 = j then (tp.1 % q * acc) % q else acc) 1

/-- The affine constant and the current power of two, both modulo q. -/
def seedStep (q : Nat) (d : Nat → Nat) : Nat → Nat × Nat
  | 0 => (0, 1)
  | k + 1 =>
      let previous := seedStep q d k
      ((d k * previous.1 + previous.2) % q, (2 * previous.2) % q)

def nextResidue (q d x : Nat) : Nat :=
  ((d * x + (q - 1)) * ((q + 1) / 2)) % q

/-- Test only the residues that an actual prime cycle would have to visit. -/
def walkOK (q : Nat) (d : Nat → Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | fuel + 1, j, x =>
      decide (Nat.Coprime x q) &&
        walkOK q d fuel (j + 1) (nextResidue q (d j) x)

/-- A walk whose final residue must return to its starting residue. -/
def closedWalk (q : Nat) (d : Nat → Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, x, start => x == start
  | fuel + 1, j, x, start =>
      decide (Nat.Coprime x q) &&
        closedWalk q d fuel (j + 1) (nextResidue q (d j) x) start

/-- A zero coefficient fixes the next residue, so the test can begin there
without first calculating the seed for the original origin. -/
def anchorPrefix (r q : Nat) (spec : List (Nat × Nat)) : Bool :=
  match (List.range r).find? (fun j => decide (coefficient q spec j % q = 0)) with
  | none => true
  | some a =>
      walkOK q (fun j => coefficient q spec (j % r)) r (a + 1)
        (nextResidue q 0 0)

/-- At a small modulus, trying every starting residue often rejects an
assignment after just a few transitions. -/
def closedPrefix (r q : Nat) (spec : List (Nat × Nat)) : Bool :=
  (List.range q).any fun x => closedWalk q (coefficient q spec) r 0 x x

/-- The inexpensive checks are used only at moduli with measured benefits. -/
def legacyFastPrefix (r q : Nat) (spec : List (Nat × Nat)) : Bool :=
  if q = 3 then anchorPrefix r q spec
  else if q = 5 then closedPrefix r q spec
  else true

/-- A bounded minimum computed from a short list of candidate positions. -/
def minChoice (r : Nat) (P : Nat → Bool) (xs : List Nat) : Nat :=
  xs.foldr (fun j acc => if P j then Nat.min j acc else acc) r

theorem minChoice_le (r : Nat) (P : Nat → Bool) (xs : List Nat) :
    minChoice r P xs ≤ r := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
      simp only [minChoice, List.foldr_cons]
      split
      · exact Nat.le_trans (Nat.min_le_right _ _) ih
      · exact ih

theorem minChoice_le_mem (r : Nat) (P : Nat → Bool) (xs : List Nat) :
    ∀ j ∈ xs, P j = true → minChoice r P xs ≤ j := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      intro j hj hP
      simp only [List.mem_cons] at hj
      change (if P x then Nat.min x (minChoice r P xs) else minChoice r P xs) ≤ j
      by_cases hx : P x = true
      · simp only [hx, ite_true]
        rcases hj with rfl | hj
        · exact Nat.min_le_left _ _
        · exact Nat.le_trans (Nat.min_le_right _ _) (ih j hj hP)
      · simp only [hx, Bool.false_eq_true, ite_false]
        rcases hj with rfl | hj
        · exact False.elim (hx hP)
        · exact ih j hj hP

theorem minChoice_selected (r : Nat) (P : Nat → Bool) (xs : List Nat) :
    minChoice r P xs = r ∨
      minChoice r P xs ∈ xs ∧ P (minChoice r P xs) = true := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
      have hstep : minChoice r P (x :: xs) =
          if P x then Nat.min x (minChoice r P xs) else minChoice r P xs := rfl
      simp only [hstep]
      by_cases hx : P x = true
      · simp only [hx, ite_true]
        by_cases hle : x ≤ minChoice r P xs
        · simpa only [Nat.min_eq_left hle] using
            (Or.inr ⟨List.mem_cons_self, hx⟩ :
              x = r ∨ x ∈ x :: xs ∧ P x = true)
        · have hge : minChoice r P xs ≤ x := by omega
          have he : Nat.min x (minChoice r P xs) = minChoice r P xs :=
            Nat.min_eq_right hge
          rw [he]
          exact ih.imp_right (fun h => ⟨List.mem_cons_of_mem x h.1, h.2⟩)
      · simp only [hx, ite_false]
        exact ih.imp_right (fun h => ⟨List.mem_cons_of_mem x h.1, h.2⟩)

theorem coefficient_one_of_absent (q : Nat) (spec : List (Nat × Nat)) (j : Nat)
    (habs : ∀ tp ∈ spec, tp.2 ≠ j) : coefficient q spec j = 1 := by
  revert habs
  induction spec with
  | nil => intro _; rfl
  | cons tp spec ih =>
      intro habs
      have ht : tp.2 ≠ j := habs tp (by simp)
      have hs : ∀ u ∈ spec, u.2 ≠ j := by
        intro u hu
        exact habs u (by simp [hu])
      change (if tp.2 = j then (tp.1 % q * coefficient q spec j) % q
        else coefficient q spec j) = 1
      simpa only [ht, ite_false] using ih hs

theorem zero_coefficient_mem_positions (q : Nat) (hq : 1 < q)
    (spec : List (Nat × Nat)) (j : Nat)
    (hz : coefficient q spec j % q = 0) : j ∈ spec.map Prod.snd := by
  by_cases hm : j ∈ spec.map Prod.snd
  · exact hm
  · have hone : coefficient q spec j = 1 := coefficient_one_of_absent q spec j (by
      intro tp ht heq
      apply hm
      exact List.mem_map.mpr ⟨tp, ht, heq⟩)
    rw [hone, Nat.mod_eq_of_lt hq] at hz
    omega

def canonicalAnchor (r q : Nat) (spec : List (Nat × Nat)) : Nat :=
  minChoice r (fun j => decide (j < r ∧ coefficient q spec j % q = 0))
    (spec.map Prod.snd)

theorem canonicalAnchor_le (r q : Nat) (spec : List (Nat × Nat)) :
    canonicalAnchor r q spec ≤ r := minChoice_le _ _ _

theorem canonicalAnchor_valid (r q : Nat) (spec : List (Nat × Nat))
    (h : canonicalAnchor r q spec < r) :
    coefficient q spec (canonicalAnchor r q spec) % q = 0 := by
  rcases minChoice_selected r
      (fun j => decide (j < r ∧ coefficient q spec j % q = 0))
      (spec.map Prod.snd) with heq | hmem
  · change canonicalAnchor r q spec = r at heq
    omega
  · exact (of_decide_eq_true hmem.2).2

theorem canonicalAnchor_le_zero (r q : Nat) (hq : 1 < q)
    (spec : List (Nat × Nat)) (j : Nat) (hj : j < r)
    (hz : coefficient q spec j % q = 0) : canonicalAnchor r q spec ≤ j := by
  apply minChoice_le_mem
  · exact zero_coefficient_mem_positions q hq spec j hz
  · exact decide_eq_true ⟨hj, hz⟩

/-- The short-list minimum depends only on the coefficient function. -/
theorem canonicalAnchor_congr (r q : Nat) (hq : 1 < q)
    (spec spec' : List (Nat × Nat))
    (hcoef : ∀ j, coefficient q spec j = coefficient q spec' j) :
    canonicalAnchor r q spec = canonicalAnchor r q spec' := by
  have hle : canonicalAnchor r q spec ≤ canonicalAnchor r q spec' := by
    by_cases hlt : canonicalAnchor r q spec' < r
    · apply canonicalAnchor_le_zero r q hq spec _ hlt
      rw [hcoef]
      exact canonicalAnchor_valid r q spec' hlt
    · have heq : canonicalAnchor r q spec' = r := by
        have hbound := canonicalAnchor_le r q spec'
        omega
      rw [heq]
      exact canonicalAnchor_le r q spec
  have hge : canonicalAnchor r q spec' ≤ canonicalAnchor r q spec := by
    by_cases hlt : canonicalAnchor r q spec < r
    · apply canonicalAnchor_le_zero r q hq spec' _ hlt
      rw [← hcoef]
      exact canonicalAnchor_valid r q spec hlt
    · have heq : canonicalAnchor r q spec = r := by
        have hbound := canonicalAnchor_le r q spec
        omega
      rw [heq]
      exact canonicalAnchor_le r q spec'
  omega

theorem range_find_min (r : Nat) (P : Nat → Bool) (a : Nat)
    (ha : (List.range r).find? P = some a) :
    ∀ j < r, P j = true → a ≤ j := by
  intro j _ hj
  by_cases h : a ≤ j
  · exact h
  · have hnot := (List.find?_range_eq_some.mp ha).2.2 j (by omega)
    simp [hj] at hnot

/-- The short candidate scan returns precisely the old increasing-range scan. -/
theorem canonicalAnchor_find (r q : Nat) (hq : 1 < q)
    (spec : List (Nat × Nat)) :
    (List.range r).find? (fun j => decide (coefficient q spec j % q = 0)) =
      if canonicalAnchor r q spec < r then some (canonicalAnchor r q spec) else none := by
  cases hf : (List.range r).find?
      (fun j => decide (coefficient q spec j % q = 0)) with
  | none =>
      have hnot : ¬ canonicalAnchor r q spec < r := by
        intro hlt
        have hz := canonicalAnchor_valid r q spec hlt
        have hnone := List.find?_eq_none.mp hf
        exact hnone _ (List.mem_range.mpr hlt) (decide_eq_true hz)
      simp only [hnot, ite_false]
  | some a =>
      have ha : a < r := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hz : coefficient q spec a % q = 0 :=
        of_decide_eq_true (List.find?_some
          (p := fun j => decide (coefficient q spec j % q = 0)) hf)
      have hma := canonicalAnchor_le_zero r q hq spec a ha hz
      have hm : canonicalAnchor r q spec < r := Nat.lt_of_le_of_lt hma ha
      have ham : a ≤ canonicalAnchor r q spec :=
        range_find_min r (fun j => decide (coefficient q spec j % q = 0)) a hf
          _ hm (decide_eq_true (canonicalAnchor_valid r q spec hm))
      have heq : canonicalAnchor r q spec = a := Nat.le_antisymm hma ham
      simp only [heq, ha, ite_true]

def fastAnchorPrefix (r q : Nat) (spec : List (Nat × Nat)) : Bool :=
  let a := canonicalAnchor r q spec
  if a < r then
    walkOK q (fun j => coefficient q spec (j % r)) r (a + 1)
      (nextResidue q 0 0)
  else true

/-- Exact equality, not only soundness: the selected anchor is unchanged. -/
theorem fastAnchorPrefix_eq (r q : Nat) (hq : 1 < q)
    (spec : List (Nat × Nat)) :
    fastAnchorPrefix r q spec = anchorPrefix r q spec := by
  unfold fastAnchorPrefix anchorPrefix
  rw [canonicalAnchor_find r q hq spec]
  by_cases h : canonicalAnchor r q spec < r
  · simp only [h, ite_true]
  · simp only [h, ite_false]

def fastPrefix (r q : Nat) (spec : List (Nat × Nat)) : Bool :=
  if q = 3 then fastAnchorPrefix r q spec
  else if q = 5 then closedPrefix r q spec
  else true

/-- The full prefix remains equal to the previous prefix for every modulus. -/
theorem fastPrefix_eq_legacy (r q : Nat) (spec : List (Nat × Nat)) :
    fastPrefix r q spec = legacyFastPrefix r q spec := by
  unfold fastPrefix legacyFastPrefix
  by_cases hq : q = 3
  · subst q
    simp only [ite_true]
    exact fastAnchorPrefix_eq r 3 (by decide) spec
  · simp only [hq, ite_false]

def positionTest (r q : Nat) (spec : List (Nat × Nat)) : Bool :=
  fastPrefix r q spec &&
  walkOK q (coefficient q spec) r 0
    (seedStep q (coefficient q spec) r).1

def exactSeed (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => d k * exactSeed d k + 2 ^ k

/-- Reordering tokens leaves every modular coefficient unchanged. -/
theorem coefficient_perm (q : Nat) {spec spec' : List (Nat × Nat)}
    (hperm : List.Perm spec spec') (j : Nat) :
    coefficient q spec j = coefficient q spec' j := by
  induction hperm with
  | nil => rfl
  | cons tp h ih =>
      simpa only [coefficient, List.foldr_cons] using
        congrArg (fun acc : Nat =>
          if tp.2 = j then (tp.1 % q * acc) % q else acc) ih
  | swap a b spec =>
      by_cases ha : a.2 = j <;> by_cases hb : b.2 = j <;>
        simp [coefficient, ha, hb, Nat.mul_comm, Nat.mul_left_comm]
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The complete modular test depends only on the multiset of tokens. -/
theorem positionTest_perm (r q : Nat) {spec spec' : List (Nat × Nat)}
    (hperm : List.Perm spec spec') :
    positionTest r q spec = positionTest r q spec' := by
  have hcoef : coefficient q spec = coefficient q spec' :=
    funext (coefficient_perm q hperm)
  simp only [positionTest, fastPrefix_eq_legacy, legacyFastPrefix, anchorPrefix, closedPrefix, hcoef]

end A245211New

/-!
# Cyclic prime equations for squarefree fixed points of A245211

The product equation and the lower bound on its primes are public lemmas of
the upstream reduction.  The closed-subset argument below explains why a
prime-divisibility map must consist of one cycle.  This mathematical route is
also used in the upstream proof of the prime-power-count case (R2.H1).
-/

namespace A245211New

open Finset Function
open OMA.R_OeisA245211_conjecture_R2
  (baseProduct_lt large_prime squarefree_fixed_point_product)

/-- Successor on a finite cycle, defined also for the empty domain. -/
def cycleNext {r : ℕ} (i : Fin r) : Fin r :=
  ⟨(i.val + 1) % r, Nat.mod_lt _ (by have hi := i.isLt; omega)⟩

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
      ∀ i, e (cycleNext i) = f (e i) := by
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
      (∀ i, 2 * P (cycleNext i) + 1 = d i * P i) ∧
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
    change 2 * p (e (cycleNext i)) + 1 = coefficient (e i) * p (e i)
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
      (∀ i, 2 * p (cycleNext i) + 1 = d i * p i) ∧
      (∏ i, d i) = 2 ^ r + 1 := by
  classical
  let S := n.primeFactors
  have hcard : Fintype.card S = r := by simpa [S] using hr
  have hnonempty : S.Nonempty := card_pos.mp (by dsimp [S]; omega)
  letI : Nonempty S := hnonempty.to_subtype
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

end A245211New

/-!
# Allocating prime occurrences to the multipliers of a cycle

The indices of a factor list distinguish repeated prime factors.  Thus a list
such as `[3, 3, 11]` has three tokens, even though two tokens have the same
value.  The allocation theorem below uses only primality and equality of the
two products.  It does not make a squarefreeness assumption about that product.
-/

namespace A245211New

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

/-- The explicit modular successor agrees with addition in `Fin r`. -/
theorem cycleNext_eq_add_one {r : ℕ} [NeZero r] (i : Fin r) :
    cycleNext i = i + 1 := by
  apply Fin.ext
  simp [cycleNext, Fin.val_add, Fin.val_one', Nat.add_mod]

/-- Moving the origin of a finite cycle commutes with cyclic successor. -/
theorem cycleNext_add {r : ℕ} [NeZero r] (i s : Fin r) :
    cycleNext i + s = cycleNext (i + s) := by
  simp only [cycleNext_eq_add_one]
  abel

/-- Translate all cycle positions so that a chosen prime token is at zero.
The bound on each prime and the exact integer recurrence are preserved. -/
theorem normalize_token_cycle {r : ℕ} [NeZero r]
    (L : List ℕ) (pos : Fin L.length → Fin r)
    (p : Fin r → ℕ) (j₀ : Fin L.length)
    (hp : ∀ i, (p i).Prime ∧ 2 ^ (r - 1) < p i)
    (hcycle : ∀ i, 2 * p (cycleNext i) + 1 =
      tokenMultiplier L pos i * p i) :
    ∃ pos' : Fin L.length → Fin r, ∃ p' : Fin r → ℕ,
      pos' j₀ = 0 ∧
      (∀ i, (p' i).Prime ∧ 2 ^ (r - 1) < p' i) ∧
      (∀ i, 2 * p' (cycleNext i) + 1 =
        tokenMultiplier L pos' i * p' i) := by
  let s := pos j₀
  refine ⟨fun j => pos j - s, fun i => p (i + s), ?_, ?_, ?_⟩
  · simp [s]
  · intro i
    exact hp (i + s)
  · intro i
    change 2 * p (cycleNext i + s) + 1 =
      tokenMultiplier L (fun j => pos j - s) i * p (i + s)
    rw [cycleNext_add, hcycle]
    congr 1
    unfold tokenMultiplier
    apply prod_congr rfl
    intro j _
    simp only [sub_eq_iff_eq_add]

/-- A squarefree fixed point gives a normalized prime-token cycle whenever
the prescribed multiplier product has been factored into a list of primes. -/
theorem squarefree_token_cycle {n r : ℕ} (hs : Squarefree n)
    (ha : OeisA245211.a n = n) (hr : n.primeFactors.card = r)
    (hr3 : 3 ≤ r) (L : List ℕ) (hL : ∀ q ∈ L, Nat.Prime q)
    (hfactor : L.prod = 2 ^ r + 1) (j₀ : Fin L.length) :
    letI : NeZero r := ⟨by omega⟩
    ∃ pos : Fin L.length → Fin r, ∃ p : Fin r → ℕ,
      pos j₀ = 0 ∧
      (∀ i, (p i).Prime ∧ 2 ^ (r - 1) < p i) ∧
      (∀ i, 2 * p (cycleNext i) + 1 =
        tokenMultiplier L pos i * p i) := by
  letI : NeZero r := ⟨by omega⟩
  obtain ⟨p, d, hp, hcycle, hprod⟩ := squarefree_cycle hs ha hr hr3
  obtain ⟨pos, hpos⟩ := allocate_prime_tokens L hL d (hprod.trans hfactor.symm)
  apply normalize_token_cycle L pos p j₀ hp
  intro i
  rw [← hpos i]
  exact hcycle i

end A245211New

namespace A245211New

open Finset

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem exactSeed_relation (r : Nat) (p d : Nat → Nat)
    (hrec : ∀ j < r, 2 * p (j + 1) + 1 = d j * p j) :
    ∀ k ≤ r, 2 ^ k * p k + exactSeed d k =
      (∏ j ∈ range k, d j) * p 0 := by
  intro k
  induction k with
  | zero => simp [exactSeed]
  | succ k ih =>
      intro hk
      calc
        2 ^ (k + 1) * p (k + 1) + exactSeed d (k + 1) =
            2 ^ k * (2 * p (k + 1) + 1) + d k * exactSeed d k := by
              simp only [exactSeed, pow_succ]
              ring
        _ = d k * (2 ^ k * p k + exactSeed d k) := by
              rw [hrec k (by omega)]
              ring
        _ = (∏ j ∈ range (k + 1), d j) * p 0 := by
              rw [ih (by omega), prod_range_succ]
              ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem exactSeed_closed (r : Nat) (p d : Nat → Nat)
    (hrec : ∀ j < r, 2 * p (j + 1) + 1 = d j * p j)
    (hclose : p r = p 0)
    (hprod : (∏ j ∈ range r, d j) = 2 ^ r + 1) :
    exactSeed d r = p 0 := by
  have h := exactSeed_relation r p d hrec r le_rfl
  rw [hclose, hprod] at h
  nlinarith only [h]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seedStep_correct (r q : Nat) (hq : 1 < q) (c d : Nat → Nat)
    (hc : ∀ j < r, c j % q = d j % q) :
    ∀ k ≤ r, seedStep q c k = (exactSeed d k % q, 2 ^ k % q) := by
  intro k
  induction k with
  | zero => simp [seedStep, exactSeed, Nat.mod_eq_of_lt hq]
  | succ k ih =>
      intro hk
      rw [seedStep, ih (by omega)]
      apply Prod.ext
      · simp only [exactSeed, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        rw [hc k (by omega)]
      · simp [pow_succ, Nat.mul_mod, Nat.mul_comm]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nextResidue_correct (q d x y : Nat) (hq : 1 < q) (hodd : Odd q)
    (hrec : 2 * y + 1 = d * x) :
    nextResidue q (d % q) (x % q) = y % q := by
  have hinv : 2 * ((q + 1) / 2) = q + 1 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hsum : d * x + (q - 1) = 2 * y + q := by omega
  calc
    nextResidue q (d % q) (x % q) =
        ((d * x + (q - 1)) * ((q + 1) / 2)) % q := by
          simp [nextResidue, Nat.add_mod, Nat.mul_mod]
    _ = ((2 * y + q) * ((q + 1) / 2)) % q := by rw [hsum]
    _ = ((2 * ((q + 1) / 2)) * y + q * ((q + 1) / 2)) % q := by
          congr 1
          ring
    _ = y % q := by
          rw [hinv]
          simp [Nat.add_mul, Nat.add_mod, Nat.mul_mod]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem walkOK_correct (r q : Nat) (hq : 1 < q) (hodd : Odd q)
    (p c d : Nat → Nat)
    (hc : ∀ j < r, c j % q = d j % q)
    (hrec : ∀ j < r, 2 * p (j + 1) + 1 = d j * p j)
    (hcop : ∀ j < r, Nat.Coprime (p j) q) :
    ∀ fuel j, j + fuel ≤ r → walkOK q c fuel j (p j % q) = true := by
  intro fuel
  induction fuel with
  | zero => simp [walkOK]
  | succ fuel ih =>
      intro j hj
      have hlt : j < r := by omega
      have hunit : decide (Nat.Coprime (p j % q) q) = true :=
        decide_eq_true ((ZMod.coprime_mod_iff_coprime (p j) q).mpr (hcop j hlt))
      have hnext : nextResidue q (c j) (p j % q) = p (j + 1) % q := by
        calc
          nextResidue q (c j) (p j % q) = nextResidue q (d j % q) (p j % q) := by
            simp only [nextResidue, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
            rw [hc j hlt]
          _ = p (j + 1) % q := nextResidue_correct q _ _ _ hq hodd (hrec j hlt)
      rw [walkOK]
      simp only [hunit, Bool.true_and, hnext]
      exact ih (j + 1) (by omega)

/- The same cyclic recurrence also closes the checked modular walk. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem closedWalk_correct (r q : Nat) (hq : 1 < q) (hodd : Odd q)
    (p c d : Nat → Nat)
    (hc : ∀ j < r, c j % q = d j % q)
    (hrec : ∀ j < r, 2 * p (j + 1) + 1 = d j * p j)
    (hclose : p r = p 0)
    (hcop : ∀ j < r, Nat.Coprime (p j) q) :
    ∀ fuel j, j + fuel = r →
      closedWalk q c fuel j (p j % q) (p 0 % q) = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro j hj
      have hjeq : j = r := by omega
      subst j
      simp [closedWalk, hclose]
  | succ fuel ih =>
      intro j hj
      have hlt : j < r := by omega
      have hunit : decide (Nat.Coprime (p j % q) q) = true := by
        apply decide_eq_true
        change Nat.gcd (p j % q) q = 1
        rw [← Nat.gcd_rec q (p j), Nat.gcd_comm q (p j)]
        exact hcop j hlt
      have hnext : nextResidue q (c j) (p j % q) = p (j + 1) % q := by
        calc
          nextResidue q (c j) (p j % q) = nextResidue q (d j % q) (p j % q) := by
            simp only [nextResidue, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
            rw [hc j hlt]
          _ = p (j + 1) % q := nextResidue_correct q _ _ _ hq hodd (hrec j hlt)
      rw [closedWalk]
      simp only [hunit, Bool.true_and, hnext]
      exact ih (j + 1) (by omega)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem closedPrefix_of_nat_cycle (r q : Nat) (hq : 1 < q) (hodd : Odd q)
    (spec : List (Nat × Nat)) (p d : Nat → Nat)
    (hc : ∀ j < r, coefficient q spec j % q = d j % q)
    (hrec : ∀ j < r, 2 * p (j + 1) + 1 = d j * p j)
    (hclose : p r = p 0)
    (hcop : ∀ j < r, Nat.Coprime (p j) q) :
    closedPrefix r q spec = true := by
  unfold closedPrefix
  apply List.any_eq_true.mpr
  refine ⟨p 0 % q, List.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
  exact closedWalk_correct r q hq hodd p _ d hc hrec hclose hcop r 0 (by omega)

/- The original value at the last endpoint agrees with the cyclic extension. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nat_cycle_value_mod (r : Nat) (_hr : 0 < r) (p : Nat → Nat)
    (hclose : p r = p 0) (k : Nat) (hk : k ≤ r) :
    p (k % r) = p k := by
  by_cases hlt : k < r
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : k = r := by omega
    subst k
    simp [hclose]

/- Extending the finite recurrence periodically makes it valid at every
natural index, including across the original endpoint. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nat_cycle_mod_recurrence (r : Nat) (hr : 0 < r) (p d : Nat → Nat)
    (hrec : ∀ j < r, 2 * p (j + 1) + 1 = d j * p j)
    (hclose : p r = p 0) (j : Nat) :
    2 * p ((j + 1) % r) + 1 = d (j % r) * p (j % r) := by
  have hj : j % r < r := Nat.mod_lt j hr
  have hnext : p ((j + 1) % r) = p (j % r + 1) := by
    rw [show (j + 1) % r = (j % r + 1) % r by simp [Nat.add_mod]]
    exact nat_cycle_value_mod r hr p hclose _ (by omega)
  rw [hnext]
  exact hrec (j % r) hj

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchorPrefix_of_nat_cycle (r q : Nat) (hq : 1 < q) (hodd : Odd q)
    (spec : List (Nat × Nat)) (p d : Nat → Nat)
    (hc : ∀ j < r, coefficient q spec j % q = d j % q)
    (hrec : ∀ j < r, 2 * p (j + 1) + 1 = d j * p j)
    (hclose : p r = p 0)
    (hcop : ∀ j < r, Nat.Coprime (p j) q) :
    anchorPrefix r q spec = true := by
  unfold anchorPrefix
  cases hfind : (List.range r).find?
      (fun j => decide (coefficient q spec j % q = 0)) with
  | none => rfl
  | some a =>
      have ha : a < r := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hzero : coefficient q spec a % q = 0 :=
        of_decide_eq_true (List.find?_some
          (p := fun j => decide (coefficient q spec j % q = 0)) hfind)
      have hr : 0 < r := by omega
      have hnext : nextResidue q (coefficient q spec a) (p a % q) =
          p (a + 1) % q := by
        calc
          nextResidue q (coefficient q spec a) (p a % q) =
              nextResidue q (d a % q) (p a % q) := by
                simp only [nextResidue, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
                rw [hc a ha]
          _ = p (a + 1) % q := nextResidue_correct q _ _ _ hq hodd (hrec a ha)
      have hconstant : nextResidue q (coefficient q spec a) (p a % q) =
          nextResidue q 0 0 := by
        simp [nextResidue, Nat.add_mod, Nat.mul_mod, hzero]
      have hanchor : p ((a + 1) % r) % q = nextResidue q 0 0 := by
        rw [nat_cycle_value_mod r hr p hclose (a + 1) (by omega)]
        exact hnext.symm.trans hconstant
      have hw := walkOK_correct (a + 1 + r) q hq hodd
        (fun j => p (j % r))
        (fun j => coefficient q spec (j % r))
        (fun j => d (j % r))
        (fun j _ => hc (j % r) (Nat.mod_lt j hr))
        (fun j _ => nat_cycle_mod_recurrence r hr p d hrec hclose j)
        (fun j _ => hcop (j % r) (Nat.mod_lt j hr))
        r (a + 1) (by omega)
      simpa only [hanchor] using hw

/- Every genuine prime cycle passes the inexpensive necessary prefix.
This uses no product equation; it follows from the cyclic recurrence alone. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem fastPrefix_of_nat_cycle (r q : Nat) (hq : 1 < q) (hodd : Odd q)
    (spec : List (Nat × Nat)) (p d : Nat → Nat)
    (hc : ∀ j < r, coefficient q spec j % q = d j % q)
    (hrec : ∀ j < r, 2 * p (j + 1) + 1 = d j * p j)
    (hclose : p r = p 0)
    (hcop : ∀ j < r, Nat.Coprime (p j) q) :
    fastPrefix r q spec = true := by
  rw [fastPrefix_eq_legacy]
  unfold legacyFastPrefix
  split
  · exact anchorPrefix_of_nat_cycle r q hq hodd spec p d hc hrec hclose hcop
  · split
    · exact closedPrefix_of_nat_cycle r q hq hodd spec p d hc hrec hclose hcop
    · rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem positionTest_of_nat_cycle (r q : Nat) (hq : 1 < q) (hodd : Odd q)
    (spec : List (Nat × Nat)) (p d : Nat → Nat)
    (hc : ∀ j < r, coefficient q spec j % q = d j % q)
    (hrec : ∀ j < r, 2 * p (j + 1) + 1 = d j * p j)
    (hclose : p r = p 0)
    (hprod : (∏ j ∈ range r, d j) = 2 ^ r + 1)
    (hcop : ∀ j < r, Nat.Coprime (p j) q) :
    positionTest r q spec = true := by
  unfold positionTest
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact fastPrefix_of_nat_cycle r q hq hodd spec p d hc hrec hclose hcop
  · rw [seedStep_correct r q hq _ d hc r le_rfl]
    rw [exactSeed_closed r p d hrec hclose hprod]
    exact walkOK_correct r q hq hodd p _ d hc hrec hcop r 0 (by omega)

def cyclicValue {r : Nat} (hr : 0 < r) (f : Fin r → Nat) (j : Nat) : Nat :=
  f ⟨j % r, Nat.mod_lt j hr⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cyclicValue_at {r : Nat} (hr : 0 < r) (f : Fin r → Nat) (i : Fin r) :
    cyclicValue hr f i.val = f i := by
  simp [cyclicValue, Nat.mod_eq_of_lt i.isLt]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem positionTest_of_cycle {r : Nat} (hr : 0 < r)
    (q : Nat) (hq : 1 < q) (hodd : Odd q)
    (spec : List (Nat × Nat)) (p d : Fin r → Nat)
    (hc : ∀ i : Fin r, coefficient q spec i.val % q = d i % q)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = d i * p i)
    (hprod : (∏ i, d i) = 2 ^ r + 1)
    (hp : ∀ i, (p i).Prime) (hlarge : ∀ i, q < p i) :
    positionTest r q spec = true := by
  apply positionTest_of_nat_cycle r q hq hodd spec
    (cyclicValue hr p) (cyclicValue hr d)
  · intro j hj
    simpa [cyclicValue, Nat.mod_eq_of_lt hj] using hc ⟨j, hj⟩
  · intro j hj
    have hnext : cycleNext (⟨j, hj⟩ : Fin r) =
        ⟨(j + 1) % r, Nat.mod_lt _ hr⟩ := rfl
    simpa [cyclicValue, Nat.mod_eq_of_lt hj, hnext] using hrec ⟨j, hj⟩
  · simp [cyclicValue]
  · calc
      (∏ j ∈ range r, cyclicValue hr d j) = ∏ i : Fin r, cyclicValue hr d i.val :=
        (Fin.prod_univ_eq_prod_range (cyclicValue hr d) r).symm
      _ = ∏ i, d i := prod_congr rfl fun i _ => cyclicValue_at hr d i
      _ = 2 ^ r + 1 := hprod
  · intro j hj
    have hi := hp ⟨j, hj⟩
    have hl := hlarge ⟨j, hj⟩
    simpa [cyclicValue, Nat.mod_eq_of_lt hj] using
      hi.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hl)

end A245211New

/-!
# Passing prime-token allocations to the modular checker

The checker accepts a list of `(prime token, position)` pairs.  These lemmas
connect that representation to the integer multipliers, and justify deleting
every token whose residue is one.  All deletion lemmas hold simultaneously
for every position; no enumeration of position equalities is needed.
-/

namespace A245211New

open Finset

/-- Multiplying the position multipliers counts every token exactly once. -/
theorem prod_tokenMultiplier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List ℕ) (pos : Fin L.length → ι) :
    (∏ i, tokenMultiplier L pos i) = L.prod := by
  classical
  unfold tokenMultiplier
  rw [prod_comm]
  simp

/-- The checker's list representation, with the value before the position. -/
def tokenSpec {r : ℕ} (L : List ℕ) (pos : Fin L.length → Fin r) :
    List (ℕ × ℕ) :=
  List.ofFn fun j => (L[j], (pos j).val)

@[simp] theorem coefficient_nil (q j : ℕ) : coefficient q [] j = 1 := rfl

@[simp] theorem coefficient_cons (q : ℕ) (tp : ℕ × ℕ)
    (spec : List (ℕ × ℕ)) (j : ℕ) :
    coefficient q (tp :: spec) j =
      if tp.2 = j then (tp.1 % q * coefficient q spec j) % q
      else coefficient q spec j := rfl

/-- The modular fold computes the residue of the selected ordinary product. -/
theorem coefficient_eq_map_prod_mod (q : ℕ) (hq : 1 < q)
    (spec : List (ℕ × ℕ)) (j : ℕ) :
    coefficient q spec j =
      (spec.map (fun tp => if tp.2 = j then tp.1 else 1)).prod % q := by
  induction spec with
  | nil => simp [Nat.mod_eq_of_lt hq]
  | cons tp spec ih =>
      rw [coefficient_cons, List.map_cons, List.prod_cons, ih]
      by_cases hpos : tp.2 = j <;> simp [hpos, Nat.mul_mod]

/-- The coefficient is already reduced when the modulus exceeds one. -/
@[simp] theorem coefficient_mod (q : ℕ) (hq : 1 < q)
    (spec : List (ℕ × ℕ)) (j : ℕ) :
    coefficient q spec j % q = coefficient q spec j := by
  simp only [coefficient_eq_map_prod_mod q hq spec j, Nat.mod_mod]

/-- An allocated token specification yields exactly the multiplier residue. -/
theorem coefficient_tokenSpec {r : ℕ} (q : ℕ) (hq : 1 < q)
    (L : List ℕ) (pos : Fin L.length → Fin r) (i : Fin r) :
    coefficient q (tokenSpec L pos) i.val = tokenMultiplier L pos i % q := by
  rw [coefficient_eq_map_prod_mod q hq]
  simp [tokenSpec, tokenMultiplier, List.map_ofFn, Fin.prod_ofFn, Fin.val_eq_val]

theorem coefficient_tokenSpec_mod {r : ℕ} (q : ℕ) (hq : 1 < q)
    (L : List ℕ) (pos : Fin L.length → Fin r) (i : Fin r) :
    coefficient q (tokenSpec L pos) i.val % q = tokenMultiplier L pos i % q := by
  rw [coefficient_mod q hq, coefficient_tokenSpec q hq]

/-- A token with residue one can be deleted, regardless of its position. -/
theorem coefficient_cons_mod_one (q : ℕ) (hq : 1 < q)
    (tp : ℕ × ℕ) (spec : List (ℕ × ℕ)) (j : ℕ)
    (htp : tp.1 % q = 1) :
    coefficient q (tp :: spec) j = coefficient q spec j := by
  rw [coefficient_cons, htp]
  simp [coefficient_mod q hq]

/-- A neutral token may also be removed from the middle of a specification. -/
theorem coefficient_append_mod_one (q : ℕ) (hq : 1 < q)
    (before after : List (ℕ × ℕ)) (tp : ℕ × ℕ) (j : ℕ)
    (htp : tp.1 % q = 1) :
    coefficient q (before ++ tp :: after) j =
      coefficient q (before ++ after) j := by
  induction before with
  | nil => exact coefficient_cons_mod_one q hq tp after j htp
  | cons head before ih =>
      simp only [List.cons_append, coefficient_cons, ih]

/-- Reducing each token value before building the specification changes
neither its positions nor the resulting coefficient. -/
theorem coefficient_map_mod (q : ℕ) (spec : List (ℕ × ℕ)) (j : ℕ) :
    coefficient q (spec.map (fun tp => (tp.1 % q, tp.2))) j =
      coefficient q spec j := by
  induction spec with
  | nil => rfl
  | cons tp spec ih =>
      simp only [List.map_cons, coefficient_cons, Nat.mod_mod, ih]

/-- All neutral tokens can be filtered out in one step. -/
theorem coefficient_filter_ne_one (q : ℕ) (hq : 1 < q)
    (spec : List (ℕ × ℕ)) (j : ℕ) :
    coefficient q (spec.filter (fun tp => decide (tp.1 % q ≠ 1))) j =
      coefficient q spec j := by
  induction spec with
  | nil => rfl
  | cons tp spec ih =>
      simp only [decide_not] at ih
      by_cases htp : tp.1 % q = 1 <;>
        simp [List.filter_cons, htp, coefficient_cons, ih, coefficient_mod q hq]

/-- The reduced list used by a modular certificate.  Its entries retain their
original values; the checker's coefficient function reduces those values. -/
def projectedTokenSpec {r : ℕ} (q : ℕ) (L : List ℕ)
    (pos : Fin L.length → Fin r) : List (ℕ × ℕ) :=
  (tokenSpec L pos).filter fun tp => decide (tp.1 % q ≠ 1)

theorem coefficient_projectedTokenSpec {r : ℕ} (q : ℕ) (hq : 1 < q)
    (L : List ℕ) (pos : Fin L.length → Fin r) (i : Fin r) :
    coefficient q (projectedTokenSpec q L pos) i.val =
      tokenMultiplier L pos i % q := by
  unfold projectedTokenSpec
  rw [coefficient_filter_ne_one q hq, coefficient_tokenSpec q hq]

/-- Specifications with the same coefficient function give the same test. -/
theorem positionTest_congr (r q : ℕ) (spec spec' : List (ℕ × ℕ))
    (h : ∀ j, coefficient q spec j = coefficient q spec' j) :
    positionTest r q spec = positionTest r q spec' := by
  have hfun : coefficient q spec = coefficient q spec' := funext h
  simp only [positionTest, fastPrefix_eq_legacy, legacyFastPrefix, anchorPrefix, closedPrefix, hfun]

theorem positionTest_filter_ne_one (r q : ℕ) (hq : 1 < q)
    (spec : List (ℕ × ℕ)) :
    positionTest r q (spec.filter (fun tp => decide (tp.1 % q ≠ 1))) =
      positionTest r q spec := by
  apply positionTest_congr
  intro j
  exact coefficient_filter_ne_one q hq spec j

theorem positionTest_append_mod_one (r q : ℕ) (hq : 1 < q)
    (before after : List (ℕ × ℕ)) (tp : ℕ × ℕ) (htp : tp.1 % q = 1) :
    positionTest r q (before ++ tp :: after) =
      positionTest r q (before ++ after) := by
  apply positionTest_congr
  intro j
  exact coefficient_append_mod_one q hq before after tp j htp

/-- A real prime-token cycle passes the checker's full specification. -/
theorem positionTest_of_token_cycle {r : ℕ} (hr : 0 < r)
    (q : ℕ) (hq : 1 < q) (hodd : Odd q)
    (L : List ℕ) (pos : Fin L.length → Fin r) (p : Fin r → ℕ)
    (hfactor : L.prod = 2 ^ r + 1)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = tokenMultiplier L pos i * p i)
    (hp : ∀ i, (p i).Prime) (hlarge : ∀ i, q < p i) :
    positionTest r q (tokenSpec L pos) = true := by
  apply positionTest_of_cycle hr q hq hodd (tokenSpec L pos) p (tokenMultiplier L pos)
  · exact coefficient_tokenSpec_mod q hq L pos
  · exact hrec
  · exact (prod_tokenMultiplier L pos).trans hfactor
  · exact hp
  · exact hlarge

/-- A real prime-token cycle also passes the shorter projected specification. -/
theorem positionTest_of_projected_token_cycle {r : ℕ} (hr : 0 < r)
    (q : ℕ) (hq : 1 < q) (hodd : Odd q)
    (L : List ℕ) (pos : Fin L.length → Fin r) (p : Fin r → ℕ)
    (hfactor : L.prod = 2 ^ r + 1)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = tokenMultiplier L pos i * p i)
    (hp : ∀ i, (p i).Prime) (hlarge : ∀ i, q < p i) :
    positionTest r q (projectedTokenSpec q L pos) = true := by
  unfold projectedTokenSpec
  rw [positionTest_filter_ne_one r q hq]
  exact positionTest_of_token_cycle hr q hq hodd L pos p hfactor hrec hp hlarge

end A245211New

/-!
# Excluding squarefree fixed points with 209 or 221 prime factors

The general machinery above (cycles of large primes, allocation of prime
tokens, and the modular position checker) is reused verbatim from the merged
proofs of the 65- and 69-factor cases. The rest is new, following the proof of
the counts 115, ..., 295 (step R2.H3.R1.H2.R1.H2.R1.H2.R1.H3).

For r = 209 and 221, three does not divide r, so 2^r + 1 has a single factor
three.  Rotating it to position zero, the cycle of primes modulo three is forced
(`mod3_cycle`): the multiplier at position one is 2 modulo 3 and every later
multiplier is 1 modulo 3.  Exactly three prime factors of 2^r + 1 are 2 modulo 3,
so one of them sits at position one and the other two share a position
(`pattern3`).  A single modular position test leaves one shared position in each
case (or none), after which small kernel-checked tables place the remaining
factors; the tables are split into ranges of 40 positions to keep memory low.
Large prime factors are certified with Lucas' test.
-/

namespace A245211New

/-- Modular exponentiation by repeated squaring, with a recursion budget. -/
def powModFuel (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then b * powModFuel m fuel (b * b % m) (e / 2) % m
    else powModFuel m fuel (b * b % m) (e / 2)

theorem powModFuel_eq (m : ℕ) :
    ∀ fuel b e : ℕ, e < 2 ^ fuel → powModFuel m fuel b e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [powModFuel]
  | succ fuel ih =>
    intro b e he
    have hhalf : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at he
      omega
    by_cases h0 : e = 0
    · subst h0
      simp [powModFuel]
    · have hsq : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, pow_mul, sq]
      by_cases h1 : e % 2 = 1
      · simp only [powModFuel, h0, h1, if_false, if_true, ih _ _ hhalf]
        rw [hsq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ']
        congr 2
        omega
      · simp only [powModFuel, h0, h1, if_false, ih _ _ hhalf]
        rw [hsq]
        congr 2
        omega

/-- Lucas' primality test, with the modular powers evaluated by `powModFuel`. -/
theorem prime_of_lucas (p a : ℕ) (L : List ℕ) (hp : 2 ≤ p) (hbound : p < 2 ^ 256)
    (hL : ∀ x ∈ L, x.Prime) (hprod : L.prod = p - 1)
    (h1 : powModFuel p 256 a (p - 1) = 1)
    (h2 : ∀ q ∈ L, powModFuel p 256 a ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [powModFuel_eq p 256 a (p - 1) (by omega)] at h1
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one]
  · intro q hq hqd heq
    have hmem : q ∈ L :=
      mem_list_primes_of_dvd_prod hq.prime (fun x hx => (hL x hx).prime) (hprod ▸ hqd)
    apply h2 q hmem
    rw [powModFuel_eq p 256 a ((p - 1) / q) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    have h := congrArg ZMod.val heq
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one'' (by omega)] at h
    exact h

theorem mod3_step (x y m : ℕ) (hxy : 2 * y + 1 = m * x) (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0) :
    (m % 3 = 0 → y % 3 = 1) ∧ (m % 3 = 1 → x % 3 = 2 ∧ y % 3 = 2) ∧
      (m % 3 = 2 → x % 3 = 1 ∧ y % 3 = 2) := by
  have e := congrArg (· % 3) hxy
  rw [Nat.mul_mod] at e
  have hm : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hx3 : x % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases hmv : m % 3 <;> interval_cases hxv : x % 3 <;> omega

theorem cycleNext_of_lt {r : ℕ} (k : ℕ) (hk : k + 1 < r) :
    cycleNext (⟨k, by omega⟩ : Fin r) = ⟨k + 1, hk⟩ := by
  apply Fin.ext
  simp [cycleNext, Nat.mod_eq_of_lt hk]

/-- With a single multiplier divisible by three, at position zero, the cycle of
primes modulo three is forced. -/
theorem mod3_cycle {r : ℕ} (hr : 3 ≤ r) (p m : Fin r → ℕ) (hp : ∀ i, p i % 3 ≠ 0)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = m i * p i)
    (h0 : m ⟨0, by omega⟩ % 3 = 0) (hne : ∀ i : Fin r, i.val ≠ 0 → m i % 3 ≠ 0) :
    m ⟨1, by omega⟩ % 3 = 2 ∧ ∀ i : Fin r, 2 ≤ i.val → m i % 3 = 1 := by
  have step := fun i => mod3_step (p i) (p (cycleNext i)) (m i) (hrec i) (hp i) (hp _)
  have hp1 : p ⟨1, by omega⟩ % 3 = 1 := by
    have := (step ⟨0, by omega⟩).1 h0
    rwa [cycleNext_of_lt 0 (by omega)] at this
  have hm1 : m ⟨1, by omega⟩ % 3 = 2 := by
    have hn := hne ⟨1, by omega⟩ (by simp)
    have hlt : m ⟨1, by omega⟩ % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have h1 := (step ⟨1, by omega⟩).2.1
    omega
  have hp2 : p ⟨2, by omega⟩ % 3 = 2 := by
    have := ((step ⟨1, by omega⟩).2.2 hm1).2
    rwa [cycleNext_of_lt 1 (by omega)] at this
  have hind : ∀ k : ℕ, ∀ hk : 2 + k < r, p ⟨2 + k, hk⟩ % 3 = 2 := by
    intro k
    induction k with
    | zero => intro hk; simpa using hp2
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hn := hne ⟨2 + k, by omega⟩ (by simp)
      have hlt : m ⟨2 + k, by omega⟩ % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have hs := step ⟨2 + k, by omega⟩
      rw [cycleNext_of_lt (2 + k) (by omega)] at hs
      have h2 := hs.2.2
      have h1 := hs.2.1
      have : m ⟨2 + k, by omega⟩ % 3 = 1 := by omega
      have := (h1 this).2
      simpa [Nat.add_assoc] using this
  refine ⟨hm1, fun i hi => ?_⟩
  have hpi : p i % 3 = 2 := by
    have := hind (i.val - 2) (by omega)
    have e : (⟨2 + (i.val - 2), by omega⟩ : Fin r) = i := by
      apply Fin.ext; simp; omega
    rwa [e] at this
  have hn := hne i (by omega)
  have hlt : m i % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have h2 := (step i).2.2
  omega

/-- A single factor that is 2 modulo 3 must sit at position one. -/
theorem pattern1 (t a : ℕ) (ht : t % 3 = 2)
    (H1 : coefficient 3 [(3, 0), (t, a)] 1 = 2) : a = 1 := by
  simp only [coefficient_cons, coefficient_nil] at H1
  by_contra ha
  simp [ha] at H1

/-- Of two factors that are 2 modulo 3, one sits at position one and the other at zero. -/
theorem pattern2 (t u a b : ℕ) (ht : t % 3 = 2) (hu : u % 3 = 2)
    (H1 : coefficient 3 [(3, 0), (t, a), (u, b)] 1 = 2)
    (Ha : 2 ≤ a → coefficient 3 [(3, 0), (t, a), (u, b)] a = 1)
    (Hb : 2 ≤ b → coefficient 3 [(3, 0), (t, a), (u, b)] b = 1) :
    (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  simp only [coefficient_cons, coefficient_nil] at H1 Ha Hb
  by_cases ha1 : a = 1 <;> by_cases hb1 : b = 1
  · exfalso; simp [ha1, hb1, ht, hu] at H1
  · refine Or.inl ⟨ha1, ?_⟩
    by_contra hb0
    have hb2 : 2 ≤ b := by omega
    have h := Hb hb2
    have e1 : ¬ (0 = b) := by omega
    have e2 : ¬ (a = b) := by omega
    simp [e1, e2, hu] at h
  · refine Or.inr ⟨?_, hb1⟩
    by_contra ha0
    have ha2 : 2 ≤ a := by omega
    have h := Ha ha2
    have e1 : ¬ (0 = a) := by omega
    have e2 : ¬ (b = a) := by omega
    simp [e1, e2, ht] at h
  · exfalso; simp [ha1, hb1] at H1

/-- Of three factors that are 2 modulo 3, one sits at position one and the other two share a position. -/
theorem pattern3 (t u v a b c : ℕ) (ht : t % 3 = 2) (hu : u % 3 = 2) (hv : v % 3 = 2)
    (H1 : coefficient 3 [(3, 0), (t, a), (u, b), (v, c)] 1 = 2)
    (Ha : 2 ≤ a → coefficient 3 [(3, 0), (t, a), (u, b), (v, c)] a = 1)
    (Hb : 2 ≤ b → coefficient 3 [(3, 0), (t, a), (u, b), (v, c)] b = 1)
    (Hc : 2 ≤ c → coefficient 3 [(3, 0), (t, a), (u, b), (v, c)] c = 1) :
    (a = 1 ∧ b = c) ∨ (b = 1 ∧ a = c) ∨ (c = 1 ∧ a = b) := by
  simp only [coefficient_cons, coefficient_nil] at H1 Ha Hb Hc
  by_cases ha1 : a = 1 <;> by_cases hb1 : b = 1 <;> by_cases hc1 : c = 1
  · exact Or.inl ⟨ha1, by omega⟩
  · exfalso; simp [ha1, hb1, hc1, ht, hu, hv] at H1
  · exfalso; simp [ha1, hb1, hc1, ht, hu, hv] at H1
  · refine Or.inl ⟨ha1, ?_⟩
    by_contra hbc
    by_cases hb2 : 2 ≤ b
    · have h := Hb hb2
      have e1 : ¬ (0 = b) := by omega
      have e2 : ¬ (1 = b) := by omega
      have e3 : ¬ (c = b) := fun h => hbc h.symm
      simp [ha1, e1, e2, e3, hu] at h
    · by_cases hc2 : 2 ≤ c
      · have h := Hc hc2
        have e1 : ¬ (0 = c) := by omega
        have e2 : ¬ (1 = c) := by omega
        have e3 : ¬ (b = c) := hbc
        simp [ha1, e1, e2, e3, hv] at h
      · omega
  · exfalso; simp [ha1, hb1, hc1, ht, hu, hv] at H1
  · refine Or.inr (Or.inl ⟨hb1, ?_⟩)
    by_contra hac
    by_cases ha2 : 2 ≤ a
    · have h := Ha ha2
      have e1 : ¬ (0 = a) := by omega
      have e2 : ¬ (1 = a) := by omega
      have e3 : ¬ (c = a) := fun h => hac h.symm
      simp [hb1, e1, e2, e3, ht] at h
    · by_cases hc2 : 2 ≤ c
      · have h := Hc hc2
        have e1 : ¬ (0 = c) := by omega
        have e2 : ¬ (1 = c) := by omega
        have e3 : ¬ (a = c) := hac
        simp [hb1, e1, e2, e3, hv] at h
      · omega
  · refine Or.inr (Or.inr ⟨hc1, ?_⟩)
    by_contra hab
    by_cases ha2 : 2 ≤ a
    · have h := Ha ha2
      have e1 : ¬ (0 = a) := by omega
      have e2 : ¬ (1 = a) := by omega
      have e3 : ¬ (b = a) := fun h => hab h.symm
      simp [hc1, e1, e2, e3, ht] at h
    · by_cases hb2 : 2 ≤ b
      · have h := Hb hb2
        have e1 : ¬ (0 = b) := by omega
        have e2 : ¬ (1 = b) := by omega
        have e3 : ¬ (a = b) := hab
        simp [hc1, e1, e2, e3, hu] at h
      · omega
  · exfalso; simp [ha1, hb1, hc1] at H1

set_option maxRecDepth 100000 in
theorem prime_3410623284654639440707 : Nat.Prime 3410623284654639440707 :=
  prime_of_lucas 3410623284654639440707 5 [2, 3, 11, 19, 3331, 9901, 25523, 3231103] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_20828694217 : Nat.Prime 20828694217 :=
  prime_of_lucas 20828694217 10 [2, 2, 2, 3, 11, 19, 479, 8669] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_1607792018780394024095514317003 : Nat.Prime 1607792018780394024095514317003 :=
  prime_of_lucas 1607792018780394024095514317003 7 [2, 11, 19, 29, 59, 1203457, 89683171, 20828694217] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> first | exact prime_20828694217 | norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_4714692062809 : Nat.Prime 4714692062809 :=
  prime_of_lucas 4714692062809 23 [2, 2, 2, 3, 7, 13, 17, 317, 509, 787] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_33093238313 : Nat.Prime 33093238313 :=
  prime_of_lucas 33093238313 3 [2, 2, 2, 211, 19604999] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_198559429879 : Nat.Prime 198559429879 :=
  prime_of_lucas 198559429879 3 [2, 3, 33093238313] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> first | exact prime_33093238313 | norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_30517710531268447073 : Nat.Prime 30517710531268447073 :=
  prime_of_lucas 30517710531268447073 3 [2, 2, 2, 2, 2, 23, 2797, 547747, 27064603] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_224915526615448454928011 : Nat.Prime 224915526615448454928011 :=
  prime_of_lucas 224915526615448454928011 2 [2, 5, 11, 67, 30517710531268447073] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> first | exact prime_30517710531268447073 | norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_100312324870490010897892907 : Nat.Prime 100312324870490010897892907 :=
  prime_of_lucas 100312324870490010897892907 2 [2, 223, 224915526615448454928011] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> first | exact prime_224915526615448454928011 | norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem prime_4507513575406446515845401458366741487526913 : Nat.Prime 4507513575406446515845401458366741487526913 :=
  prime_of_lucas 4507513575406446515845401458366741487526913 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 17, 198559429879, 100312324870490010897892907] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> first | exact prime_198559429879 | exact prime_100312324870490010897892907 | norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

abbrev factors209 : List Nat := [3, 419, 683, 174763, 3410623284654639440707, 1607792018780394024095514317003]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_pat0_0 :
    ∀ j : Fin 209, 0 ≤ j.val → j.val < 40 → positionTest 209 19 [(3, 0), (683, j.val)] = true → j.val = 9 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_pat0_1 :
    ∀ j : Fin 209, 40 ≤ j.val → j.val < 80 → positionTest 209 19 [(3, 0), (683, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_pat0_2 :
    ∀ j : Fin 209, 80 ≤ j.val → j.val < 120 → positionTest 209 19 [(3, 0), (683, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_pat0_3 :
    ∀ j : Fin 209, 120 ≤ j.val → j.val < 160 → positionTest 209 19 [(3, 0), (683, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_pat0_4 :
    ∀ j : Fin 209, 160 ≤ j.val → j.val < 200 → positionTest 209 19 [(3, 0), (683, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_pat0_5 :
    ∀ j : Fin 209, 200 ≤ j.val → j.val < 209 → positionTest 209 19 [(3, 0), (683, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_0_9_0 :
    ∀ x3 : Fin 209, 0 ≤ x3.val → x3.val < 40 →
    positionTest 209 11 [(3, 0), (174763, x3.val)] = true →
    x3.val = 1 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_0_9_1 :
    ∀ x4 : Fin 209, 0 ≤ x4.val → x4.val < 40 →
    positionTest 209 5 [(3, 0), (419, 1), (683, 9), (174763, 1), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 9)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_0_9_2 :
    ∀ x4 : Fin 209, 40 ≤ x4.val → x4.val < 80 →
    positionTest 209 5 [(3, 0), (419, 1), (683, 9), (174763, 1), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 9)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_0_9_3 :
    ∀ x4 : Fin 209, 80 ≤ x4.val → x4.val < 120 →
    positionTest 209 5 [(3, 0), (419, 1), (683, 9), (174763, 1), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 9)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_0_9_4 :
    ∀ x4 : Fin 209, 120 ≤ x4.val → x4.val < 160 →
    positionTest 209 5 [(3, 0), (419, 1), (683, 9), (174763, 1), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 9)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_0_9_5 :
    ∀ x4 : Fin 209, 160 ≤ x4.val → x4.val < 200 →
    positionTest 209 5 [(3, 0), (419, 1), (683, 9), (174763, 1), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 9)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_0_9_6 :
    ∀ x4 : Fin 209, 200 ≤ x4.val → x4.val < 209 →
    positionTest 209 5 [(3, 0), (419, 1), (683, 9), (174763, 1), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 9)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_0_9_7 :
    ∀ x3 : Fin 209, 40 ≤ x3.val → x3.val < 80 →
    positionTest 209 11 [(3, 0), (174763, x3.val)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_0_9_8 :
    ∀ x3 : Fin 209, 80 ≤ x3.val → x3.val < 120 →
    positionTest 209 11 [(3, 0), (174763, x3.val)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_0_9_9 :
    ∀ x3 : Fin 209, 120 ≤ x3.val → x3.val < 160 →
    positionTest 209 11 [(3, 0), (174763, x3.val)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_0_9_10 :
    ∀ x3 : Fin 209, 160 ≤ x3.val → x3.val < 200 →
    positionTest 209 11 [(3, 0), (174763, x3.val)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_0_9_11 :
    ∀ x3 : Fin 209, 200 ≤ x3.val → x3.val < 209 →
    positionTest 209 11 [(3, 0), (174763, x3.val)] = true →
    x3.val = 203 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_0_9_12 :
    ∀ x4 : Fin 209, 0 ≤ x4.val → x4.val < 40 →
    positionTest 209 5 [(3, 0), (419, 1), (683, 9), (174763, 203), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 9)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_0_9_13 :
    ∀ x4 : Fin 209, 40 ≤ x4.val → x4.val < 80 →
    positionTest 209 5 [(3, 0), (419, 1), (683, 9), (174763, 203), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 9)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_0_9_14 :
    ∀ x4 : Fin 209, 80 ≤ x4.val → x4.val < 120 →
    positionTest 209 5 [(3, 0), (419, 1), (683, 9), (174763, 203), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 9)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_0_9_15 :
    ∀ x4 : Fin 209, 120 ≤ x4.val → x4.val < 160 →
    positionTest 209 5 [(3, 0), (419, 1), (683, 9), (174763, 203), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 9)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_0_9_16 :
    ∀ x4 : Fin 209, 160 ≤ x4.val → x4.val < 200 →
    positionTest 209 5 [(3, 0), (419, 1), (683, 9), (174763, 203), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 9)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_0_9_17 :
    ∀ x4 : Fin 209, 200 ≤ x4.val → x4.val < 209 →
    positionTest 209 5 [(3, 0), (419, 1), (683, 9), (174763, 203), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 9)] = true →
    False := by
  decide +kernel

private theorem count209_0_9 :
    ∀ x3 : Fin 209, positionTest 209 11 [(3, 0), (174763, x3.val)] = true →
    ∀ x4 : Fin 209, positionTest 209 5 [(3, 0), (419, 1), (683, 9), (174763, x3.val), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 9)] = true → False := by
  intro x3 t0_0
  have hc : (0 ≤ x3.val ∧ x3.val < 40) ∨ (40 ≤ x3.val ∧ x3.val < 80) ∨ (80 ≤ x3.val ∧ x3.val < 120) ∨ (120 ≤ x3.val ∧ x3.val < 160) ∨ (160 ≤ x3.val ∧ x3.val < 200) ∨ (200 ≤ x3.val ∧ x3.val < 209) := by
    have := x3.isLt
    omega
  rcases hc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · rcases c209_0_9_0 x3 hlo hhi t0_0 with h0
    · try rw [h0]
      intro x4 t1_0
      have hc : (0 ≤ x4.val ∧ x4.val < 40) ∨ (40 ≤ x4.val ∧ x4.val < 80) ∨ (80 ≤ x4.val ∧ x4.val < 120) ∨ (120 ≤ x4.val ∧ x4.val < 160) ∨ (160 ≤ x4.val ∧ x4.val < 200) ∨ (200 ≤ x4.val ∧ x4.val < 209) := by
        have := x4.isLt
        omega
      rcases hc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · exact (c209_0_9_1 x4 hlo hhi t1_0).elim
      · exact (c209_0_9_2 x4 hlo hhi t1_0).elim
      · exact (c209_0_9_3 x4 hlo hhi t1_0).elim
      · exact (c209_0_9_4 x4 hlo hhi t1_0).elim
      · exact (c209_0_9_5 x4 hlo hhi t1_0).elim
      · exact (c209_0_9_6 x4 hlo hhi t1_0).elim
  · exact (c209_0_9_7 x3 hlo hhi t0_0).elim
  · exact (c209_0_9_8 x3 hlo hhi t0_0).elim
  · exact (c209_0_9_9 x3 hlo hhi t0_0).elim
  · exact (c209_0_9_10 x3 hlo hhi t0_0).elim
  · rcases c209_0_9_11 x3 hlo hhi t0_0 with h0
    · try rw [h0]
      intro x4 t1_0
      have hc : (0 ≤ x4.val ∧ x4.val < 40) ∨ (40 ≤ x4.val ∧ x4.val < 80) ∨ (80 ≤ x4.val ∧ x4.val < 120) ∨ (120 ≤ x4.val ∧ x4.val < 160) ∨ (160 ≤ x4.val ∧ x4.val < 200) ∨ (200 ≤ x4.val ∧ x4.val < 209) := by
        have := x4.isLt
        omega
      rcases hc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · exact (c209_0_9_12 x4 hlo hhi t1_0).elim
      · exact (c209_0_9_13 x4 hlo hhi t1_0).elim
      · exact (c209_0_9_14 x4 hlo hhi t1_0).elim
      · exact (c209_0_9_15 x4 hlo hhi t1_0).elim
      · exact (c209_0_9_16 x4 hlo hhi t1_0).elim
      · exact (c209_0_9_17 x4 hlo hhi t1_0).elim

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_pat1_0 :
    ∀ j : Fin 209, 0 ≤ j.val → j.val < 40 → positionTest 209 19 [(3, 0), (683, 1)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_pat1_1 :
    ∀ j : Fin 209, 40 ≤ j.val → j.val < 80 → positionTest 209 19 [(3, 0), (683, 1)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_pat1_2 :
    ∀ j : Fin 209, 80 ≤ j.val → j.val < 120 → positionTest 209 19 [(3, 0), (683, 1)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_pat1_3 :
    ∀ j : Fin 209, 120 ≤ j.val → j.val < 160 → positionTest 209 19 [(3, 0), (683, 1)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_pat1_4 :
    ∀ j : Fin 209, 160 ≤ j.val → j.val < 200 → positionTest 209 19 [(3, 0), (683, 1)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_pat1_5 :
    ∀ j : Fin 209, 200 ≤ j.val → j.val < 209 → positionTest 209 19 [(3, 0), (683, 1)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_pat2_0 :
    ∀ j : Fin 209, 0 ≤ j.val → j.val < 40 → positionTest 209 19 [(3, 0), (683, j.val)] = true → j.val = 9 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_pat2_1 :
    ∀ j : Fin 209, 40 ≤ j.val → j.val < 80 → positionTest 209 19 [(3, 0), (683, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_pat2_2 :
    ∀ j : Fin 209, 80 ≤ j.val → j.val < 120 → positionTest 209 19 [(3, 0), (683, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_pat2_3 :
    ∀ j : Fin 209, 120 ≤ j.val → j.val < 160 → positionTest 209 19 [(3, 0), (683, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_pat2_4 :
    ∀ j : Fin 209, 160 ≤ j.val → j.val < 200 → positionTest 209 19 [(3, 0), (683, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_pat2_5 :
    ∀ j : Fin 209, 200 ≤ j.val → j.val < 209 → positionTest 209 19 [(3, 0), (683, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_2_9_0 :
    ∀ x3 : Fin 209, 0 ≤ x3.val → x3.val < 40 →
    positionTest 209 11 [(3, 0), (174763, x3.val)] = true →
    x3.val = 1 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_2_9_1 :
    ∀ x4 : Fin 209, 0 ≤ x4.val → x4.val < 40 →
    positionTest 209 5 [(3, 0), (419, 9), (683, 9), (174763, 1), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_2_9_2 :
    ∀ x4 : Fin 209, 40 ≤ x4.val → x4.val < 80 →
    positionTest 209 5 [(3, 0), (419, 9), (683, 9), (174763, 1), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_2_9_3 :
    ∀ x4 : Fin 209, 80 ≤ x4.val → x4.val < 120 →
    positionTest 209 5 [(3, 0), (419, 9), (683, 9), (174763, 1), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_2_9_4 :
    ∀ x4 : Fin 209, 120 ≤ x4.val → x4.val < 160 →
    positionTest 209 5 [(3, 0), (419, 9), (683, 9), (174763, 1), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_2_9_5 :
    ∀ x4 : Fin 209, 160 ≤ x4.val → x4.val < 200 →
    positionTest 209 5 [(3, 0), (419, 9), (683, 9), (174763, 1), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_2_9_6 :
    ∀ x4 : Fin 209, 200 ≤ x4.val → x4.val < 209 →
    positionTest 209 5 [(3, 0), (419, 9), (683, 9), (174763, 1), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_2_9_7 :
    ∀ x3 : Fin 209, 40 ≤ x3.val → x3.val < 80 →
    positionTest 209 11 [(3, 0), (174763, x3.val)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_2_9_8 :
    ∀ x3 : Fin 209, 80 ≤ x3.val → x3.val < 120 →
    positionTest 209 11 [(3, 0), (174763, x3.val)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_2_9_9 :
    ∀ x3 : Fin 209, 120 ≤ x3.val → x3.val < 160 →
    positionTest 209 11 [(3, 0), (174763, x3.val)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_2_9_10 :
    ∀ x3 : Fin 209, 160 ≤ x3.val → x3.val < 200 →
    positionTest 209 11 [(3, 0), (174763, x3.val)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_2_9_11 :
    ∀ x3 : Fin 209, 200 ≤ x3.val → x3.val < 209 →
    positionTest 209 11 [(3, 0), (174763, x3.val)] = true →
    x3.val = 203 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_2_9_12 :
    ∀ x4 : Fin 209, 0 ≤ x4.val → x4.val < 40 →
    positionTest 209 5 [(3, 0), (419, 9), (683, 9), (174763, 203), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_2_9_13 :
    ∀ x4 : Fin 209, 40 ≤ x4.val → x4.val < 80 →
    positionTest 209 5 [(3, 0), (419, 9), (683, 9), (174763, 203), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_2_9_14 :
    ∀ x4 : Fin 209, 80 ≤ x4.val → x4.val < 120 →
    positionTest 209 5 [(3, 0), (419, 9), (683, 9), (174763, 203), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_2_9_15 :
    ∀ x4 : Fin 209, 120 ≤ x4.val → x4.val < 160 →
    positionTest 209 5 [(3, 0), (419, 9), (683, 9), (174763, 203), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_2_9_16 :
    ∀ x4 : Fin 209, 160 ≤ x4.val → x4.val < 200 →
    positionTest 209 5 [(3, 0), (419, 9), (683, 9), (174763, 203), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c209_2_9_17 :
    ∀ x4 : Fin 209, 200 ≤ x4.val → x4.val < 209 →
    positionTest 209 5 [(3, 0), (419, 9), (683, 9), (174763, 203), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 1)] = true →
    False := by
  decide +kernel

private theorem count209_2_9 :
    ∀ x3 : Fin 209, positionTest 209 11 [(3, 0), (174763, x3.val)] = true →
    ∀ x4 : Fin 209, positionTest 209 5 [(3, 0), (419, 9), (683, 9), (174763, x3.val), (3410623284654639440707, x4.val), (1607792018780394024095514317003, 1)] = true → False := by
  intro x3 t0_0
  have hc : (0 ≤ x3.val ∧ x3.val < 40) ∨ (40 ≤ x3.val ∧ x3.val < 80) ∨ (80 ≤ x3.val ∧ x3.val < 120) ∨ (120 ≤ x3.val ∧ x3.val < 160) ∨ (160 ≤ x3.val ∧ x3.val < 200) ∨ (200 ≤ x3.val ∧ x3.val < 209) := by
    have := x3.isLt
    omega
  rcases hc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · rcases c209_2_9_0 x3 hlo hhi t0_0 with h0
    · try rw [h0]
      intro x4 t1_0
      have hc : (0 ≤ x4.val ∧ x4.val < 40) ∨ (40 ≤ x4.val ∧ x4.val < 80) ∨ (80 ≤ x4.val ∧ x4.val < 120) ∨ (120 ≤ x4.val ∧ x4.val < 160) ∨ (160 ≤ x4.val ∧ x4.val < 200) ∨ (200 ≤ x4.val ∧ x4.val < 209) := by
        have := x4.isLt
        omega
      rcases hc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · exact (c209_2_9_1 x4 hlo hhi t1_0).elim
      · exact (c209_2_9_2 x4 hlo hhi t1_0).elim
      · exact (c209_2_9_3 x4 hlo hhi t1_0).elim
      · exact (c209_2_9_4 x4 hlo hhi t1_0).elim
      · exact (c209_2_9_5 x4 hlo hhi t1_0).elim
      · exact (c209_2_9_6 x4 hlo hhi t1_0).elim
  · exact (c209_2_9_7 x3 hlo hhi t0_0).elim
  · exact (c209_2_9_8 x3 hlo hhi t0_0).elim
  · exact (c209_2_9_9 x3 hlo hhi t0_0).elim
  · exact (c209_2_9_10 x3 hlo hhi t0_0).elim
  · rcases c209_2_9_11 x3 hlo hhi t0_0 with h0
    · try rw [h0]
      intro x4 t1_0
      have hc : (0 ≤ x4.val ∧ x4.val < 40) ∨ (40 ≤ x4.val ∧ x4.val < 80) ∨ (80 ≤ x4.val ∧ x4.val < 120) ∨ (120 ≤ x4.val ∧ x4.val < 160) ∨ (160 ≤ x4.val ∧ x4.val < 200) ∨ (200 ≤ x4.val ∧ x4.val < 209) := by
        have := x4.isLt
        omega
      rcases hc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · exact (c209_2_9_12 x4 hlo hhi t1_0).elim
      · exact (c209_2_9_13 x4 hlo hhi t1_0).elim
      · exact (c209_2_9_14 x4 hlo hhi t1_0).elim
      · exact (c209_2_9_15 x4 hlo hhi t1_0).elim
      · exact (c209_2_9_16 x4 hlo hhi t1_0).elim
      · exact (c209_2_9_17 x4 hlo hhi t1_0).elim

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_fixed_count209 {n : Nat} (hs : Squarefree n)
    (hr : n.primeFactors.card = 209) : OeisA245211.a n ≠ n := by
  intro ha
  have hprime : ∀ q ∈ factors209, Nat.Prime q := by
    intro q hq
    fin_cases hq <;> first | exact prime_3410623284654639440707 | exact prime_1607792018780394024095514317003 | norm_num
  have hfactor : factors209.prod = 2 ^ 209 + 1 := by
    decide +kernel
  obtain ⟨pos, p, hzero, hp, hrec⟩ :=
    squarefree_token_cycle hs ha hr (by decide)
      factors209 hprime hfactor (0 : Fin 6)
  have hlarge (q : Nat) (hq : q ≤ 19) (i : Fin 209) : q < p i :=
    lt_of_le_of_lt hq (lt_trans (by decide +kernel : (19 : Nat) < 2 ^ (209 - 1)) (hp i).2)
  have hspec : tokenSpec factors209 pos = [(3, 0), (419, (pos 1).val), (683, (pos 2).val), (174763, (pos 3).val), (3410623284654639440707, (pos 4).val), (1607792018780394024095514317003, (pos 5).val)] := by
    have hunfold : tokenSpec factors209 pos = [(3, (pos 0).val), (419, (pos 1).val), (683, (pos 2).val), (174763, (pos 3).val), (3410623284654639440707, (pos 4).val), (1607792018780394024095514317003, (pos 5).val)] := rfl
    rw [hunfold, hzero]
    rfl
  have h3spec : projectedTokenSpec 3 factors209 pos = [(3, 0), (419, (pos 1).val), (683, (pos 2).val), (1607792018780394024095514317003, (pos 5).val)] := by
    change (tokenSpec factors209 pos).filter
      (fun tp => decide (tp.1 % 3 ≠ 1)) = _
    rw [hspec]
    norm_num [List.filter_cons, List.filter_nil]
  have hcoef : ∀ i : Fin 209, coefficient 3 [(3, 0), (419, (pos 1).val), (683, (pos 2).val), (1607792018780394024095514317003, (pos 5).val)] i.val =
      tokenMultiplier factors209 pos i % 3 := by
    intro i
    rw [← h3spec]
    exact coefficient_projectedTokenSpec 3 (by norm_num) factors209 pos i
  have hp3 : ∀ i, p i % 3 ≠ 0 := by
    intro i h
    have hd : 3 ∣ p i := Nat.dvd_of_mod_eq_zero h
    have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp i).1).1 hd
    have hbig := (hp i).2
    rw [← h3] at hbig
    exact absurd hbig (by decide +kernel)
  have h0 : tokenMultiplier factors209 pos ⟨0, by norm_num⟩ % 3 = 0 := by
    rw [← hcoef ⟨0, by norm_num⟩]
    simp only [coefficient_cons, coefficient_nil, Fin.val_mk, if_true]
    norm_num
  have hne : ∀ i : Fin 209, i.val ≠ 0 → tokenMultiplier factors209 pos i % 3 ≠ 0 := by
    intro i hi
    rw [← hcoef i]
    have hi' : ¬ (0 = i.val) := fun h => hi h.symm
    simp only [coefficient_cons, coefficient_nil, hi', if_false]
    split_ifs <;> norm_num
  obtain ⟨hm1, hmi⟩ := mod3_cycle (by norm_num) p (tokenMultiplier factors209 pos) hp3 hrec h0 hne
  have H1 : coefficient 3 [(3, 0), (419, (pos 1).val), (683, (pos 2).val), (1607792018780394024095514317003, (pos 5).val)] 1 = 2 := by
    have := hcoef ⟨1, by norm_num⟩
    rw [hm1] at this
    exact this
  have Hx1 : 2 ≤ (pos 1).val → coefficient 3 [(3, 0), (419, (pos 1).val), (683, (pos 2).val), (1607792018780394024095514317003, (pos 5).val)] (pos 1).val = 1 := by
    intro h
    rw [hcoef (pos 1)]
    exact hmi _ h
  have Hx2 : 2 ≤ (pos 2).val → coefficient 3 [(3, 0), (419, (pos 1).val), (683, (pos 2).val), (1607792018780394024095514317003, (pos 5).val)] (pos 2).val = 1 := by
    intro h
    rw [hcoef (pos 2)]
    exact hmi _ h
  have Hx5 : 2 ≤ (pos 5).val → coefficient 3 [(3, 0), (419, (pos 1).val), (683, (pos 2).val), (1607792018780394024095514317003, (pos 5).val)] (pos 5).val = 1 := by
    intro h
    rw [hcoef (pos 5)]
    exact hmi _ h
  have hpat := pattern3 419 683 1607792018780394024095514317003 _ _ _ (by norm_num) (by norm_num) (by norm_num) H1 Hx1 Hx2 Hx5
  have t0 := positionTest_of_projected_token_cycle (by decide)
    19 (by decide) (by decide) factors209 pos p hfactor hrec
      (fun i => (hp i).1) (hlarge 19 (by norm_num))
  have ht0 : projectedTokenSpec 19 factors209 pos = [(3, 0), (683, (pos 2).val)] := by
    change (tokenSpec factors209 pos).filter
      (fun tp => decide (tp.1 % 19 ≠ 1)) = _
    rw [hspec]
    norm_num [List.filter_cons, List.filter_nil]
  rw [ht0] at t0
  have t1 := positionTest_of_projected_token_cycle (by decide)
    11 (by decide) (by decide) factors209 pos p hfactor hrec
      (fun i => (hp i).1) (hlarge 11 (by norm_num))
  have ht1 : projectedTokenSpec 11 factors209 pos = [(3, 0), (174763, (pos 3).val)] := by
    change (tokenSpec factors209 pos).filter
      (fun tp => decide (tp.1 % 11 ≠ 1)) = _
    rw [hspec]
    norm_num [List.filter_cons, List.filter_nil]
  rw [ht1] at t1
  have t2 := positionTest_of_token_cycle (by decide)
    5 (by decide) (by decide) factors209 pos p hfactor hrec
      (fun i => (hp i).1) (hlarge 5 (by norm_num))
  rw [hspec] at t2
  rcases hpat with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · try rw [h1] at t0
    try rw [← h2] at t0
    try rw [h1] at t1
    try rw [← h2] at t1
    try rw [h1] at t2
    try rw [← h2] at t2
    have hc : (0 ≤ (pos 2).val ∧ (pos 2).val < 40) ∨ (40 ≤ (pos 2).val ∧ (pos 2).val < 80) ∨ (80 ≤ (pos 2).val ∧ (pos 2).val < 120) ∨ (120 ≤ (pos 2).val ∧ (pos 2).val < 160) ∨ (160 ≤ (pos 2).val ∧ (pos 2).val < 200) ∨ (200 ≤ (pos 2).val ∧ (pos 2).val < 209) := by
      have := (pos 2).isLt
      omega
    rcases hc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · rcases c209_pat0_0 (pos 2) hlo hhi t0 with hj
      · try rw [hj] at t0
        try rw [hj] at t1
        try rw [hj] at t2
        exact count209_0_9 (pos 3) t1 (pos 4) t2
    · exact (c209_pat0_1 (pos 2) hlo hhi t0).elim
    · exact (c209_pat0_2 (pos 2) hlo hhi t0).elim
    · exact (c209_pat0_3 (pos 2) hlo hhi t0).elim
    · exact (c209_pat0_4 (pos 2) hlo hhi t0).elim
    · exact (c209_pat0_5 (pos 2) hlo hhi t0).elim
  · try rw [h1] at t0
    try rw [← h2] at t0
    try rw [h1] at t1
    try rw [← h2] at t1
    try rw [h1] at t2
    try rw [← h2] at t2
    have hc : (0 ≤ (pos 1).val ∧ (pos 1).val < 40) ∨ (40 ≤ (pos 1).val ∧ (pos 1).val < 80) ∨ (80 ≤ (pos 1).val ∧ (pos 1).val < 120) ∨ (120 ≤ (pos 1).val ∧ (pos 1).val < 160) ∨ (160 ≤ (pos 1).val ∧ (pos 1).val < 200) ∨ (200 ≤ (pos 1).val ∧ (pos 1).val < 209) := by
      have := (pos 1).isLt
      omega
    rcases hc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact (c209_pat1_0 (pos 1) hlo hhi t0).elim
    · exact (c209_pat1_1 (pos 1) hlo hhi t0).elim
    · exact (c209_pat1_2 (pos 1) hlo hhi t0).elim
    · exact (c209_pat1_3 (pos 1) hlo hhi t0).elim
    · exact (c209_pat1_4 (pos 1) hlo hhi t0).elim
    · exact (c209_pat1_5 (pos 1) hlo hhi t0).elim
  · try rw [h1] at t0
    try rw [h2] at t0
    try rw [h1] at t1
    try rw [h2] at t1
    try rw [h1] at t2
    try rw [h2] at t2
    have hc : (0 ≤ (pos 2).val ∧ (pos 2).val < 40) ∨ (40 ≤ (pos 2).val ∧ (pos 2).val < 80) ∨ (80 ≤ (pos 2).val ∧ (pos 2).val < 120) ∨ (120 ≤ (pos 2).val ∧ (pos 2).val < 160) ∨ (160 ≤ (pos 2).val ∧ (pos 2).val < 200) ∨ (200 ≤ (pos 2).val ∧ (pos 2).val < 209) := by
      have := (pos 2).isLt
      omega
    rcases hc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · rcases c209_pat2_0 (pos 2) hlo hhi t0 with hj
      · try rw [hj] at t0
        try rw [hj] at t1
        try rw [hj] at t2
        exact count209_2_9 (pos 3) t1 (pos 4) t2
    · exact (c209_pat2_1 (pos 2) hlo hhi t0).elim
    · exact (c209_pat2_2 (pos 2) hlo hhi t0).elim
    · exact (c209_pat2_3 (pos 2) hlo hhi t0).elim
    · exact (c209_pat2_4 (pos 2) hlo hhi t0).elim
    · exact (c209_pat2_5 (pos 2) hlo hhi t0).elim

abbrev factors221 : List Nat := [3, 443, 2731, 43691, 4714692062809, 4507513575406446515845401458366741487526913]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_pat0_0 :
    ∀ j : Fin 221, 0 ≤ j.val → j.val < 40 → positionTest 221 7 [(3, 0), (443, 1), (43691, j.val), (4507513575406446515845401458366741487526913, j.val)] = true → positionTest 221 13 [(3, 0), (43691, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_pat0_1 :
    ∀ j : Fin 221, 40 ≤ j.val → j.val < 80 → positionTest 221 7 [(3, 0), (443, 1), (43691, j.val), (4507513575406446515845401458366741487526913, j.val)] = true → positionTest 221 13 [(3, 0), (43691, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_pat0_2 :
    ∀ j : Fin 221, 80 ≤ j.val → j.val < 120 → positionTest 221 7 [(3, 0), (443, 1), (43691, j.val), (4507513575406446515845401458366741487526913, j.val)] = true → positionTest 221 13 [(3, 0), (43691, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_pat0_3 :
    ∀ j : Fin 221, 120 ≤ j.val → j.val < 160 → positionTest 221 7 [(3, 0), (443, 1), (43691, j.val), (4507513575406446515845401458366741487526913, j.val)] = true → positionTest 221 13 [(3, 0), (43691, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_pat0_4 :
    ∀ j : Fin 221, 160 ≤ j.val → j.val < 200 → positionTest 221 7 [(3, 0), (443, 1), (43691, j.val), (4507513575406446515845401458366741487526913, j.val)] = true → positionTest 221 13 [(3, 0), (43691, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_pat0_5 :
    ∀ j : Fin 221, 200 ≤ j.val → j.val < 221 → positionTest 221 7 [(3, 0), (443, 1), (43691, j.val), (4507513575406446515845401458366741487526913, j.val)] = true → positionTest 221 13 [(3, 0), (43691, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_pat1_0 :
    ∀ j : Fin 221, 0 ≤ j.val → j.val < 40 → positionTest 221 7 [(3, 0), (443, j.val), (43691, 1), (4507513575406446515845401458366741487526913, j.val)] = true → positionTest 221 13 [(3, 0), (43691, 1)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_pat1_1 :
    ∀ j : Fin 221, 40 ≤ j.val → j.val < 80 → positionTest 221 7 [(3, 0), (443, j.val), (43691, 1), (4507513575406446515845401458366741487526913, j.val)] = true → positionTest 221 13 [(3, 0), (43691, 1)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_pat1_2 :
    ∀ j : Fin 221, 80 ≤ j.val → j.val < 120 → positionTest 221 7 [(3, 0), (443, j.val), (43691, 1), (4507513575406446515845401458366741487526913, j.val)] = true → positionTest 221 13 [(3, 0), (43691, 1)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_pat1_3 :
    ∀ j : Fin 221, 120 ≤ j.val → j.val < 160 → positionTest 221 7 [(3, 0), (443, j.val), (43691, 1), (4507513575406446515845401458366741487526913, j.val)] = true → positionTest 221 13 [(3, 0), (43691, 1)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_pat1_4 :
    ∀ j : Fin 221, 160 ≤ j.val → j.val < 200 → positionTest 221 7 [(3, 0), (443, j.val), (43691, 1), (4507513575406446515845401458366741487526913, j.val)] = true → positionTest 221 13 [(3, 0), (43691, 1)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_pat1_5 :
    ∀ j : Fin 221, 200 ≤ j.val → j.val < 221 → positionTest 221 7 [(3, 0), (443, j.val), (43691, 1), (4507513575406446515845401458366741487526913, j.val)] = true → positionTest 221 13 [(3, 0), (43691, 1)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_pat2_0 :
    ∀ j : Fin 221, 0 ≤ j.val → j.val < 40 → positionTest 221 7 [(3, 0), (443, j.val), (43691, j.val), (4507513575406446515845401458366741487526913, 1)] = true → positionTest 221 13 [(3, 0), (43691, j.val)] = true → j.val = 4 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_pat2_1 :
    ∀ j : Fin 221, 40 ≤ j.val → j.val < 80 → positionTest 221 7 [(3, 0), (443, j.val), (43691, j.val), (4507513575406446515845401458366741487526913, 1)] = true → positionTest 221 13 [(3, 0), (43691, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_pat2_2 :
    ∀ j : Fin 221, 80 ≤ j.val → j.val < 120 → positionTest 221 7 [(3, 0), (443, j.val), (43691, j.val), (4507513575406446515845401458366741487526913, 1)] = true → positionTest 221 13 [(3, 0), (43691, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_pat2_3 :
    ∀ j : Fin 221, 120 ≤ j.val → j.val < 160 → positionTest 221 7 [(3, 0), (443, j.val), (43691, j.val), (4507513575406446515845401458366741487526913, 1)] = true → positionTest 221 13 [(3, 0), (43691, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_pat2_4 :
    ∀ j : Fin 221, 160 ≤ j.val → j.val < 200 → positionTest 221 7 [(3, 0), (443, j.val), (43691, j.val), (4507513575406446515845401458366741487526913, 1)] = true → positionTest 221 13 [(3, 0), (43691, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_pat2_5 :
    ∀ j : Fin 221, 200 ≤ j.val → j.val < 221 → positionTest 221 7 [(3, 0), (443, j.val), (43691, j.val), (4507513575406446515845401458366741487526913, 1)] = true → positionTest 221 13 [(3, 0), (43691, j.val)] = true → False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_2_4_0 :
    ∀ x4 : Fin 221, 0 ≤ x4.val → x4.val < 40 →
    positionTest 221 5 [(3, 0), (443, 4), (4714692062809, x4.val), (4507513575406446515845401458366741487526913, 1)] = true →
    x4.val = 6 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_2_4_1 :
    ∀ x2 : Fin 221, 0 ≤ x2.val → x2.val < 40 →
    positionTest 221 11 [(3, 0), (443, 4), (2731, x2.val), (43691, 4), (4714692062809, 6), (4507513575406446515845401458366741487526913, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_2_4_2 :
    ∀ x2 : Fin 221, 40 ≤ x2.val → x2.val < 80 →
    positionTest 221 11 [(3, 0), (443, 4), (2731, x2.val), (43691, 4), (4714692062809, 6), (4507513575406446515845401458366741487526913, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_2_4_3 :
    ∀ x2 : Fin 221, 80 ≤ x2.val → x2.val < 120 →
    positionTest 221 11 [(3, 0), (443, 4), (2731, x2.val), (43691, 4), (4714692062809, 6), (4507513575406446515845401458366741487526913, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_2_4_4 :
    ∀ x2 : Fin 221, 120 ≤ x2.val → x2.val < 160 →
    positionTest 221 11 [(3, 0), (443, 4), (2731, x2.val), (43691, 4), (4714692062809, 6), (4507513575406446515845401458366741487526913, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_2_4_5 :
    ∀ x2 : Fin 221, 160 ≤ x2.val → x2.val < 200 →
    positionTest 221 11 [(3, 0), (443, 4), (2731, x2.val), (43691, 4), (4714692062809, 6), (4507513575406446515845401458366741487526913, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_2_4_6 :
    ∀ x2 : Fin 221, 200 ≤ x2.val → x2.val < 221 →
    positionTest 221 11 [(3, 0), (443, 4), (2731, x2.val), (43691, 4), (4714692062809, 6), (4507513575406446515845401458366741487526913, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_2_4_7 :
    ∀ x4 : Fin 221, 40 ≤ x4.val → x4.val < 80 →
    positionTest 221 5 [(3, 0), (443, 4), (4714692062809, x4.val), (4507513575406446515845401458366741487526913, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_2_4_8 :
    ∀ x4 : Fin 221, 80 ≤ x4.val → x4.val < 120 →
    positionTest 221 5 [(3, 0), (443, 4), (4714692062809, x4.val), (4507513575406446515845401458366741487526913, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_2_4_9 :
    ∀ x4 : Fin 221, 120 ≤ x4.val → x4.val < 160 →
    positionTest 221 5 [(3, 0), (443, 4), (4714692062809, x4.val), (4507513575406446515845401458366741487526913, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_2_4_10 :
    ∀ x4 : Fin 221, 160 ≤ x4.val → x4.val < 200 →
    positionTest 221 5 [(3, 0), (443, 4), (4714692062809, x4.val), (4507513575406446515845401458366741487526913, 1)] = true →
    False := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem c221_2_4_11 :
    ∀ x4 : Fin 221, 200 ≤ x4.val → x4.val < 221 →
    positionTest 221 5 [(3, 0), (443, 4), (4714692062809, x4.val), (4507513575406446515845401458366741487526913, 1)] = true →
    False := by
  decide +kernel

private theorem count221_2_4 :
    ∀ x4 : Fin 221, positionTest 221 5 [(3, 0), (443, 4), (4714692062809, x4.val), (4507513575406446515845401458366741487526913, 1)] = true →
    ∀ x2 : Fin 221, positionTest 221 11 [(3, 0), (443, 4), (2731, x2.val), (43691, 4), (4714692062809, x4.val), (4507513575406446515845401458366741487526913, 1)] = true → False := by
  intro x4 t0_0
  have hc : (0 ≤ x4.val ∧ x4.val < 40) ∨ (40 ≤ x4.val ∧ x4.val < 80) ∨ (80 ≤ x4.val ∧ x4.val < 120) ∨ (120 ≤ x4.val ∧ x4.val < 160) ∨ (160 ≤ x4.val ∧ x4.val < 200) ∨ (200 ≤ x4.val ∧ x4.val < 221) := by
    have := x4.isLt
    omega
  rcases hc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · rcases c221_2_4_0 x4 hlo hhi t0_0 with h0
    · try rw [h0]
      intro x2 t1_0
      have hc : (0 ≤ x2.val ∧ x2.val < 40) ∨ (40 ≤ x2.val ∧ x2.val < 80) ∨ (80 ≤ x2.val ∧ x2.val < 120) ∨ (120 ≤ x2.val ∧ x2.val < 160) ∨ (160 ≤ x2.val ∧ x2.val < 200) ∨ (200 ≤ x2.val ∧ x2.val < 221) := by
        have := x2.isLt
        omega
      rcases hc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · exact (c221_2_4_1 x2 hlo hhi t1_0).elim
      · exact (c221_2_4_2 x2 hlo hhi t1_0).elim
      · exact (c221_2_4_3 x2 hlo hhi t1_0).elim
      · exact (c221_2_4_4 x2 hlo hhi t1_0).elim
      · exact (c221_2_4_5 x2 hlo hhi t1_0).elim
      · exact (c221_2_4_6 x2 hlo hhi t1_0).elim
  · exact (c221_2_4_7 x4 hlo hhi t0_0).elim
  · exact (c221_2_4_8 x4 hlo hhi t0_0).elim
  · exact (c221_2_4_9 x4 hlo hhi t0_0).elim
  · exact (c221_2_4_10 x4 hlo hhi t0_0).elim
  · exact (c221_2_4_11 x4 hlo hhi t0_0).elim

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_fixed_count221 {n : Nat} (hs : Squarefree n)
    (hr : n.primeFactors.card = 221) : OeisA245211.a n ≠ n := by
  intro ha
  have hprime : ∀ q ∈ factors221, Nat.Prime q := by
    intro q hq
    fin_cases hq <;> first | exact prime_4714692062809 | exact prime_4507513575406446515845401458366741487526913 | norm_num
  have hfactor : factors221.prod = 2 ^ 221 + 1 := by
    decide +kernel
  obtain ⟨pos, p, hzero, hp, hrec⟩ :=
    squarefree_token_cycle hs ha hr (by decide)
      factors221 hprime hfactor (0 : Fin 6)
  have hlarge (q : Nat) (hq : q ≤ 13) (i : Fin 221) : q < p i :=
    lt_of_le_of_lt hq (lt_trans (by decide +kernel : (13 : Nat) < 2 ^ (221 - 1)) (hp i).2)
  have hspec : tokenSpec factors221 pos = [(3, 0), (443, (pos 1).val), (2731, (pos 2).val), (43691, (pos 3).val), (4714692062809, (pos 4).val), (4507513575406446515845401458366741487526913, (pos 5).val)] := by
    have hunfold : tokenSpec factors221 pos = [(3, (pos 0).val), (443, (pos 1).val), (2731, (pos 2).val), (43691, (pos 3).val), (4714692062809, (pos 4).val), (4507513575406446515845401458366741487526913, (pos 5).val)] := rfl
    rw [hunfold, hzero]
    rfl
  have h3spec : projectedTokenSpec 3 factors221 pos = [(3, 0), (443, (pos 1).val), (43691, (pos 3).val), (4507513575406446515845401458366741487526913, (pos 5).val)] := by
    change (tokenSpec factors221 pos).filter
      (fun tp => decide (tp.1 % 3 ≠ 1)) = _
    rw [hspec]
    norm_num [List.filter_cons, List.filter_nil]
  have hcoef : ∀ i : Fin 221, coefficient 3 [(3, 0), (443, (pos 1).val), (43691, (pos 3).val), (4507513575406446515845401458366741487526913, (pos 5).val)] i.val =
      tokenMultiplier factors221 pos i % 3 := by
    intro i
    rw [← h3spec]
    exact coefficient_projectedTokenSpec 3 (by norm_num) factors221 pos i
  have hp3 : ∀ i, p i % 3 ≠ 0 := by
    intro i h
    have hd : 3 ∣ p i := Nat.dvd_of_mod_eq_zero h
    have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp i).1).1 hd
    have hbig := (hp i).2
    rw [← h3] at hbig
    exact absurd hbig (by decide +kernel)
  have h0 : tokenMultiplier factors221 pos ⟨0, by norm_num⟩ % 3 = 0 := by
    rw [← hcoef ⟨0, by norm_num⟩]
    simp only [coefficient_cons, coefficient_nil, Fin.val_mk, if_true]
    norm_num
  have hne : ∀ i : Fin 221, i.val ≠ 0 → tokenMultiplier factors221 pos i % 3 ≠ 0 := by
    intro i hi
    rw [← hcoef i]
    have hi' : ¬ (0 = i.val) := fun h => hi h.symm
    simp only [coefficient_cons, coefficient_nil, hi', if_false]
    split_ifs <;> norm_num
  obtain ⟨hm1, hmi⟩ := mod3_cycle (by norm_num) p (tokenMultiplier factors221 pos) hp3 hrec h0 hne
  have H1 : coefficient 3 [(3, 0), (443, (pos 1).val), (43691, (pos 3).val), (4507513575406446515845401458366741487526913, (pos 5).val)] 1 = 2 := by
    have := hcoef ⟨1, by norm_num⟩
    rw [hm1] at this
    exact this
  have Hx1 : 2 ≤ (pos 1).val → coefficient 3 [(3, 0), (443, (pos 1).val), (43691, (pos 3).val), (4507513575406446515845401458366741487526913, (pos 5).val)] (pos 1).val = 1 := by
    intro h
    rw [hcoef (pos 1)]
    exact hmi _ h
  have Hx3 : 2 ≤ (pos 3).val → coefficient 3 [(3, 0), (443, (pos 1).val), (43691, (pos 3).val), (4507513575406446515845401458366741487526913, (pos 5).val)] (pos 3).val = 1 := by
    intro h
    rw [hcoef (pos 3)]
    exact hmi _ h
  have Hx5 : 2 ≤ (pos 5).val → coefficient 3 [(3, 0), (443, (pos 1).val), (43691, (pos 3).val), (4507513575406446515845401458366741487526913, (pos 5).val)] (pos 5).val = 1 := by
    intro h
    rw [hcoef (pos 5)]
    exact hmi _ h
  have hpat := pattern3 443 43691 4507513575406446515845401458366741487526913 _ _ _ (by norm_num) (by norm_num) (by norm_num) H1 Hx1 Hx3 Hx5
  have t0 := positionTest_of_projected_token_cycle (by decide)
    7 (by decide) (by decide) factors221 pos p hfactor hrec
      (fun i => (hp i).1) (hlarge 7 (by norm_num))
  have ht0 : projectedTokenSpec 7 factors221 pos = [(3, 0), (443, (pos 1).val), (43691, (pos 3).val), (4507513575406446515845401458366741487526913, (pos 5).val)] := by
    change (tokenSpec factors221 pos).filter
      (fun tp => decide (tp.1 % 7 ≠ 1)) = _
    rw [hspec]
    norm_num [List.filter_cons, List.filter_nil]
  rw [ht0] at t0
  have t1 := positionTest_of_projected_token_cycle (by decide)
    13 (by decide) (by decide) factors221 pos p hfactor hrec
      (fun i => (hp i).1) (hlarge 13 (by norm_num))
  have ht1 : projectedTokenSpec 13 factors221 pos = [(3, 0), (43691, (pos 3).val)] := by
    change (tokenSpec factors221 pos).filter
      (fun tp => decide (tp.1 % 13 ≠ 1)) = _
    rw [hspec]
    norm_num [List.filter_cons, List.filter_nil]
  rw [ht1] at t1
  have t2 := positionTest_of_projected_token_cycle (by decide)
    5 (by decide) (by decide) factors221 pos p hfactor hrec
      (fun i => (hp i).1) (hlarge 5 (by norm_num))
  have ht2 : projectedTokenSpec 5 factors221 pos = [(3, 0), (443, (pos 1).val), (4714692062809, (pos 4).val), (4507513575406446515845401458366741487526913, (pos 5).val)] := by
    change (tokenSpec factors221 pos).filter
      (fun tp => decide (tp.1 % 5 ≠ 1)) = _
    rw [hspec]
    norm_num [List.filter_cons, List.filter_nil]
  rw [ht2] at t2
  have t3 := positionTest_of_token_cycle (by decide)
    11 (by decide) (by decide) factors221 pos p hfactor hrec
      (fun i => (hp i).1) (hlarge 11 (by norm_num))
  rw [hspec] at t3
  rcases hpat with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · try rw [h1] at t0
    try rw [← h2] at t0
    try rw [h1] at t1
    try rw [← h2] at t1
    try rw [h1] at t2
    try rw [← h2] at t2
    try rw [h1] at t3
    try rw [← h2] at t3
    have hc : (0 ≤ (pos 3).val ∧ (pos 3).val < 40) ∨ (40 ≤ (pos 3).val ∧ (pos 3).val < 80) ∨ (80 ≤ (pos 3).val ∧ (pos 3).val < 120) ∨ (120 ≤ (pos 3).val ∧ (pos 3).val < 160) ∨ (160 ≤ (pos 3).val ∧ (pos 3).val < 200) ∨ (200 ≤ (pos 3).val ∧ (pos 3).val < 221) := by
      have := (pos 3).isLt
      omega
    rcases hc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact (c221_pat0_0 (pos 3) hlo hhi t0 t1).elim
    · exact (c221_pat0_1 (pos 3) hlo hhi t0 t1).elim
    · exact (c221_pat0_2 (pos 3) hlo hhi t0 t1).elim
    · exact (c221_pat0_3 (pos 3) hlo hhi t0 t1).elim
    · exact (c221_pat0_4 (pos 3) hlo hhi t0 t1).elim
    · exact (c221_pat0_5 (pos 3) hlo hhi t0 t1).elim
  · try rw [h1] at t0
    try rw [← h2] at t0
    try rw [h1] at t1
    try rw [← h2] at t1
    try rw [h1] at t2
    try rw [← h2] at t2
    try rw [h1] at t3
    try rw [← h2] at t3
    have hc : (0 ≤ (pos 1).val ∧ (pos 1).val < 40) ∨ (40 ≤ (pos 1).val ∧ (pos 1).val < 80) ∨ (80 ≤ (pos 1).val ∧ (pos 1).val < 120) ∨ (120 ≤ (pos 1).val ∧ (pos 1).val < 160) ∨ (160 ≤ (pos 1).val ∧ (pos 1).val < 200) ∨ (200 ≤ (pos 1).val ∧ (pos 1).val < 221) := by
      have := (pos 1).isLt
      omega
    rcases hc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact (c221_pat1_0 (pos 1) hlo hhi t0 t1).elim
    · exact (c221_pat1_1 (pos 1) hlo hhi t0 t1).elim
    · exact (c221_pat1_2 (pos 1) hlo hhi t0 t1).elim
    · exact (c221_pat1_3 (pos 1) hlo hhi t0 t1).elim
    · exact (c221_pat1_4 (pos 1) hlo hhi t0 t1).elim
    · exact (c221_pat1_5 (pos 1) hlo hhi t0 t1).elim
  · try rw [h1] at t0
    try rw [h2] at t0
    try rw [h1] at t1
    try rw [h2] at t1
    try rw [h1] at t2
    try rw [h2] at t2
    try rw [h1] at t3
    try rw [h2] at t3
    have hc : (0 ≤ (pos 3).val ∧ (pos 3).val < 40) ∨ (40 ≤ (pos 3).val ∧ (pos 3).val < 80) ∨ (80 ≤ (pos 3).val ∧ (pos 3).val < 120) ∨ (120 ≤ (pos 3).val ∧ (pos 3).val < 160) ∨ (160 ≤ (pos 3).val ∧ (pos 3).val < 200) ∨ (200 ≤ (pos 3).val ∧ (pos 3).val < 221) := by
      have := (pos 3).isLt
      omega
    rcases hc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · rcases c221_pat2_0 (pos 3) hlo hhi t0 t1 with hj
      · try rw [hj] at t0
        try rw [hj] at t1
        try rw [hj] at t2
        try rw [hj] at t3
        exact count221_2_4 (pos 4) t2 (pos 2) t3
    · exact (c221_pat2_1 (pos 3) hlo hhi t0 t1).elim
    · exact (c221_pat2_2 (pos 3) hlo hhi t0 t1).elim
    · exact (c221_pat2_3 (pos 3) hlo hhi t0 t1).elim
    · exact (c221_pat2_4 (pos 3) hlo hhi t0 t1).elim
    · exact (c221_pat2_5 (pos 3) hlo hhi t0 t1).elim

theorem squarefree_no_fixed_batch :
    ∀ n : ℕ, Squarefree n →
      (n.primeFactors.card = 209 ∨
        n.primeFactors.card = 221) →
      OeisA245211.a n ≠ n := by
  intro n hs h
  rcases h with h | h
  · exact no_fixed_count209 hs h
  · exact no_fixed_count221 hs h

end A245211New

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  exact A245211New.squarefree_no_fixed_batch
