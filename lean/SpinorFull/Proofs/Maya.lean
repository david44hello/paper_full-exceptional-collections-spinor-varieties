-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinorFull.Defs.Young
public import SpinorFull.Defs.Weights
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Rev
public import Mathlib.Order.WellFounded
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Proposition 7.1: the Maya-diagram computation

For `μ ∈ Y_{w,h'}` and `β ∈ Y_{h'+1,w}` with `β_0 = w`, the vector of Proposition 7.1 has
natural-number entries: a strictly decreasing first block `blockA` (read through `Fin.rev`), the
entry `n = w + h' + 1`, and a strictly decreasing last block `blockB`. It is regular exactly when the
two blocks are disjoint, which happens exactly when `μ = (Fin.tail β)^T` (complementary sets of a
partition in a box). In that case the entries are `1, …, n` and the inversions are counted
row by row: entry `j` of the last block lies above exactly `β_j` entries of the first block.
-/

@[expose] public section

namespace SpinorFull

open Finset

namespace Maya

/-- First block, indexed by the row `k` of `μ` (counted from `0`): `h' + 1 + k - μ_k`. -/
def blockA {w : ℕ} (h' : ℕ) (μ : Fin w → ℕ) (k : Fin w) : ℕ := (h' - μ k) + (k + 1)

/-- Last block: `β_j + h' + 1 - j`. -/
def blockB {h' : ℕ} (β : Fin (h' + 1) → ℕ) (j : Fin (h' + 1)) : ℕ := β j + (h' + 1 - j)

/-- The vector of Proposition 7.1 as a vector of natural numbers. -/
def uVec {w h' : ℕ} (μ : Fin w → ℕ) (β : Fin (h' + 1) → ℕ) : Fin (w + (h' + 1)) → ℕ :=
  Fin.append (fun i => blockA h' μ (Fin.rev i)) (blockB β)

lemma blockA_strictMono {w h' : ℕ} {μ : Fin w → ℕ} (hμ : Antitone μ) :
    StrictMono (blockA h' μ) := by
  intro a b hab
  have h1 : μ b ≤ μ a := hμ hab.le
  have h2 : (a : ℕ) < b := hab
  unfold blockA
  omega

lemma blockB_strictAnti {h' : ℕ} {β : Fin (h' + 1) → ℕ} (hβ : Antitone β) :
    StrictAnti (blockB β) := by
  intro a b hab
  have h1 : β b ≤ β a := hβ hab.le
  have h2 : (a : ℕ) < b := hab
  have h3 : (b : ℕ) < h' + 1 := b.isLt
  unfold blockB
  omega

lemma shiftB_eq {w h' : ℕ} (β : Fin (h' + 1) → ℕ) (μ : Fin w → ℕ) (hμ : ∀ k, μ k ≤ h') :
    shiftB (fun i => -(μ (Fin.rev i) : ℚ) - 1 / 2) (fun j => (β j : ℚ) + 1 / 2) =
      fun p => (uVec μ β p : ℚ) := by
  funext p
  refine Fin.addCases (fun i => ?_) (fun j => ?_) p
  · have hk := hμ (Fin.rev i)
    have hv : (Fin.rev i : ℕ) + i + 1 = w := by rw [Fin.val_rev]; omega
    have key : (blockA h' μ (Fin.rev i) : ℚ) + μ (Fin.rev i) + i = w + h' := by
      have : blockA h' μ (Fin.rev i) + μ (Fin.rev i) + i = w + h' := by unfold blockA; omega
      exact_mod_cast this
    simp only [shiftB, uVec, Pi.add_apply, Fin.append_left, rhoB, Fin.val_castAdd]
    push_cast
    linarith
  · have hj := j.isLt
    have key : (blockB β j : ℚ) + j = β j + h' + 1 := by
      have : blockB β j + j = β j + h' + 1 := by unfold blockB; omega
      exact_mod_cast this
    simp only [shiftB, uVec, Pi.add_apply, Fin.append_right, rhoB, Fin.val_natAdd]
    push_cast
    linarith

lemma uVec_pos {w h' : ℕ} (μ : Fin w → ℕ) (β : Fin (h' + 1) → ℕ) (p : Fin (w + (h' + 1))) :
    0 < uVec μ β p := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) p
  · simp only [uVec, Fin.append_left, blockA]; omega
  · have := j.isLt
    simp only [uVec, Fin.append_right, blockB]; omega

lemma uVec_le {w h' : ℕ} (μ : Fin w → ℕ) (β : Fin (h' + 1) → ℕ) (hβ : ∀ j, β j ≤ w)
    (p : Fin (w + (h' + 1))) : uVec μ β p ≤ w + (h' + 1) := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) p
  · have := (Fin.rev i).isLt
    simp only [uVec, Fin.append_left, blockA]; omega
  · have := hβ j
    simp only [uVec, Fin.append_right, blockB]; omega

lemma bRegular_cast_iff {N : ℕ} (u : Fin N → ℕ) (hu : ∀ p, 0 < u p) :
    BRegular (fun p => (u p : ℚ)) ↔ Function.Injective u := by
  constructor
  · rintro ⟨-, h⟩ p q hpq
    by_contra hne
    exact h p q hne (by simp only [hpq])
  · intro hinj
    refine ⟨fun p => ?_, fun p q hpq => ?_⟩
    · have := hu p
      positivity
    · rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      intro h
      apply hpq
      apply hinj
      have h2 : (u p : ℚ) = u q := h
      exact_mod_cast h2

lemma uVec_injective_iff {w h' : ℕ} {μ : Fin w → ℕ} {β : Fin (h' + 1) → ℕ} (hμ : Antitone μ)
    (hβ : Antitone β) :
    Function.Injective (uVec μ β) ↔ ∀ k j, blockA h' μ k ≠ blockB β j := by
  constructor
  · intro hinj k j hkj
    have hrr : uVec μ β (Fin.castAdd (h' + 1) (Fin.rev k)) = uVec μ β (Fin.natAdd w j) := by
      simp only [uVec, Fin.append_left, Fin.append_right, Fin.rev_rev, hkj]
    have h1 := congrArg Fin.val (hinj hrr)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
    have := (Fin.rev k).isLt
    omega
  · intro h p q hpq
    cases p using Fin.addCases with
    | left i =>
      cases q using Fin.addCases with
      | left i' =>
        simp only [uVec, Fin.append_left] at hpq
        have := (blockA_strictMono hμ).injective hpq
        rw [Fin.rev_inj] at this
        rw [this]
      | right j =>
        simp only [uVec, Fin.append_left, Fin.append_right] at hpq
        exact absurd hpq (h _ _)
    | right j =>
      cases q using Fin.addCases with
      | left i =>
        simp only [uVec, Fin.append_left, Fin.append_right] at hpq
        exact absurd hpq.symm (h _ _)
      | right j' =>
        simp only [uVec, Fin.append_right] at hpq
        rw [(blockB_strictAnti hβ).injective hpq]

/-! ### The transpose -/

lemma tr_le {w h' : ℕ} (β : Fin (h' + 1) → ℕ) (k : Fin w) :
    transposeDiag w (Fin.tail β) k ≤ h' := by
  unfold transposeDiag
  exact (card_filter_le _ _).trans (by simp)

lemma tr_antitone {w h' : ℕ} (β : Fin (h' + 1) → ℕ) :
    Antitone (transposeDiag w (Fin.tail β)) := by
  intro a b hab
  unfold transposeDiag
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  have : (a : ℕ) ≤ b := hab
  omega

lemma tr_ge {w h' : ℕ} {β : Fin (h' + 1) → ℕ} (hβ : Antitone β) (k : Fin w)
    (j : Fin (h' + 1)) (hkj : (k : ℕ) < β j) : (j : ℕ) ≤ transposeDiag w (Fin.tail β) k := by
  cases j using Fin.cases with
  | zero => simp
  | succ j' =>
    unfold transposeDiag
    have hc : (Iic j').card = (j' : ℕ) + 1 := Fin.card_Iic j'
    rw [Fin.val_succ, ← hc]
    apply card_le_card
    intro x hx
    simp only [mem_Iic] at hx
    exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le hkj (hβ (Fin.succ_le_succ_iff.mpr hx))⟩

lemma tr_lt {w h' : ℕ} {β : Fin (h' + 1) → ℕ} (hβ : Antitone β) (hβ0 : β 0 = w) (k : Fin w)
    (j : Fin (h' + 1)) (hkj : β j ≤ k) : transposeDiag w (Fin.tail β) k < j := by
  cases j using Fin.cases with
  | zero => rw [hβ0] at hkj; exact absurd k.isLt (not_lt.mpr hkj)
  | succ j' =>
    unfold transposeDiag
    have hc : (Iio j').card = (j' : ℕ) := Fin.card_Iio j'
    rw [Fin.val_succ, Nat.lt_succ_iff, ← hc]
    apply card_le_card
    intro x hx
    have hx' : (k : ℕ) < β x.succ := (mem_filter.mp hx).2
    simp only [mem_Iio]
    by_contra hcon
    push Not at hcon
    have := hβ (Fin.succ_le_succ_iff.mpr hcon)
    omega

/-- The heart of the Maya-diagram bijection: for `μ = (Fin.tail β)^T`, entry `k` of the first
block lies below entry `j` of the last block exactly when `k < β_j`, and above it otherwise. -/
lemma blockA_tr_cmp {w h' : ℕ} {β : Fin (h' + 1) → ℕ} (hβ : Antitone β) (hβ0 : β 0 = w)
    (k : Fin w) (j : Fin (h' + 1)) :
    ((k : ℕ) < β j → blockA h' (transposeDiag w (Fin.tail β)) k < blockB β j) ∧
      (β j ≤ k → blockB β j < blockA h' (transposeDiag w (Fin.tail β)) k) := by
  have hj := j.isLt
  have hT := tr_le (w := w) β k
  refine ⟨fun hkj => ?_, fun hkj => ?_⟩
  · have := tr_ge hβ k j hkj
    unfold blockA blockB
    omega
  · have := tr_lt hβ hβ0 k j hkj
    unfold blockA blockB
    omega

lemma blockA_tr_lt_iff {w h' : ℕ} {β : Fin (h' + 1) → ℕ} (hβ : Antitone β) (hβ0 : β 0 = w)
    (k : Fin w) (j : Fin (h' + 1)) :
    blockA h' (transposeDiag w (Fin.tail β)) k < blockB β j ↔ (k : ℕ) < β j := by
  obtain ⟨h1, h2⟩ := blockA_tr_cmp hβ hβ0 k j
  constructor
  · intro h
    by_contra hcon
    have := h2 (not_lt.mp hcon)
    omega
  · exact h1

lemma blockA_tr_ne {w h' : ℕ} {β : Fin (h' + 1) → ℕ} (hβ : Antitone β) (hβ0 : β 0 = w)
    (k : Fin w) (j : Fin (h' + 1)) :
    blockA h' (transposeDiag w (Fin.tail β)) k ≠ blockB β j := by
  obtain ⟨h1, h2⟩ := blockA_tr_cmp hβ hβ0 k j
  rcases lt_or_ge (k : ℕ) (β j) with h | h
  · exact (h1 h).ne
  · exact (h2 h).ne'

/-! ### Uniqueness: the first block is the complement of the last block -/

lemma image_blockA_eq {w h' : ℕ} {β : Fin (h' + 1) → ℕ} (hβa : Antitone β)
    (hβb : ∀ j, β j ≤ w) {ν : Fin w → ℕ} (hν : Antitone ν)
    (h : ∀ k j, blockA h' ν k ≠ blockB β j) :
    univ.image (blockA h' ν) =
      Icc 1 (w + h') \ univ.image (fun j : Fin h' => blockB β j.succ) := by
  have hBsub : univ.image (fun j : Fin h' => blockB β j.succ) ⊆ Icc 1 (w + h') := by
    intro x hx
    simp only [mem_image, mem_univ, true_and] at hx
    obtain ⟨j, rfl⟩ := hx
    have := hβb j.succ
    have := j.isLt
    simp only [mem_Icc, blockB, Fin.val_succ]
    omega
  have hBcard : (univ.image (fun j : Fin h' => blockB β j.succ)).card = h' := by
    have hinjB : Function.Injective (fun j : Fin h' => blockB β j.succ) :=
      (blockB_strictAnti hβa).injective.comp (Fin.succ_injective _)
    rw [card_image_of_injective _ hinjB]
    simp
  have hAcard : (univ.image (blockA h' ν)).card = w := by
    rw [card_image_of_injective _ (blockA_strictMono hν).injective]
    simp
  apply eq_of_subset_of_card_le
  · intro x hx
    simp only [mem_image, mem_univ, true_and] at hx
    obtain ⟨k, rfl⟩ := hx
    rw [mem_sdiff]
    refine ⟨?_, ?_⟩
    · have := k.isLt
      simp only [mem_Icc, blockA]
      omega
    · simp only [mem_image, mem_univ, true_and, not_exists]
      intro j hj
      exact h k j.succ hj.symm
  · rw [card_sdiff_of_subset hBsub, hBcard, hAcard, Nat.card_Icc]
    omega

lemma eq_tr_of_disjoint {w h' : ℕ} {β : Fin (h' + 1) → ℕ} (hβa : Antitone β)
    (hβb : ∀ j, β j ≤ w) (hβ0 : β 0 = w) {μ : Fin w → ℕ} (hμa : Antitone μ) (hμb : ∀ k, μ k ≤ h')
    (h : ∀ k j, blockA h' μ k ≠ blockB β j) : μ = transposeDiag w (Fin.tail β) := by
  have himg : univ.image (blockA h' μ) = univ.image (blockA h' (transposeDiag w (Fin.tail β))) := by
    rw [image_blockA_eq hβa hβb hμa h,
      image_blockA_eq hβa hβb (tr_antitone β) (blockA_tr_ne hβa hβ0)]
  have hrange : Set.range (blockA h' μ) =
      Set.range (blockA h' (transposeDiag w (Fin.tail β))) := by
    have := congrArg (fun s : Finset ℕ => (s : Set ℕ)) himg
    simpa only [coe_image, coe_univ, Set.image_univ] using this
  have hfun := (StrictMono.range_inj_of_wellFoundedLT (blockA_strictMono hμa)
    (blockA_strictMono (tr_antitone β))).mp hrange
  funext k
  have h1 := congrFun hfun k
  have h2 := hμb k
  have h3 := tr_le (w := w) β k
  unfold blockA at h1
  omega

/-! ### Image and length -/

lemma image_uVec {N : ℕ} (u : Fin N → ℕ) (hinj : Function.Injective u) (hpos : ∀ p, 0 < u p)
    (hle : ∀ p, u p ≤ N) :
    univ.image (fun p => (u p : ℚ)) = (Icc 1 N).image (fun m : ℕ => (m : ℚ)) := by
  have hsub : univ.image u ⊆ Icc 1 N := by
    intro x hx
    simp only [mem_image, mem_univ, true_and] at hx
    obtain ⟨p, rfl⟩ := hx
    have := hpos p
    have := hle p
    simp only [mem_Icc]
    omega
  have heq : univ.image u = Icc 1 N := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injective _ hinj, Nat.card_Icc]
    simp
  rw [← heq, image_image]
  rfl

lemma bLength_cast {N : ℕ} (u : Fin N → ℕ) :
    bLength (fun p => (u p : ℚ)) =
      (univ.filter fun pq : Fin N × Fin N => pq.1 < pq.2 ∧ u pq.1 < u pq.2).card := by
  unfold bLength invCount
  have h1 : (univ.filter fun i : Fin N => (u i : ℚ) < 0) = ∅ := by
    rw [filter_eq_empty_iff]
    intro i _
    push Not
    positivity
  have h2 : (univ.filter fun pq : Fin N × Fin N => pq.1 < pq.2 ∧ (u pq.1 : ℚ) + u pq.2 < 0) =
      ∅ := by
    rw [filter_eq_empty_iff]
    intro pq _
    push Not
    intro _
    positivity
  rw [h1, h2]
  simp only [Nat.cast_lt, card_empty, zero_add, add_zero]

lemma card_inv_eq {w h' : ℕ} {β : Fin (h' + 1) → ℕ} (hβa : Antitone β) :
    (univ.filter fun pq : Fin (w + (h' + 1)) × Fin (w + (h' + 1)) =>
        pq.1 < pq.2 ∧ uVec (transposeDiag w (Fin.tail β)) β pq.1 <
          uVec (transposeDiag w (Fin.tail β)) β pq.2).card =
      (univ.filter fun ij : Fin w × Fin (h' + 1) =>
        blockA h' (transposeDiag w (Fin.tail β)) (Fin.rev ij.1) < blockB β ij.2).card := by
  have hA := blockA_strictMono (h' := h') (tr_antitone (w := w) β)
  have hB := blockB_strictAnti hβa
  symm
  apply card_bij (fun ij _ => (Fin.castAdd (h' + 1) ij.1, Fin.natAdd w ij.2))
  · intro ij hij
    have hij' := (mem_filter.mp hij).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
      omega
    · simpa only [uVec, Fin.append_left, Fin.append_right] using hij'
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 := congrArg Fin.val h1
    have e2 := congrArg Fin.val h2
    simp only [Fin.val_castAdd, Fin.val_natAdd] at e1 e2
    rw [Prod.mk.injEq]
    exact ⟨Fin.ext e1, Fin.ext (by omega)⟩
  · rintro ⟨p, q⟩ hpq
    simp only [mem_filter, mem_univ, true_and] at hpq
    obtain ⟨hlt, hu⟩ := hpq
    cases p using Fin.addCases with
    | left i =>
      cases q using Fin.addCases with
      | left i' =>
        exfalso
        simp only [uVec, Fin.append_left] at hu
        rw [hA.lt_iff_lt, Fin.rev_lt_rev] at hu
        rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd] at hlt
        rw [Fin.lt_def] at hu
        omega
      | right j =>
        refine ⟨(i, j), ?_, rfl⟩
        simp only [uVec, Fin.append_left, Fin.append_right] at hu
        simp only [mem_filter, mem_univ, true_and]
        exact hu
    | right j =>
      cases q using Fin.addCases with
      | left i =>
        exfalso
        rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hlt
        have := i.isLt
        omega
      | right j' =>
        exfalso
        simp only [uVec, Fin.append_right] at hu
        rw [hB.lt_iff_gt] at hu
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hlt
        rw [Fin.lt_def] at hu
        omega

lemma card_T_eq {w h' : ℕ} {β : Fin (h' + 1) → ℕ} (hβa : Antitone β) (hβb : ∀ j, β j ≤ w)
    (hβ0 : β 0 = w) :
    (univ.filter fun ij : Fin w × Fin (h' + 1) =>
        blockA h' (transposeDiag w (Fin.tail β)) (Fin.rev ij.1) < blockB β ij.2).card =
      diagSize β := by
  simp only [blockA_tr_lt_iff hβa hβ0]
  rw [card_filter, Fintype.sum_prod_type, sum_comm]
  unfold diagSize
  refine sum_congr rfl fun j _ => ?_
  have hrev : (∑ i : Fin w, if ((Fin.rev i : Fin w) : ℕ) < β j then 1 else 0) =
      ∑ i : Fin w, if (i : ℕ) < β j then 1 else 0 :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin w => if (i : ℕ) < β j then 1 else 0)
  rw [hrev, ← card_filter, Fin.card_filter_val_lt]
  exact min_eq_right (hβb j)

end Maya

open Maya in
theorem prop_7_1_bwb_proof (w h' : ℕ) (β : Fin (h' + 1) → ℕ) (hβ : InRect (h' + 1) w β)
    (hβ1 : β 0 = w) (μ : Fin w → ℕ) (hμ : InRect w h' μ) :
    (BRegular (shiftB (fun i => -(μ (Fin.rev i) : ℚ) - 1 / 2) (fun j => (β j : ℚ) + 1 / 2)) ↔
      μ = transposeDiag w (Fin.tail β)) ∧
    (μ = transposeDiag w (Fin.tail β) →
      univ.image (shiftB (fun i => -(μ (Fin.rev i) : ℚ) - 1 / 2) (fun j => (β j : ℚ) + 1 / 2)) =
        (Icc 1 (w + (h' + 1))).image (fun m : ℕ => (m : ℚ)) ∧
      bLength (shiftB (fun i => -(μ (Fin.rev i) : ℚ) - 1 / 2) (fun j => (β j : ℚ) + 1 / 2)) =
        diagSize β) := by
  obtain ⟨hμa, -, hμb⟩ := hμ
  obtain ⟨hβa, -, hβb⟩ := hβ
  rw [shiftB_eq β μ hμb]
  have hiff : Function.Injective (uVec μ β) ↔ μ = transposeDiag w (Fin.tail β) := by
    rw [uVec_injective_iff hμa hβa]
    constructor
    · exact eq_tr_of_disjoint hβa hβb hβ1 hμa hμb
    · rintro rfl
      exact blockA_tr_ne hβa hβ1
  refine ⟨(bRegular_cast_iff _ (uVec_pos μ β)).trans hiff, fun hEq => ⟨?_, ?_⟩⟩
  · exact image_uVec _ (hiff.mpr hEq) (uVec_pos μ β) (uVec_le μ β hβb)
  · rw [bLength_cast]
    subst hEq
    rw [card_inv_eq hβa, card_T_eq hβa hβb hβ1]

end SpinorFull
