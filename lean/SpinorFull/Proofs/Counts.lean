-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinorFull.Defs.Young
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Counts of Young diagrams in a rectangle (rows `card_Y`, `sec1_kp_length`, `prop_3_1_length`)
and the induction of Proposition 3.2 (rows `prop_3_2_pieri`, `prop_3_2_induction`).
-/

@[expose] public section

namespace SpinorFull

open Finset

/-! ### The finset of bounded antitone row vectors -/

open Classical in
/-- Antitone `μ : Fin h → ℕ` with every row of length at most `w`, as a finset. -/
noncomputable def boxSet (h w : ℕ) : Finset (Fin h → ℕ) :=
  (Fintype.piFinset fun _ => range (w + 1)).filter fun μ => Antitone μ

lemma mem_boxSet {h w : ℕ} {μ : Fin h → ℕ} : μ ∈ boxSet h w ↔ Antitone μ ∧ ∀ i, μ i ≤ w := by
  unfold boxSet
  rw [mem_filter, Fintype.mem_piFinset]
  simp only [mem_range, Nat.lt_succ_iff]
  exact and_comm

lemma antitone_cons_of {n x : ℕ} {f : Fin n → ℕ} (hf : Antitone f) (hx : ∀ i, f i ≤ x) :
    Antitone (Fin.cons x f : Fin (n + 1) → ℕ) := by
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact le_rfl
    | succ j => simpa using hx j
  | succ i =>
    cases b using Fin.cases with
    | zero => exact absurd hab (by simp)
    | succ j => simpa using hf (Fin.succ_le_succ_iff.mp hab)

lemma card_boxSet_zero_left (w : ℕ) : (boxSet 0 w).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨fun i => i.elim0, ?_⟩
  ext μ
  simp only [mem_singleton, mem_boxSet]
  constructor
  · intro _; funext i; exact i.elim0
  · intro _; exact ⟨fun a _ _ => a.elim0, fun i => i.elim0⟩

lemma card_boxSet_zero_right (h : ℕ) : (boxSet h 0).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨fun _ => 0, ?_⟩
  ext μ
  simp only [mem_singleton, mem_boxSet, Nat.le_zero]
  constructor
  · rintro ⟨-, hμ⟩; funext i; exact hμ i
  · rintro rfl; exact ⟨fun _ _ _ => le_rfl, fun _ => rfl⟩

lemma boxSet_filter_le (h w : ℕ) :
    (boxSet (h + 1) (w + 1)).filter (fun μ => μ 0 ≤ w) = boxSet (h + 1) w := by
  ext μ
  simp only [mem_filter, mem_boxSet]
  constructor
  · rintro ⟨⟨hanti, -⟩, h0⟩
    exact ⟨hanti, fun i => (hanti (Fin.zero_le i)).trans h0⟩
  · rintro ⟨hanti, hb⟩
    exact ⟨⟨hanti, fun i => (hb i).trans (Nat.le_succ w)⟩, hb 0⟩

lemma card_boxSet_filter_not_le (h w : ℕ) :
    ((boxSet (h + 1) (w + 1)).filter (fun μ => ¬ μ 0 ≤ w)).card = (boxSet h (w + 1)).card := by
  refine Finset.card_nbij' (fun μ => Fin.tail μ) (fun f => Fin.cons (w + 1) f) ?_ ?_ ?_ ?_
  · intro μ hμ
    simp only [coe_filter, Set.mem_ofPred_eq, mem_boxSet] at hμ
    simp only [mem_coe, mem_boxSet]
    exact ⟨fun a b hab => hμ.1.1 (Fin.succ_le_succ_iff.mpr hab), fun i => hμ.1.2 i.succ⟩
  · intro f hf
    simp only [mem_coe, mem_boxSet] at hf
    simp only [coe_filter, Set.mem_ofPred_eq, mem_boxSet, Fin.cons_zero]
    refine ⟨⟨antitone_cons_of hf.1 hf.2, fun i => ?_⟩, by omega⟩
    cases i using Fin.cases with
    | zero => simp
    | succ j => simpa using hf.2 j
  · intro μ hμ
    simp only [coe_filter, Set.mem_ofPred_eq, mem_boxSet] at hμ
    have h0 : μ 0 = w + 1 := le_antisymm (hμ.1.2 0) (by omega)
    simp only
    rw [← h0]
    exact Fin.cons_self_tail μ
  · intro f _
    simp

lemma card_boxSet_succ (h w : ℕ) :
    (boxSet (h + 1) (w + 1)).card = (boxSet (h + 1) w).card + (boxSet h (w + 1)).card := by
  rw [← boxSet_filter_le h w, ← card_boxSet_filter_not_le h w]
  exact (Finset.card_filter_add_card_filter_not (s := boxSet (h + 1) (w + 1))
    (fun μ : Fin (h + 1) → ℕ => μ 0 ≤ w)).symm

lemma card_boxSet (h w : ℕ) : (boxSet h w).card = (h + w).choose h := by
  induction h generalizing w with
  | zero => simp [card_boxSet_zero_left]
  | succ h ih =>
    induction w with
    | zero => simp [card_boxSet_zero_right]
    | succ w ihw =>
      rw [card_boxSet_succ, ihw, ih (w + 1)]
      have e1 : h + 1 + (w + 1) = (h + 1 + w) + 1 := by omega
      have e2 : h + (w + 1) = h + 1 + w := by omega
      rw [e1, Nat.choose_succ_succ', e2]
      ring

lemma setOf_inRect_eq_boxSet (h w : ℕ) :
    {μ : Fin h → ℕ | InRect h w μ} = ↑(boxSet h w) := by
  ext μ
  simp only [Set.mem_ofPred_eq, mem_coe, mem_boxSet, InRect]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, fun i hi => absurd i.isLt (by omega), h3⟩

theorem card_Y_proof (h w : ℕ) : {μ : Fin h → ℕ | InRect h w μ}.ncard = (h + w).choose h := by
  rw [setOf_inRect_eq_boxSet, Set.ncard_coe_finset, card_boxSet]

theorem sec1_kp_length_proof (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ range n, 2 * {μ : Fin t → ℕ | InRect t (n - 1 - t) μ}.ncard = 2 ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : ∀ t ∈ range (m + 1),
      2 * {μ : Fin t → ℕ | InRect t (m + 1 - 1 - t) μ}.ncard = 2 * m.choose t := by
    intro t ht
    rw [mem_range] at ht
    rw [card_Y_proof, show t + (m + 1 - 1 - t) = m by omega]
  rw [sum_congr rfl key, ← mul_sum, Nat.sum_range_choose, pow_succ]
  ring

/-! ### Diagrams in `m + 1` rows with last row empty -/

lemma antitone_snoc_zero {m : ℕ} {ν : Fin m → ℕ} (hν : Antitone ν) :
    Antitone (Fin.snoc (α := fun _ => ℕ) ν 0) := by
  intro a b hab
  cases b using Fin.lastCases with
  | last => simp
  | cast j =>
    cases a using Fin.lastCases with
    | last => exact absurd hab (not_le.mpr (Fin.castSucc_lt_last j))
    | cast i => simpa using hν (Fin.castSucc_le_castSucc_iff.mp hab)

lemma inRect_snoc_zero {m b : ℕ} {ν : Fin m → ℕ} (hν : InRect m b ν) :
    InRect m b (Fin.snoc (α := fun _ => ℕ) ν 0) := by
  refine ⟨antitone_snoc_zero hν.1, fun i hi => ?_, fun i => ?_⟩
  · have hi' : i = Fin.last m := Fin.ext (by have := i.isLt; simp; omega)
    rw [hi']
    simp
  · cases i using Fin.lastCases with
    | last => simp
    | cast j => simpa using hν.2.2 j

lemma ncard_inRect_pad (m b : ℕ) :
    {μ : Fin (m + 1) → ℕ | InRect m b μ}.ncard = {ν : Fin m → ℕ | InRect m b ν}.ncard := by
  refine Set.ncard_congr (fun μ _ => Fin.init μ) ?_ ?_ ?_
  · intro μ hμ
    change InRect m b μ at hμ
    change InRect m b (Fin.init μ)
    exact ⟨fun a b hab => hμ.1 (Fin.castSucc_le_castSucc_iff.mpr hab),
      fun i hi => absurd i.isLt (by omega), fun i => hμ.2.2 _⟩
  · intro μ μ' hμ hμ' heq
    change InRect m b μ at hμ
    change InRect m b μ' at hμ'
    have hl : μ (Fin.last m) = 0 := hμ.2.1 _ (by simp)
    have hl' : μ' (Fin.last m) = 0 := hμ'.2.1 _ (by simp)
    rw [← Fin.snoc_init_self μ, ← Fin.snoc_init_self μ', heq, hl, hl']
  · intro ν hν
    change InRect m b ν at hν
    exact ⟨Fin.snoc (α := fun _ => ℕ) ν 0, inRect_snoc_zero hν, Fin.init_snoc _ _⟩

theorem prop_3_1_length_proof (w h : ℕ) (hw : 1 ≤ w) (hh : 1 ≤ h) :
    {μ : Fin w → ℕ | InRect (w - 1) h μ}.ncard = (w + h - 1).choose h ∧
    {μ : Fin w → ℕ | InRect w (h - 1) μ}.ncard = (w + h - 1).choose w ∧
    {μ : Fin w → ℕ | InRect (w - 1) h μ}.ncard + {μ : Fin w → ℕ | InRect w (h - 1) μ}.ncard =
      (w + h).choose w ∧
    {μ : Fin w → ℕ | InRect w h μ}.ncard = (w + h).choose w := by
  have h1 : {μ : Fin w → ℕ | InRect (w - 1) h μ}.ncard = (w + h - 1).choose h := by
    obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
    rw [show m + 1 - 1 = m by omega, ncard_inRect_pad, card_Y_proof, Nat.choose_symm_add,
      show m + 1 + h - 1 = m + h by omega]
  have h2 : {μ : Fin w → ℕ | InRect w (h - 1) μ}.ncard = (w + h - 1).choose w := by
    rw [card_Y_proof, show w + (h - 1) = w + h - 1 by omega]
  refine ⟨h1, h2, ?_, card_Y_proof w h⟩
  rw [h1, h2]
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
  rw [show m + 1 + h - 1 = m + h by omega, show m + 1 + h = (m + h) + 1 by omega,
    Nat.choose_succ_succ', Nat.choose_symm_add]

/-! ### Proposition 3.2 -/

lemma one_le_all {w h : ℕ} {μ : Fin w → ℕ} (hμ : InRect w h μ) {last : Fin w}
    (hlast : last.val + 1 = w) (hpos : 1 ≤ μ last) (i : Fin w) : 1 ≤ μ i :=
  hpos.trans (hμ.1 (by rw [Fin.le_def]; have := i.isLt; omega))

theorem prop_3_2_pieri_proof (w h : ℕ) (μ : Fin w → ℕ) (hμ : InRect w h μ) (last : Fin w)
    (hlast : last.val + 1 = w) (hpos : 1 ≤ μ last) :
    InRect w (h - 1) (fun i => μ i - 1) ∧
    ∀ ν : Fin w → ℕ, PieriStrip (fun i => μ i - 1) ν →
      diagSize ν < diagSize (fun i => μ i - 1) + w →
      InRect w h ν ∧ diagSize ν < diagSize μ := by
  have hall := one_le_all hμ hlast hpos
  have hsize : diagSize μ = diagSize (fun i => μ i - 1) + w := by
    unfold diagSize
    have hsplit : ∑ i : Fin w, μ i = ∑ i : Fin w, ((μ i - 1) + 1) :=
      Finset.sum_congr rfl fun i _ => by have := hall i; omega
    rw [hsplit, Finset.sum_add_distrib]
    simp
  refine ⟨⟨fun a b hab => Nat.sub_le_sub_right (hμ.1 hab) 1,
    fun i hi => absurd i.isLt (by omega), fun i => Nat.sub_le_sub_right (hμ.2.2 i) 1⟩, ?_⟩
  intro ν hν hsz
  refine ⟨⟨hν.1, fun i hi => absurd i.isLt (by omega), fun i => ?_⟩, by omega⟩
  have h1 : ν i ≤ μ i - 1 + 1 := (hν.2 i).2
  have := hall i
  have := hμ.2.2 i
  omega

theorem prop_3_2_induction_proof (w h : ℕ) (last : Fin w) (hlast : last.val + 1 = w)
    (P : (Fin w → ℕ) → Prop) (hbase : ∀ μ, InRect (w - 1) h μ → P μ)
    (hstep : ∀ μ, InRect w h μ → 1 ≤ μ last →
      (∀ ν, PieriStrip (fun i => μ i - 1) ν → diagSize ν < diagSize μ → P ν) → P μ) :
    ∀ μ, InRect w h μ → P μ := by
  have key : ∀ s, ∀ μ, diagSize μ = s → InRect w h μ → P μ := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro μ hs hμ
      by_cases h0 : μ last = 0
      · apply hbase
        refine ⟨hμ.1, fun i hi => ?_, hμ.2.2⟩
        have hi' : i = last := Fin.ext (by have := i.isLt; omega)
        rw [hi']
        exact h0
      · have hpos : 1 ≤ μ last := Nat.one_le_iff_ne_zero.mpr h0
        have hall := one_le_all hμ hlast hpos
        apply hstep μ hμ hpos
        intro ν hν hsz
        refine ih (diagSize ν) (by omega) ν rfl
          ⟨hν.1, fun i hi => absurd i.isLt (by omega), fun i => ?_⟩
        have h1 : ν i ≤ μ i - 1 + 1 := (hν.2 i).2
        have := hall i
        have := hμ.2.2 i
        omega
  exact fun μ hμ => key _ μ rfl hμ

end SpinorFull
