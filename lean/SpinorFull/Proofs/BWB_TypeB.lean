-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinorFull.Defs.Weights
public import SpinorFull.Defs.Young
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Shifted weights in type B

The two singularity arguments in Proposition 3.1 exhibit the offending index
in the second block. For Proposition 4.1 we count the distinct absolute values.
-/

public section

namespace SpinorFull

open Finset

private theorem collisionB {w h : ℕ} {α : Fin w → ℚ} {κ : Fin h → ℚ}
    (i : Fin w) (j : Fin h) (he : α i + w + j.val = κ j + i.val) :
    ¬ BRegular (shiftB α κ) := by
  intro hreg
  have hne : Fin.castAdd h i ≠ Fin.natAdd w j := by
    intro heq
    have := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  apply hreg.2 _ _ hne
  apply congrArg (fun x : ℚ => |x|)
  simp only [shiftB, Pi.add_apply, Fin.append_left, Fin.append_right,
    rhoB, Fin.val_castAdd, Fin.val_natAdd, Nat.cast_add]
  linarith only [he]

private theorem length_zero_of_dominant {n : ℕ} {v : Fin n → ℚ}
    (hd : StrictAnti v) (hp : ∀ i, 0 < v i) : bLength v = 0 := by
  unfold bLength invCount
  simp only [Nat.add_eq_zero_iff, card_eq_zero]
  refine ⟨⟨filter_false_of_mem (fun i _ => (hp i).not_gt), ?_⟩, ?_⟩
  · exact filter_false_of_mem fun _ _ hinv => (hd hinv.1).not_gt hinv.2
  · exact filter_false_of_mem fun p _ hsum => (add_pos (hp p.1) (hp p.2)).not_gt hsum.2

theorem prop_3_1_2_bwb_proof (w h : ℕ) (τ : Fin w → ℤ) (hτ : Antitone τ) (last : Fin w)
    (hlast : last.val + 1 = w) (hlow : -((h : ℤ) - 1) ≤ τ last) :
    (τ last < 0 → ¬ BRegular (shiftB (fun i => (τ i : ℚ)) (fun _ : Fin h => (0 : ℚ)))) ∧
    (0 ≤ τ last →
      StrictAnti (shiftB (fun i => (τ i : ℚ)) (fun _ : Fin h => (0 : ℚ))) ∧
      (∀ i, 0 < shiftB (fun i => (τ i : ℚ)) (fun _ : Fin h => (0 : ℚ)) i) ∧
      bLength (shiftB (fun i => (τ i : ℚ)) (fun _ : Fin h => (0 : ℚ))) = 0) := by
  constructor
  · intro hneg
    let j : Fin h := ⟨(-τ last - 1).toNat, by omega⟩
    have hj : τ last + (j.val : ℚ) + 1 = 0 := by
      have : τ last + (j.val : ℤ) + 1 = 0 := by dsimp [j]; omega
      exact_mod_cast this
    apply collisionB last j
    have he : (last.val : ℚ) + 1 = w := by exact_mod_cast hlast
    linarith only [he, hj]
  · intro hnonneg
    let α : Fin w → ℚ := fun i => τ i
    let κ : Fin h → ℚ := fun _ => 0
    have hα : ∀ i, 0 ≤ α i := by
      intro i
      exact Int.cast_nonneg (hnonneg.trans (hτ (show i ≤ last by omega)))
    have hdec : Antitone (Fin.append α κ) := by
      intro i j
      induction i using Fin.addCases <;> induction j using Fin.addCases <;>
        simp only [Fin.append_left, Fin.append_right, Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]
      · exact fun hij => Int.cast_le.mpr (hτ (Fin.le_def.mpr hij))
      · exact fun _ => hα _
      · omega
      · exact fun _ => le_rfl
    have hd : StrictAnti (shiftB α κ) := by
      intro i j hij
      have hij' : (i.val : ℚ) < j.val := by exact_mod_cast Fin.lt_def.mp hij
      simp only [shiftB, Pi.add_apply, rhoB]
      linarith only [hdec hij.le, hij']
    have hp : ∀ i, 0 < shiftB α κ i := by
      intro i
      have hm : 0 ≤ Fin.append α κ i := by
        induction i using Fin.addCases with
        | left i => rw [Fin.append_left]; exact hα i
        | right j => rw [Fin.append_right]
      have hi : (i.val : ℚ) + 1 ≤ ((w + h : ℕ) : ℚ) := by
        exact_mod_cast Nat.succ_le_of_lt i.isLt
      simp only [shiftB, Pi.add_apply, rhoB]
      linarith only [hi, hm]
    exact ⟨hd, hp, length_zero_of_dominant hd hp⟩

theorem prop_3_1_3_bwb_proof (w h : ℕ) (τ : Fin w → ℤ) (last : Fin w) (hlast : last.val + 1 = w)
    (hlow : -((h : ℤ) - 1) ≤ τ last) (hup : τ last ≤ 0) :
    ¬ BRegular (shiftB (fun i => (τ i : ℚ) - 1 / 2) (fun _ : Fin h => (1 / 2 : ℚ))) := by
  let j : Fin h := ⟨(-τ last).toNat, by omega⟩
  have hj : τ last + (j.val : ℚ) = 0 := by
    have : τ last + (j.val : ℤ) = 0 := by dsimp [j]; omega
    exact_mod_cast this
  apply collisionB last j
  have he : (last.val : ℚ) + 1 = w := by exact_mod_cast hlast
  linarith only [he, hj]

theorem prop_4_1_bwb_proof (h : ℕ) (α : Fin h → ℕ) (hα : InRect h h α)
    (hreg : BRegular ((fun j => (1 / 2 : ℚ) - α (Fin.rev j)) + rhoB h)) :
    univ.image (fun j => |((fun j => (1 / 2 : ℚ) - α (Fin.rev j)) + rhoB h) j|) =
      (Icc 1 h).image (fun m : ℕ => (m : ℚ)) ∧
    (fun i : Fin h => (h : ℚ) - i) - rhoB h = fun _ => 1 / 2 := by
  let v := (fun j : Fin h => (1 / 2 : ℚ) - α (Fin.rev j)) + rhoB h
  have hi : Function.Injective (fun j => |v j|) := by
    intro i j he
    exact Classical.byContradiction fun hne => hreg.2 i j hne he
  constructor
  · refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
    · intro j _
      let z : ℤ := h - (j.val : ℤ) - α (Fin.rev j)
      have hz : v j = (z : ℚ) := by
        simp only [v, z, Pi.add_apply, rhoB, Int.cast_sub, Int.cast_natCast]
        ring
      have hne : z ≠ 0 := fun he => hreg.1 j (hz.trans (by rw [he, Int.cast_zero]))
      have hbound := hα.2.2 (Fin.rev j)
      refine mem_image.mpr ⟨z.natAbs, mem_Icc.mpr (by dsimp [z] at *; omega), ?_⟩
      change (z.natAbs : ℚ) = |v j|
      rw [hz, Nat.cast_natAbs, Int.cast_abs]
    · rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]
      exact card_image_le.trans (by rw [Nat.card_Icc]; omega)
  · funext i
    simp only [Pi.sub_apply, rhoB]
    ring

end SpinorFull
