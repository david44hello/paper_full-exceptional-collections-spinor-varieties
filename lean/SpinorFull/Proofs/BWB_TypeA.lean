-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinorFull.Defs.Weights
public import SpinorFull.Defs.Young
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Shifted weights in type A

We split at the boundary of the two blocks. Shifting weakly decreasing
blocks leaves only cross-block inversions. When the first block is constant
before shifting, a collision amounts to an integral gap in a fixed interval.
-/

public section

namespace SpinorFull

open Finset

section Blocks

variable {w h : ℕ} {α : Fin w → ℚ} {γ : Fin h → ℚ}

private theorem shift_left (i : Fin w) :
    shiftA α γ (Fin.castAdd h i) = α i + w + h - 1 - i.val := by
  simp only [shiftA, Pi.add_apply, Fin.append_left, rhoA, Fin.val_castAdd, Nat.cast_add]
  ring

private theorem shift_right (j : Fin h) :
    shiftA α γ (Fin.natAdd w j) = γ j + h - 1 - j.val := by
  simp only [shiftA, Pi.add_apply, Fin.append_right, rhoA, Fin.val_natAdd, Nat.cast_add]
  ring

private theorem before_boundary (i : Fin w) (j : Fin h) :
    Fin.castAdd h i < Fin.natAdd w j := by
  simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
  omega

private theorem shift_strict (ha : Antitone α) (hg : Antitone γ)
    (hcross : ∀ i j, γ j ≤ α i) : StrictAnti (shiftA α γ) := by
  have hdec : Antitone (Fin.append α γ) := by
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]
    · exact fun hij => ha (Fin.le_def.mpr hij)
    · exact fun _ => hcross _ _
    · omega
    · exact fun hij => hg (Fin.le_def.mpr (Nat.le_of_add_le_add_left hij))
  intro i j hij
  have hlt : (i.val : ℚ) < j.val := by exact_mod_cast Fin.lt_def.mp hij
  simp only [shiftA, Pi.add_apply, rhoA]
  linarith only [hdec hij.le, hlt]

private theorem collisionA (i : Fin w) (j : Fin h)
    (he : γ j - j.val - α i = (w : ℚ) - i.val) :
    ¬ Function.Injective (shiftA α γ) := by
  intro hinj
  apply (before_boundary i j).ne
  apply hinj
  rw [shift_left, shift_right]
  linarith only [he]

/-- A right-hand entry whose gap from the constant is an integer in
`[1,w]` occurs already at position `w - gap` in the left block. -/
private theorem collision_of_gap (c : ℚ) (j : Fin h)
    (hint : ∃ z : ℤ, γ j - j.val - c = (z : ℚ))
    (hlo : 1 ≤ γ j - j.val - c) (hhi : γ j - j.val - c ≤ (w : ℚ)) :
    ¬ Function.Injective (shiftA (fun _ : Fin w => c) γ) := by
  obtain ⟨z, hz⟩ := hint
  rw [hz] at hlo hhi
  have hz1 : 1 ≤ z := by exact_mod_cast hlo
  have hzw : z ≤ (w : ℤ) := by exact_mod_cast hhi
  let i : Fin w := ⟨((w : ℤ) - z).toNat, by omega⟩
  apply collisionA i j
  rw [hz]
  have he : z + (i.val : ℤ) = w := by dsimp [i]; omega
  exact eq_sub_of_add_eq (by exact_mod_cast he)

private theorem inv_cross (ha : Antitone α) (hg : Antitone γ) :
    invCount (shiftA α γ) =
      (univ.filter fun p : Fin w × Fin h =>
        α p.1 + (w : ℚ) - p.1.val < γ p.2 - p.2.val).card := by
  unfold invCount
  symm
  refine card_bij (fun p _ => (Fin.castAdd h p.1, Fin.natAdd w p.2)) ?_ ?_ ?_
  · intro p hp
    refine mem_filter.mpr ⟨mem_univ _, before_boundary _ _, ?_⟩
    rw [shift_left, shift_right]
    linarith only [(mem_filter.mp hp).2]
  · rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ he
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at he ⊢
    omega
  · rintro ⟨i,j⟩ hp
    obtain ⟨hlt, hval⟩ := (mem_filter.mp hp).2
    clear hp
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, shift_left, shift_right] at hlt hval
    · rename_i i j
      have hq : (i.val : ℚ) < j.val := by exact_mod_cast hlt
      linarith only [hval, ha (show i ≤ j by omega), hq]
    · rename_i i j
      exact ⟨(i,j), mem_filter.mpr ⟨mem_univ _, by dsimp; linarith only [hval]⟩, rfl⟩
    · omega
    · rename_i i j
      have hq : (i.val : ℚ) < j.val := by exact_mod_cast Nat.lt_of_add_lt_add_left hlt
      linarith only [hval, hg (show i ≤ j by omega), hq]

end Blocks

/-! ## The Grassmannian fibres in Proposition 4.2 -/

theorem prop_4_2_1_bwb_proof (w h : ℕ) (hw : 1 ≤ w) (μ : Fin w → ℕ) (hμ : InRect (w - 1) h μ)
    (k : ℕ) (hk : k ≤ h) :
    (1 ≤ k → ¬ Function.Injective (shiftA (fun i => (μ i : ℚ) - 1 / 2)
        (fun j : Fin h => if j.val < k then (1 / 2 : ℚ) else -1 / 2))) ∧
    (k = 0 → StrictAnti (shiftA (fun i => (μ i : ℚ) - 1 / 2)
        (fun j : Fin h => if j.val < k then (1 / 2 : ℚ) else -1 / 2))) := by
  constructor
  · intro hpos
    let i : Fin w := ⟨w - 1, by omega⟩
    let j : Fin h := ⟨0, by omega⟩
    have hempty : μ i = 0 := hμ.2.1 i le_rfl
    have hj : j.val < k := hpos
    have hi : (i.val : ℚ) + 1 = w := by
      exact_mod_cast (show i.val + 1 = w by dsimp [i]; omega)
    apply collisionA i j
    rw [ite_eq_left hj, hempty, Nat.cast_zero]
    linarith only [hi]
  · rintro rfl
    simp only [Nat.not_lt_zero, ↓reduceIte]
    refine shift_strict ?_ (fun _ _ _ => le_rfl) ?_
    · intro i j hij
      exact sub_le_sub (Nat.cast_le.mpr (hμ.1 hij)) le_rfl
    · intro i _
      linarith only [Nat.cast_nonneg (α := ℚ) (μ i)]

theorem prop_4_2_2_bwb_proof (w h : ℕ) (μ : Fin w → ℕ) (hμ : InRect w (h - 1) μ) :
    StrictAnti (shiftA (fun i => (μ i : ℚ)) (fun _ : Fin h => (0 : ℚ))) := by
  exact shift_strict (fun _ _ hij => Nat.cast_le.mpr (hμ.1 hij))
    (fun _ _ _ => le_rfl) (fun i _ => Nat.cast_nonneg (μ i))

/-! ## The staircase -/

theorem lemma_5_1_bwb_proof (w' h' : ℕ) (η : Fin h' → ℚ) (hη : Antitone η)
    (hhalf : ∀ i, IsHalfInt (η i)) (first : Fin h') (hfirst : first.val = 0)
    (htop : η first ≤ (w' : ℚ) - 1 / 2) :
    (3 / 2 ≤ η first → ¬ Function.Injective (shiftA (fun _ : Fin w' => (1 / 2 : ℚ)) η)) ∧
    (η first ≤ 1 / 2 → StrictAnti (shiftA (fun _ : Fin w' => (1 / 2 : ℚ)) η)) ∧
    (∀ γ : Fin h' → ℕ, η first ≤ 1 / 2 → (∀ i, -η (Fin.rev i) ≤ (γ i : ℚ) + 1 / 2) →
      ∀ i, 0 ≤ 1 / 2 - η (Fin.rev i) ∧ 1 / 2 - η (Fin.rev i) ≤ (γ i : ℚ) + 1) := by
  have hmax (i : Fin h') : η i ≤ η first := hη (show first ≤ i by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro hhigh
    obtain ⟨z, hz⟩ := hhalf first
    refine collision_of_gap (1 / 2) first ⟨z, ?_⟩ ?_ ?_ <;>
      rw [hfirst, Nat.cast_zero] <;> linarith only [hz, htop, hhigh]
  · intro hlow
    exact shift_strict (fun _ _ _ => le_rfl) hη (fun _ j => (hmax j).trans hlow)
  · intro γ hlow hbound i
    exact ⟨sub_nonneg.mpr ((hmax _).trans hlow), by linarith only [hbound i]⟩

theorem prop_5_2_caseA_proof (w h : ℕ) (γ : Fin h → ℚ) (hγ : Antitone γ) (first : Fin h)
    (hfirst : first.val = 0) (hA : γ first ≤ -1 / 2) :
    StrictAnti (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) γ) ∧
    ∀ β : Fin h → ℕ, (∀ i, -γ (Fin.rev i) ≤ (β i : ℚ) + 1 / 2) →
      ∀ i, 0 ≤ -γ (Fin.rev i) - 1 / 2 ∧ -γ (Fin.rev i) - 1 / 2 ≤ (β i : ℚ) := by
  have hmax (i : Fin h) : γ i ≤ -1 / 2 := (hγ (show first ≤ i by omega)).trans hA
  refine ⟨shift_strict (fun _ _ _ => le_rfl) hγ (fun _ j => hmax j), ?_⟩
  intro β hbound i
  constructor
  · linarith only [hmax (Fin.rev i)]
  · linarith only [hbound i]

theorem prop_5_2_caseB_proof (w h : ℕ) (γ : Fin h → ℚ) (hhalf : ∀ i, IsHalfInt (γ i)) (first : Fin h)
    (hfirst : first.val = 0) (hB1 : 1 / 2 ≤ γ first) (hB2 : γ first ≤ (w : ℚ) - 1 / 2) :
    ¬ Function.Injective (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) γ) := by
  obtain ⟨z, hz⟩ := hhalf first
  refine collision_of_gap (-1 / 2) first ⟨z + 1, ?_⟩ ?_ ?_ <;>
    simp only [hfirst, Nat.cast_zero, Int.cast_add, Int.cast_one] <;>
    linarith only [hz, hB1, hB2]

/-! ## Moving the first entry of the right block to the front -/

/-- Each inversion ends at the first entry of the second block. -/
private theorem caseC_inversions {w h : ℕ} {γ : Fin h → ℚ} (hg : Antitone γ)
    (f : Fin h) (hf : f.val = 0) (hc : γ f = (w : ℚ) + 1 / 2)
    (htail : ∀ j : Fin h, 0 < j.val → γ j ≤ 1 / 2) :
    invCount (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) γ) = w := by
  rw [inv_cross (fun _ _ _ => le_rfl) hg]
  refine Eq.trans ?_ (show (univ : Finset (Fin w)).card = w by simp)
  symm
  refine card_bij (fun i _ => (i, f)) ?_ ?_ ?_
  · intro i _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [hc, hf, Nat.cast_zero]
    linarith only [Nat.cast_nonneg (α := ℚ) i.val]
  · exact fun _ _ _ _ he => congrArg Prod.fst he
  · rintro ⟨i,j⟩ hp
    have hinv := (mem_filter.mp hp).2
    dsimp at hinv
    have he : f = j := by
      by_contra hne
      have hj : 1 ≤ j.val := by omega
      have hi : (i.val : ℚ) + 1 ≤ w := by exact_mod_cast Nat.succ_le_of_lt i.isLt
      have hj' : 1 ≤ (j.val : ℚ) := by exact_mod_cast hj
      linarith only [hi, hj', htail j hj, hinv]
    exact ⟨i, mem_univ _, by rw [he]⟩

/-- Every entry of the decreasing vector is an entry of the original vector.
The maximal entry comes from `f`, positions `1,…,w` come from the position
immediately to their left, and positions beyond `w` stay fixed. -/
private theorem caseC_subset {w h : ℕ} {γ : Fin h → ℚ} (f : Fin h)
    (hf : f.val = 0) (hc : γ f = (w : ℚ) + 1 / 2) :
    univ.image (shiftA (fun _ : Fin w => (1 / 2 : ℚ))
        (fun j : Fin h => if j.val = 0 then (1 / 2 : ℚ) else γ j)) ⊆
      univ.image (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) γ) := by
  let v := shiftA (fun _ : Fin w => (1 / 2 : ℚ))
    (fun j : Fin h => if j.val = 0 then (1 / 2 : ℚ) else γ j)
  have htop (k : Fin (w + h)) (hk : k.val ≤ w) :
      v k = 1 / 2 + (w : ℚ) + h - 1 - k.val := by
    induction k using Fin.addCases with
    | left i => exact shift_left i
    | right j =>
      rw [Fin.val_natAdd] at hk
      have hj : j.val = 0 := by omega
      simp only [v, shift_right, hj, ↓reduceIte, Fin.val_natAdd, Nat.cast_add, Nat.cast_zero]
      ring
  apply image_subset_iff.mpr
  intro k _
  apply mem_image.mpr
  change ∃ i ∈ univ, shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) γ i = v k
  by_cases hk : k.val ≤ w
  · rw [htop k hk]
    by_cases hz : k.val = 0
    · refine ⟨Fin.natAdd w f, mem_univ _, ?_⟩
      rw [shift_right, hc, hf, hz]
      ring
    · let i : Fin w := ⟨k.val - 1, by omega⟩
      have hi : (i.val : ℚ) + 1 = k.val := by
        exact_mod_cast (show i.val + 1 = k.val by dsimp [i]; omega)
      refine ⟨Fin.castAdd h i, mem_univ _, ?_⟩
      rw [shift_left]
      linarith only [hi]
  · refine ⟨k, mem_univ _, ?_⟩
    induction k using Fin.addCases with
    | left i => rw [Fin.val_castAdd] at hk; omega
    | right j =>
      rw [Fin.val_natAdd] at hk
      have hj : j.val ≠ 0 := by omega
      simp only [v, shift_right, hj, ↓reduceIte]

theorem prop_5_2_caseC_proof (w h : ℕ) (γ : Fin h → ℚ) (hγ : Antitone γ)
    (hhalf : ∀ i, IsHalfInt (γ i)) (first : Fin h) (hfirst : first.val = 0)
    (hC : γ first = (w : ℚ) + 1 / 2) :
    (∀ second : Fin h, second.val = 1 → 3 / 2 ≤ γ second →
      ¬ Function.Injective (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) γ)) ∧
    ((∀ second : Fin h, second.val = 1 → γ second ≤ 1 / 2) →
      Function.Injective (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) γ) ∧
      invCount (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) γ) = w ∧
      StrictAnti (shiftA (fun _ : Fin w => (1 / 2 : ℚ))
        (fun j : Fin h => if j.val = 0 then (1 / 2 : ℚ) else γ j)) ∧
      univ.image (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) γ) =
        univ.image (shiftA (fun _ : Fin w => (1 / 2 : ℚ))
          (fun j : Fin h => if j.val = 0 then (1 / 2 : ℚ) else γ j))) := by
  constructor
  · intro second hs hlo
    have hhi := hγ (show first ≤ second by omega)
    obtain ⟨z, hz⟩ := hhalf second
    refine collision_of_gap (-1 / 2) second ⟨z, ?_⟩ ?_ ?_ <;>
      rw [hs, Nat.cast_one] <;> linarith only [hlo, hhi, hC, hz]
  · intro hs
    have htail (j : Fin h) (hj : 0 < j.val) : γ j ≤ 1 / 2 := by
      let second : Fin h := ⟨1, by omega⟩
      exact (hγ (show second ≤ j from hj)).trans (hs second rfl)
    let δ := fun j : Fin h => if j.val = 0 then (1 / 2 : ℚ) else γ j
    let u := shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) γ
    let v := shiftA (fun _ : Fin w => (1 / 2 : ℚ)) δ
    have hd : ∀ j, δ j ≤ 1 / 2 := by
      intro j
      unfold δ
      split
      · exact le_rfl
      · exact htail j (by omega)
    have hδ : Antitone δ := by
      intro i j hij
      by_cases hi : i.val = 0
      · simpa only [δ, hi, ↓reduceIte] using hd j
      · have hj : j.val ≠ 0 := by omega
        simpa only [δ, hi, hj, ↓reduceIte] using hγ hij
    have hv : StrictAnti v :=
      shift_strict (fun _ _ _ => le_rfl) hδ (fun _ j => hd j)
    have he : univ.image v = univ.image u := by
      apply eq_of_subset_of_card_le (caseC_subset first hfirst hC)
      rw [card_image_of_injective _ hv.injective]
      exact card_image_le
    have hu : Function.Injective u := by
      have hh : (univ.image u).card = (univ : Finset (Fin (w + h))).card := by
        rw [← he, card_image_of_injective _ hv.injective]
      exact fun i j hij => card_image_iff.mp hh (mem_univ i) (mem_univ j) hij
    exact ⟨hu, caseC_inversions hγ first hfirst hC htail, hv, he.symm⟩

theorem prop_5_2_step3_fiber_proof (w : ℕ) (k : ℚ) (hk : IsHalfInt k) :
    (k ≤ -1 / 2 → StrictAnti (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) (fun _ : Fin 1 => k))) ∧
    (1 / 2 ≤ k → k ≤ (w : ℚ) - 1 / 2 →
      ¬ Function.Injective (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) (fun _ : Fin 1 => k))) ∧
    (k = (w : ℚ) + 1 / 2 →
      Function.Injective (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) (fun _ : Fin 1 => k)) ∧
      invCount (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) (fun _ : Fin 1 => k)) = w ∧
      univ.image (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) (fun _ : Fin 1 => k)) =
        univ.image (shiftA (fun _ : Fin w => (1 / 2 : ℚ)) (fun _ : Fin 1 => (1 / 2 : ℚ)))) ∧
    (k ≤ -1 / 2 → -(w : ℚ) / 2 + k ≤ -((w : ℚ) + 1) / 2) := by
  let γ := fun _ : Fin 1 => k
  have hg : Antitone γ := fun _ _ _ => le_rfl
  have hhalf : ∀ i, IsHalfInt (γ i) := fun _ => hk
  refine ⟨fun hlow => (prop_5_2_caseA_proof w 1 γ hg 0 rfl hlow).1,
    prop_5_2_caseB_proof w 1 γ hhalf 0 rfl, ?_, ?_⟩
  · intro hc
    have hs : ∀ j : Fin 1, j.val = 1 → γ j ≤ 1 / 2 := by intro j; omega
    obtain ⟨hi, hn, _, he⟩ := (prop_5_2_caseC_proof w 1 γ hg hhalf 0 rfl hc).2 hs
    refine ⟨hi, hn, ?_⟩
    have hfun : (fun j : Fin 1 => if j.val = 0 then (1 / 2 : ℚ) else γ j) =
        (fun _ : Fin 1 => (1 / 2 : ℚ)) := by
      funext j
      exact ite_eq_left (show j.val = 0 by omega)
    rw [hfun] at he
    exact he
  · intro hlow
    linarith only [hlow]

/-! ## Row zero in the two-step flag calculation -/

/-- If the first weight of the right block were larger than `1/2`, its shifted
entry would coincide with one of the first `w` entries. By antitonicity this
bounds the whole unshifted block, including when it consists of a single entry. -/
private theorem right_bound {w h : ℕ} {k : ℚ} {g : Fin h → ℚ}
    (hg : Antitone g) (hh : ∀ j, IsHalfInt (g j)) (hu : ∀ j, g j ≤ (w : ℚ) + 1 / 2)
    (hinj : Function.Injective
      (shiftA (Fin.append (fun _ : Fin w => (-1 / 2 : ℚ)) (fun _ : Fin 1 => k)) g)) :
    ∀ j, g j ≤ 1 / 2 := by
  intro j
  let f : Fin h := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  apply (hg (show f ≤ j from Nat.zero_le _)).trans
  by_contra! hlarge
  obtain ⟨z, hz⟩ := hh f
  have hlo : 0 < (z : ℚ) := by linarith only [hz, hlarge]
  have hhi : (z : ℚ) ≤ w := by linarith only [hz, hu f]
  have hz0 : 0 < z := by exact_mod_cast hlo
  have hzw : z ≤ (w : ℤ) := by exact_mod_cast hhi
  let i : Fin w := ⟨((w : ℤ) - z).toNat, by omega⟩
  have he : (z : ℚ) + i.val = w := by
    exact_mod_cast (show z + (i.val : ℤ) = w by dsimp [i]; omega)
  refine collisionA (Fin.castAdd 1 i) f ?_ hinj
  rw [Fin.append_left, Fin.val_castAdd, show f.val = 0 from rfl, Nat.cast_zero,
    Nat.cast_add, Nat.cast_one]
  linarith only [he, hz]

theorem prop_5_2_step3_row0_proof (w h' : ℕ) (k : ℚ) (hk : IsHalfInt k)
    (hklow : -((w : ℚ) + 1 / 2) ≤ k) (hkup : k ≤ -1 / 2)
    (g : Fin h' → ℚ) (hg : Antitone g) (hghalf : ∀ j, IsHalfInt (g j))
    (hgup : ∀ j, g j ≤ (w : ℚ) + 1 / 2)
    (hinj : Function.Injective
      (shiftA (Fin.append (fun _ : Fin w => (-1 / 2 : ℚ)) (fun _ : Fin 1 => k)) g)) :
    invCount (shiftA (Fin.append (fun _ : Fin w => (-1 / 2 : ℚ)) (fun _ : Fin 1 => k)) g) ≤ w := by
  -- In fact we can count inversions in the shorter interval of length -k - 1/2.
  obtain ⟨z, hz⟩ := hk
  let m := (-z - 1).toNat
  have hm : (m : ℚ) = -k - 1 / 2 := by
    have hz' : (z : ℚ) ≤ -1 := by linarith only [hz, hkup]
    have hz1 : z ≤ -1 := by exact_mod_cast hz'
    have he : (m : ℚ) + z + 1 = 0 := by
      exact_mod_cast (show (m : ℤ) + z + 1 = 0 by dsimp [m]; omega)
    linarith only [hz, he]
  have hmw : m ≤ w := by
    exact_mod_cast (show (m : ℚ) ≤ w by linarith only [hm, hklow])
  let α := Fin.append (fun _ : Fin w => (-1 / 2 : ℚ)) (fun _ : Fin 1 => k)
  have ha : Antitone α := by
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [α, Fin.append_left, Fin.append_right, Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]
    · exact fun _ => le_rfl
    · exact fun _ => hkup
    · omega
    · exact fun _ => le_rfl
  have hbound := right_bound hg hghalf hgup hinj
  -- Only the last entry of the first block can invert. The j-th right
  -- entry has dropped by at least j steps from the first, so j < m.
  have where_inv (i : Fin (w + 1)) (j : Fin h')
      (hinv : α i + ((w + 1 : ℕ) : ℚ) - i.val < g j - j.val) :
      i.val = w ∧ j.val < m := by
    rw [Nat.cast_add, Nat.cast_one] at hinv
    induction i using Fin.addCases with
    | left i =>
      simp only [α, Fin.append_left, Fin.val_castAdd] at hinv
      have hi : (i.val : ℚ) < w := by exact_mod_cast i.isLt
      linarith only [hi, hbound j, hinv, Nat.cast_nonneg (α := ℚ) j.val]
    | right i =>
      have hi : i.val = 0 := by omega
      simp only [α, Fin.append_right, Fin.val_natAdd, hi, Nat.add_zero] at hinv ⊢
      have hj : (j.val : ℚ) < m := by linarith only [hinv, hbound j, hm]
      exact ⟨trivial, by exact_mod_cast hj⟩
  rw [inv_cross ha hg]
  refine le_trans ?_ ((card_range m).le.trans hmw)
  refine card_le_card_of_injOn (fun p => p.2.val) ?_ ?_
  · intro p hp
    exact mem_range.mpr (where_inv _ _ (mem_filter.mp hp).2).2
  · intro p hp q hq he
    apply Prod.ext
    · exact Fin.ext ((where_inv _ _ (mem_filter.mp hp).2).1.trans
        (where_inv _ _ (mem_filter.mp hq).2).1.symm)
    · exact Fin.ext he

end SpinorFull
