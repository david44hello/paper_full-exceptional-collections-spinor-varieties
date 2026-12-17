-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinorFull.Defs.Weights
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Weight computations: Lemma 5.1 (condition 2) and Proposition 5.2 (Step 2)

Proofs of the rows `lemma_5_1_cond2_bwb`, `invariant_weight_zero` and `prop_5_2_step2_bwb`.
-/

@[expose] public section

namespace SpinorFull

open Finset

/-- The coordinates of `ρ_{B_n}` lie in `(0, n - 1/2]`. -/
theorem rhoB_pos (n : ℕ) (i : Fin n) : 0 < rhoB n i := by
  have hi : (i : ℕ) + 1 ≤ n := i.isLt
  have hq : ((i : ℕ) : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast hi
  simp only [rhoB]
  linarith

theorem rhoB_le (n : ℕ) (i : Fin n) : rhoB n i ≤ (n : ℚ) - 1 / 2 := by
  have hq : (0 : ℚ) ≤ ((i : ℕ) : ℚ) := Nat.cast_nonneg _
  simp only [rhoB]
  linarith

theorem lemma_5_1_cond2_bwb_proof (h' : ℕ) (α : Fin h' → ℕ) (last : Fin h')
    (hlast : last.val + 1 = h') (hzero : α last = 0) :
    ((fun i => (α i : ℚ) - 1 / 2) + rhoB h') last = 0 ∧
    ¬ BRegular ((fun i => (α i : ℚ) - 1 / 2) + rhoB h') := by
  have hval : ((fun i => (α i : ℚ) - 1 / 2) + rhoB h') last = 0 := by
    have hq : ((last : ℕ) : ℚ) + 1 = (h' : ℚ) := by exact_mod_cast hlast
    simp only [Pi.add_apply, rhoB, hzero, Nat.cast_zero]
    linarith
  exact ⟨hval, fun hreg => hreg.1 last hval⟩

theorem invariant_weight_zero_proof (n : ℕ) (lam : Fin n → ℚ) (hnn : ∀ i, 0 ≤ lam i)
    (hperm : ∃ σ : Equiv.Perm (Fin n), ∀ i, |(lam + rhoB n) i| = rhoB n (σ i)) :
    lam = 0 := by
  obtain ⟨σ, hσ⟩ := hperm
  have habs : ∀ i, lam i + rhoB n i = rhoB n (σ i) := by
    intro i
    have hpos : 0 ≤ lam i + rhoB n i := by
      have := rhoB_pos n i
      linarith [hnn i]
    have := hσ i
    rwa [Pi.add_apply, abs_of_nonneg hpos] at this
  have hsum : ∑ i, (lam i + rhoB n i) = ∑ i, rhoB n i := by
    rw [Finset.sum_congr rfl (fun i _ => habs i)]
    exact Equiv.sum_comp σ (rhoB n)
  have hlam : ∑ i, lam i = 0 := by
    rw [Finset.sum_add_distrib] at hsum
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).1 hlam
  funext i
  exact hzero i (Finset.mem_univ i)

theorem prop_5_2_step2_bwb_proof (n : ℕ) (τ : Fin n → ℚ) (first : Fin n)
    (hfirst : first.val = 0) (h1 : 1 ≤ τ first) :
    ¬ ∃ σ : Equiv.Perm (Fin n), ∀ i, |(τ + rhoB n) i| = rhoB n (σ i) := by
  rintro ⟨σ, hσ⟩
  have hle := rhoB_le n (σ first)
  have heq := hσ first
  have hfirstq : ((first : ℕ) : ℚ) = 0 := by simp [hfirst]
  have hge : (τ + rhoB n) first ≤ |(τ + rhoB n) first| := le_abs_self _
  simp only [Pi.add_apply, rhoB, hfirstq] at hge heq hle
  linarith

end SpinorFull
