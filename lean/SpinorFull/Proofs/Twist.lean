-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinorFull.Defs.Young
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

/-!
# Theorem 1.1: the deduction of `𝒯(1) ⊆ 𝒯`, and the chains of Section 7

Proofs of the rows `thm_1_1_partA`, `thm_1_1_twist_closed` and `sec7_chains` of
`SpinorFull.Paper.Statements`.

Part (A) is proved by strong induction on `h = n - w(β)`, using the paper's split according to
whether the second row has full width. Rows are counted from `0`: if every row `β_j` with
`1 ≤ j < n - w` is `< w`, then `β' ∈ Y_{h-1, w}` and the generator hypothesis applies; otherwise
`β_1 = w` (the second row has full width), and `β'` is nonzero, antitone, with `w(β') = w + 1` and
`h(β') ≤ h - 1`.
-/

@[expose] public section

namespace SpinorFull

open Finset

/-! ## General facts about `diagWidth`, `diagHeight`, `primeDiag` -/

theorem le_diagWidth {n : ℕ} (μ : Fin n → ℕ) (i : Fin n) : μ i ≤ diagWidth μ :=
  Finset.le_sup (f := μ) (mem_univ i)

theorem diagWidth_le {n : ℕ} (μ : Fin n → ℕ) (c : ℕ) (h : ∀ i, μ i ≤ c) : diagWidth μ ≤ c :=
  Finset.sup_le fun i _ => h i

theorem diagHeight_pos {n : ℕ} (μ : Fin n → ℕ) (h : μ ≠ 0) : 1 ≤ diagHeight μ := by
  obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (funext hc)
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

theorem diagHeight_le_of_zero {n : ℕ} (μ : Fin n → ℕ) (k : ℕ)
    (h : ∀ i : Fin n, k ≤ i.val → μ i = 0) : diagHeight μ ≤ k := by
  calc diagHeight μ ≤ (range k).card := by
        apply Finset.card_le_card_of_injOn (fun i : Fin n => i.val)
        · intro i hi
          have hi' : μ i ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
          have hik : i.val < k := by
            by_contra hc
            exact hi' (h i (by omega))
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr hik)
        · intro a _ b _ hab
          exact Fin.ext hab
    _ = k := card_range k

theorem diagWidth_ne_zero {n : ℕ} (μ : Fin n → ℕ) (h : 1 ≤ diagWidth μ) : μ ≠ 0 := by
  intro h0
  subst h0
  have : diagWidth (0 : Fin n → ℕ) ≤ 0 := diagWidth_le _ 0 fun i => by simp
  omega

/-- Row `i` of `β'`, unfolded. -/
theorem primeDiag_apply {n : ℕ} (β : Fin n → ℕ) (i : Fin n) (hi : i.val + 1 < n - diagWidth β) :
    primeDiag n β i = β ⟨i.val + 1, by omega⟩ + 1 := by
  unfold primeDiag
  split_ifs <;> first | rfl | omega

theorem primeDiag_zero {n : ℕ} (β : Fin n → ℕ) (i : Fin n)
    (hi : n - diagWidth β ≤ i.val + 1) : primeDiag n β i = 0 := by
  unfold primeDiag
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

theorem primeDiag_antitone {n : ℕ} (β : Fin n → ℕ) (hβ : Antitone β) :
    Antitone (primeDiag n β) := by
  intro i j hij
  have hij' : i.val ≤ j.val := hij
  by_cases hj : j.val + 1 < n - diagWidth β
  · rw [primeDiag_apply β j hj, primeDiag_apply β i (by omega)]
    have : β ⟨j.val + 1, by omega⟩ ≤ β ⟨i.val + 1, by omega⟩ :=
      hβ (show (⟨i.val + 1, _⟩ : Fin n) ≤ ⟨j.val + 1, _⟩ from by
        change i.val + 1 ≤ j.val + 1; omega)
    omega
  · rw [primeDiag_zero β j (by omega)]
    exact Nat.zero_le _

/-! ## Theorem 1.1, part (A) -/

section PartA

variable (n : ℕ) (InT : ℕ → (Fin n → ℕ) → Prop)
    (hgen : ∀ t : ℕ, t < n → ∀ μ : Fin n → ℕ, InRect t (n - 1 - t) μ → InT (2 * t) μ)
    (hstep : ∀ β : Fin n → ℕ, Antitone β → β ≠ 0 → diagHeight β + diagWidth β ≤ n →
      InT (2 * (n - diagWidth β) - 2) (primeDiag n β) → InT (2 * (n - diagWidth β)) β)

include hgen in
/-- Case `t(β) = 1` (or `h = 1`): `β' ∈ Y_{h-1, w}`, so the generator hypothesis gives
`InT (2h - 2) β'`. -/
theorem partA_prime_gen (β : Fin n → ℕ) (hβ : Antitone β) (hwn : diagWidth β + 1 ≤ n)
    (hsmall : ∀ j : Fin n, 1 ≤ j.val → j.val < n - diagWidth β → β j < diagWidth β) :
    InT (2 * (n - diagWidth β) - 2) (primeDiag n β) := by
  have hrect : InRect (n - diagWidth β - 1) (n - 1 - (n - diagWidth β - 1)) (primeDiag n β) := by
    refine ⟨primeDiag_antitone β hβ, fun i hi => primeDiag_zero β i (by omega), fun i => ?_⟩
    by_cases hi : i.val + 1 < n - diagWidth β
    · rw [primeDiag_apply β i hi]
      have := hsmall ⟨i.val + 1, by omega⟩ (by simp) hi
      omega
    · rw [primeDiag_zero β i (by omega)]
      exact Nat.zero_le _
  have h := hgen (n - diagWidth β - 1) (by omega) _ hrect
  have e : 2 * (n - diagWidth β - 1) = 2 * (n - diagWidth β) - 2 := by omega
  rwa [e] at h

/-- Case `t(β) ≥ 2`: some row `β_j`, `1 ≤ j < n - w`, equals `w`; then `β'` is nonzero, antitone,
`w(β') = w + 1` and `h(β') + w(β') ≤ n`. -/
theorem partA_prime_props (β : Fin n → ℕ) (hβ : Antitone β) (j : Fin n) (hj1 : 1 ≤ j.val)
    (hjh : j.val < n - diagWidth β) (hjw : diagWidth β ≤ β j) :
    Antitone (primeDiag n β) ∧ primeDiag n β ≠ 0 ∧
      diagWidth (primeDiag n β) = diagWidth β + 1 ∧
      diagHeight (primeDiag n β) + diagWidth (primeDiag n β) ≤ n := by
  have h0 : (0 : ℕ) + 1 < n - diagWidth β := by omega
  have hone : β ⟨0 + 1, by omega⟩ = diagWidth β := by
    have h1 : β j ≤ β ⟨0 + 1, by omega⟩ := hβ (show (⟨0 + 1, _⟩ : Fin n) ≤ j from by
      change 0 + 1 ≤ j.val; omega)
    have h2 := le_diagWidth β ⟨0 + 1, by omega⟩
    omega
  have hp0 : primeDiag n β ⟨0, by omega⟩ = diagWidth β + 1 := by
    rw [primeDiag_apply β ⟨0, by omega⟩ h0]
    exact congrArg (· + 1) hone
  have hw : diagWidth (primeDiag n β) = diagWidth β + 1 := by
    apply le_antisymm
    · apply diagWidth_le
      intro i
      by_cases hi : i.val + 1 < n - diagWidth β
      · rw [primeDiag_apply β i hi]
        have := le_diagWidth β ⟨i.val + 1, by omega⟩
        omega
      · rw [primeDiag_zero β i (by omega)]
        exact Nat.zero_le _
    · rw [← hp0]
      exact le_diagWidth _ _
  refine ⟨primeDiag_antitone β hβ, diagWidth_ne_zero _ (by omega), hw, ?_⟩
  have hh : diagHeight (primeDiag n β) ≤ n - diagWidth β - 1 :=
    diagHeight_le_of_zero _ _ fun i hi => primeDiag_zero β i (by omega)
  omega

include hgen hstep in
theorem partA_aux : ∀ k : ℕ, ∀ β : Fin n → ℕ, n - diagWidth β = k → Antitone β → β ≠ 0 →
    diagHeight β + diagWidth β ≤ n → InT (2 * (n - diagWidth β)) β := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro β hk hβ hne hhw
    have hH := diagHeight_pos β hne
    apply hstep β hβ hne hhw
    by_cases hsmall : ∀ j : Fin n, 1 ≤ j.val → j.val < n - diagWidth β → β j < diagWidth β
    · exact partA_prime_gen n InT hgen β hβ (by omega) hsmall
    · push Not at hsmall
      obtain ⟨j, hj1, hjh, hjw⟩ := hsmall
      obtain ⟨ha, hne', hw', hhw'⟩ := partA_prime_props n β hβ j hj1 hjh hjw
      have h := ih (n - diagWidth (primeDiag n β)) (by omega) (primeDiag n β) rfl ha hne' hhw'
      have e : 2 * (n - diagWidth (primeDiag n β)) = 2 * (n - diagWidth β) - 2 := by omega
      rwa [e] at h

end PartA

theorem thm_1_1_partA_proof (n : ℕ) (InT : ℕ → (Fin n → ℕ) → Prop)
    (hgen : ∀ t : ℕ, t < n → ∀ μ : Fin n → ℕ, InRect t (n - 1 - t) μ → InT (2 * t) μ)
    (hstep : ∀ β : Fin n → ℕ, Antitone β → β ≠ 0 → diagHeight β + diagWidth β ≤ n →
      InT (2 * (n - diagWidth β) - 2) (primeDiag n β) → InT (2 * (n - diagWidth β)) β) :
    ∀ β : Fin n → ℕ, Antitone β → β ≠ 0 → diagHeight β + diagWidth β ≤ n →
      InT (2 * (n - diagWidth β)) β :=
  fun β => partA_aux n InT hgen hstep _ β rfl

/-! ## Theorem 1.1: `𝒯(1) ⊆ 𝒯` on the generators -/

/-- `𝒯(1) ⊆ 𝒯` on the generators, from part (A) and the endpoint `InT (2n) ∅` of part (B). -/
theorem twist_closed_of_hB (n : ℕ) (InT : ℕ → (Fin n → ℕ) → Prop)
    (hgen : ∀ t : ℕ, t < n → ∀ μ : Fin n → ℕ, InRect t (n - 1 - t) μ →
      InT (2 * t) μ ∧ InT (2 * t + 1) μ)
    (hstep : ∀ β : Fin n → ℕ, Antitone β → β ≠ 0 → diagHeight β + diagWidth β ≤ n →
      InT (2 * (n - diagWidth β) - 2) (primeDiag n β) → InT (2 * (n - diagWidth β)) β)
    (hB : InT (2 * n) 0) :
    ∀ t : ℕ, t < n → ∀ μ : Fin n → ℕ, InRect t (n - 1 - t) μ →
      InT (2 * t + 1) μ ∧ InT (2 * t + 2) μ := by
  intro t ht μ hμ
  refine ⟨(hgen t ht μ hμ).2, ?_⟩
  obtain ⟨hanti, hzero, hbound⟩ := hμ
  have hwle : diagWidth μ ≤ n - 1 - t := diagWidth_le μ _ hbound
  by_cases htop : t + 1 = n
  · -- `t = n - 1`: `μ = ∅`, and part (B) applies.
    have h0 : μ = 0 := funext fun i => by
      have := hbound i
      simp only [Pi.zero_apply]
      omega
    subst h0
    have e : 2 * t + 2 = 2 * n := by omega
    rw [e]
    exact hB
  by_cases hnarrow : diagWidth μ ≤ n - 1 - (t + 1)
  · -- `μ ∈ Y_{t+1, n-2-t}`: a generator of the next block.
    have hrect : InRect (t + 1) (n - 1 - (t + 1)) μ :=
      ⟨hanti, fun i hi => hzero i (by omega), fun i => (le_diagWidth μ i).trans hnarrow⟩
    have h := (hgen (t + 1) (by omega) μ hrect).1
    have e : 2 * (t + 1) = 2 * t + 2 := by omega
    rwa [e] at h
  · -- `w(μ) = n - 1 - t`: part (A).
    have hH : diagHeight μ ≤ t := diagHeight_le_of_zero μ t hzero
    have h := thm_1_1_partA_proof n InT (fun s hs ν hν => (hgen s hs ν hν).1) hstep μ hanti
      (diagWidth_ne_zero μ (by omega)) (by omega)
    have e : 2 * (n - diagWidth μ) = 2 * t + 2 := by omega
    rwa [e] at h

/-- Part (B): `InT (2n) ∅` from the column step. The columns `(1^k)`, `1 ≤ k ≤ n-1`, have width
`1`, so part (A) gives `InT (2n-2) (1^k)`; the empty diagram is a generator of `𝒜_{2n-2}` and of
`𝒜_{2n-1}`. -/
theorem thm_1_1_partB_proof (n : ℕ) (InT : ℕ → (Fin n → ℕ) → Prop)
    (hgen : ∀ t : ℕ, t < n → ∀ μ : Fin n → ℕ, InRect t (n - 1 - t) μ →
      InT (2 * t) μ ∧ InT (2 * t + 1) μ)
    (hstep : ∀ β : Fin n → ℕ, Antitone β → β ≠ 0 → diagHeight β + diagWidth β ≤ n →
      InT (2 * (n - diagWidth β) - 2) (primeDiag n β) → InT (2 * (n - diagWidth β)) β)
    (hcol : InT (2 * n - 1) 0 → (∀ μ : Fin n → ℕ, InRect (n - 1) 1 μ → InT (2 * n - 2) μ) →
      InT (2 * n) 0)
    (hn : 1 ≤ n) :
    InT (2 * n) 0 := by
  have hz : InRect (n - 1) (n - 1 - (n - 1)) (0 : Fin n → ℕ) :=
    ⟨fun _ _ _ => le_rfl, fun _ _ => rfl, fun _ => Nat.zero_le _⟩
  have hg0 := hgen (n - 1) (by omega) 0 hz
  apply hcol
  · have e : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
    rw [← e]
    exact hg0.2
  · intro μ hμ
    by_cases h0 : μ = 0
    · subst h0
      have e : 2 * (n - 1) = 2 * n - 2 := by omega
      rw [← e]
      exact hg0.1
    · obtain ⟨hanti, hzero, hbound⟩ := hμ
      have hw1 : diagWidth μ ≤ 1 := diagWidth_le μ 1 hbound
      have hwpos : 1 ≤ diagWidth μ := by
        by_contra hlt
        apply h0
        funext i
        have := le_diagWidth μ i
        simp only [Pi.zero_apply]
        omega
      have hH : diagHeight μ ≤ n - 1 := diagHeight_le_of_zero μ (n - 1) hzero
      have h := thm_1_1_partA_proof n InT (fun s hs ν hν => (hgen s hs ν hν).1) hstep μ hanti
        h0 (by omega)
      have e : 2 * (n - diagWidth μ) = 2 * n - 2 := by omega
      rwa [e] at h

/-- `𝒯(1) ⊆ 𝒯` on the generators, with part (B) obtained from the column step. -/
theorem thm_1_1_twist_closed_proof (n : ℕ) (InT : ℕ → (Fin n → ℕ) → Prop)
    (hgen : ∀ t : ℕ, t < n → ∀ μ : Fin n → ℕ, InRect t (n - 1 - t) μ →
      InT (2 * t) μ ∧ InT (2 * t + 1) μ)
    (hstep : ∀ β : Fin n → ℕ, Antitone β → β ≠ 0 → diagHeight β + diagWidth β ≤ n →
      InT (2 * (n - diagWidth β) - 2) (primeDiag n β) → InT (2 * (n - diagWidth β)) β)
    (hcol : InT (2 * n - 1) 0 → (∀ μ : Fin n → ℕ, InRect (n - 1) 1 μ → InT (2 * n - 2) μ) →
      InT (2 * n) 0) :
    ∀ t : ℕ, t < n → ∀ μ : Fin n → ℕ, InRect t (n - 1 - t) μ →
      InT (2 * t + 1) μ ∧ InT (2 * t + 2) μ := by
  intro t ht
  exact twist_closed_of_hB n InT hgen hstep (thm_1_1_partB_proof n InT hgen hstep hcol (by omega))
    t ht

/-! ## Section 7 -/

/-- The finite check behind Section 7.1, over all diagrams with entries `< 4`. -/
theorem sec7_classify_fin : ∀ a < 4, ∀ b < 4, ∀ c < 4, ∀ d < 4,
    ((∀ i j : Fin 4, i ≤ j → (![a, b, c, d] : Fin 4 → ℕ) j ≤ (![a, b, c, d] : Fin 4 → ℕ) i) ∧
      (![a, b, c, d] : Fin 4 → ℕ) ≠ 0 ∧
      diagHeight (![a, b, c, d] : Fin 4 → ℕ) + diagWidth (![a, b, c, d] : Fin 4 → ℕ) ≤ 4 ∧
      2 ≤ topRows (![a, b, c, d] : Fin 4 → ℕ)) ↔
    ((![a, b, c, d] : Fin 4 → ℕ) = ![1, 1, 0, 0] ∨ (![a, b, c, d] : Fin 4 → ℕ) = ![1, 1, 1, 0] ∨
      (![a, b, c, d] : Fin 4 → ℕ) = ![2, 2, 0, 0]) := by
  set_option synthInstance.maxSize 2000 in
  set_option synthInstance.maxHeartbeats 200000 in
  decide

/-- `sec7_classify_fin`, for one diagram with entries `< 4`, with `Antitone` folded back. -/
theorem sec7_classify_bounded (a b c d : ℕ) (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) :
    (Antitone (![a, b, c, d] : Fin 4 → ℕ) ∧ (![a, b, c, d] : Fin 4 → ℕ) ≠ 0 ∧
      diagHeight (![a, b, c, d] : Fin 4 → ℕ) + diagWidth (![a, b, c, d] : Fin 4 → ℕ) ≤ 4 ∧
      2 ≤ topRows (![a, b, c, d] : Fin 4 → ℕ)) ↔
    ((![a, b, c, d] : Fin 4 → ℕ) = ![1, 1, 0, 0] ∨ (![a, b, c, d] : Fin 4 → ℕ) = ![1, 1, 1, 0] ∨
      (![a, b, c, d] : Fin 4 → ℕ) = ![2, 2, 0, 0]) := by
  rw [← sec7_classify_fin a ha b hb c hc d hd]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun i j hij => h1 hij, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun i j hij => h1 i j hij, h2, h3, h4⟩

theorem sec7_classify (β : Fin 4 → ℕ) :
    (Antitone β ∧ β ≠ 0 ∧ diagHeight β + diagWidth β ≤ 4 ∧ 2 ≤ topRows β) ↔
      β = ![1, 1, 0, 0] ∨ β = ![1, 1, 1, 0] ∨ β = ![2, 2, 0, 0] := by
  constructor
  · rintro ⟨ha, hne, hhw, ht⟩
    have hH := diagHeight_pos β hne
    have hb : ∀ i, β i < 4 := fun i => by
      have := le_diagWidth β i
      omega
    have hβ : β = ![β 0, β 1, β 2, β 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hβ] at ha hne hhw ht ⊢
    exact (sec7_classify_bounded _ _ _ _ (hb 0) (hb 1) (hb 2) (hb 3)).mp ⟨ha, hne, hhw, ht⟩
  · rintro (h | h | h) <;> subst h
    · exact (sec7_classify_bounded 1 1 0 0 (by omega) (by omega) (by omega) (by omega)).mpr
        (Or.inl rfl)
    · exact (sec7_classify_bounded 1 1 1 0 (by omega) (by omega) (by omega) (by omega)).mpr
        (Or.inr (Or.inl rfl))
    · exact (sec7_classify_bounded 2 2 0 0 (by omega) (by omega) (by omega) (by omega)).mpr
        (Or.inr (Or.inr rfl))

theorem sec7_chains_proof :
    (∀ β : Fin 4 → ℕ, (Antitone β ∧ β ≠ 0 ∧ diagHeight β + diagWidth β ≤ 4 ∧ 2 ≤ topRows β) ↔
      β = ![1, 1, 0, 0] ∨ β = ![1, 1, 1, 0] ∨ β = ![2, 2, 0, 0]) ∧
    primeDiag 4 ![2, 2, 0, 0] = ![3, 0, 0, 0] ∧ primeDiag 4 ![3, 0, 0, 0] = 0 ∧
    primeDiag 5 ![1, 1, 1, 1, 0] = ![2, 2, 2, 0, 0] ∧
    primeDiag 5 ![2, 2, 2, 0, 0] = ![3, 3, 0, 0, 0] ∧
    primeDiag 5 ![3, 3, 0, 0, 0] = ![4, 0, 0, 0, 0] ∧ primeDiag 5 ![4, 0, 0, 0, 0] = 0 ∧
    primeDiag 6 ![1, 1, 1, 1, 1, 0] = ![2, 2, 2, 2, 0, 0] ∧
    primeDiag 6 ![2, 2, 2, 2, 0, 0] = ![3, 3, 3, 0, 0, 0] ∧
    primeDiag 6 ![3, 3, 3, 0, 0, 0] = ![4, 4, 0, 0, 0, 0] ∧
    primeDiag 6 ![4, 4, 0, 0, 0, 0] = ![5, 0, 0, 0, 0, 0] ∧
    primeDiag 6 ![5, 0, 0, 0, 0, 0] = 0 :=
  ⟨sec7_classify, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

end SpinorFull
