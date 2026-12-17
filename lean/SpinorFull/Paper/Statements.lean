-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinorFull.Defs.Young
public import SpinorFull.Defs.Weights
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import SpinorFull.Proofs.BWB_TypeA
public import SpinorFull.Proofs.BWB_TypeB
public import SpinorFull.Proofs.Counts
public import SpinorFull.Proofs.Twist
public import SpinorFull.Proofs.Maya
public import SpinorFull.Proofs.PartATriangulated
public import SpinorFull.Proofs.Triangulated
public import SpinorFull.Proofs.WeightsB

/-!
# The paper's claims

One theorem per formalized claim of the paper, named by the paper's numbering.

The paper works in bounded derived categories of coherent sheaves on orthogonal Grassmannians and
flag varieties and uses the Borel–Weil–Bott theorem; these are not formalized here. The rows below
are selected combinatorial and categorical steps of the paper, proved for every `n`:

* the counts of Section 1.1 and Proposition 3.1;
* weight computations to which the paper applies the Borel–Weil–Bott theorem (Propositions
  3.1, 4.1, 4.2, 5.2, 7.1 and Lemma 5.1): which vectors are singular, which are strictly
  decreasing, and the number of inversions;
* the induction of Proposition 3.2;
* the deduction of `𝒯(1) ⊆ 𝒯` in the proof of Theorem 1.1 (the case analysis of the generators,
  part (A), and the reduction of part (B) to the column diagrams), for
  any property `InT i β` ("`ℰ^β(i)` lies in `𝒯`") that satisfies the inputs the paper derives from
  Propositions 5.2 and 6.1, Lemma 2.1 and the filtration of `S_{B_n} ⊗ 𝒪(2n-1)`;
* the triangulated-category arguments of Proposition 6.1, of part (A) and of the filtration steps
  of Proposition 3.2 and part (B), in an arbitrary (pre)triangulated category;
* the chains of Section 7.
-/

@[expose] public section

namespace SpinorFull

open Finset

/-! ## Counts -/

/-- `|Y_{h,w}| = C(h + w, h)` (used in Section 1.1 and Proposition 3.1). -/
theorem card_Y (h w : ℕ) : {μ : Fin h → ℕ | InRect h w μ}.ncard = (h + w).choose h :=
  card_Y_proof h w

/-- Section 1.1: the blocks `𝒜_{2t}` and `𝒜_{2t+1} = 𝒜_{2t}(1)`, `0 ≤ t ≤ n - 1`, each consist of
`|Y_{t, n-1-t}|` objects, and `∑_{t=0}^{n-1} 2 |Y_{t, n-1-t}| = 2^n`. -/
theorem sec1_kp_length (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ range n, 2 * {μ : Fin t → ℕ | InRect t (n - 1 - t) μ}.ncard = 2 ^ n :=
  sec1_kp_length_proof n hn

/-- Proposition 3.1, the lengths: `|Y_{w-1,h}| = C(n-1, h)` (diagrams in `w` rows with
`μ_w = 0`), `|Y_{w,h-1}| = C(n-1, w)`, their sum is `C(n, w)`, and `|Y_{w,h}| = C(n, w)`, where
`n = w + h`. -/
theorem prop_3_1_length (w h : ℕ) (hw : 1 ≤ w) (hh : 1 ≤ h) :
    {μ : Fin w → ℕ | InRect (w - 1) h μ}.ncard = (w + h - 1).choose h ∧
    {μ : Fin w → ℕ | InRect w (h - 1) μ}.ncard = (w + h - 1).choose w ∧
    {μ : Fin w → ℕ | InRect (w - 1) h μ}.ncard + {μ : Fin w → ℕ | InRect w (h - 1) μ}.ncard =
      (w + h).choose w ∧
    {μ : Fin w → ℕ | InRect w h μ}.ncard = (w + h).choose w :=
  prop_3_1_length_proof w h hw hh

/-! ## Proposition 3.1: the Borel–Weil–Bott steps -/

/-- Proposition 3.1(2). Let `τ = (τ_1 ≥ ⋯ ≥ τ_w)` be integral with `τ_w ≥ -(h - 1)` and
`v = (τ; 0^h) + ρ_{B_n}`. If `τ_w < 0`, then `v` is not regular (the cohomology of `Σ^τ W^*`
vanishes). If `τ_w ≥ 0`, then `v` is strictly decreasing with positive entries and `ℓ = 0` (the
cohomology sits in degree `0`). -/
theorem prop_3_1_2_bwb (w h : ℕ) (τ : Fin w → ℤ) (hτ : Antitone τ) (last : Fin w)
    (hlast : last.val + 1 = w) (hlow : -((h : ℤ) - 1) ≤ τ last) :
    (τ last < 0 → ¬ BRegular (shiftB (fun i => (τ i : ℚ)) (fun _ : Fin h => (0 : ℚ)))) ∧
    (0 ≤ τ last →
      StrictAnti (shiftB (fun i => (τ i : ℚ)) (fun _ : Fin h => (0 : ℚ))) ∧
      (∀ i, 0 < shiftB (fun i => (τ i : ℚ)) (fun _ : Fin h => (0 : ℚ)) i) ∧
      bLength (shiftB (fun i => (τ i : ℚ)) (fun _ : Fin h => (0 : ℚ))) = 0) :=
  prop_3_1_2_bwb_proof w h τ hτ last hlast hlow

/-- Proposition 3.1(3). If `-(h - 1) ≤ τ_w ≤ 0`, then
`v = (τ - (1/2)^w; (1/2)^h) + ρ_{B_n}` is not regular: its `w`-th entry `h + τ_w` equals one of
its last `h` entries `(h, h - 1, …, 1)`. -/
theorem prop_3_1_3_bwb (w h : ℕ) (τ : Fin w → ℤ) (last : Fin w) (hlast : last.val + 1 = w)
    (hlow : -((h : ℤ) - 1) ≤ τ last) (hup : τ last ≤ 0) :
    ¬ BRegular (shiftB (fun i => (τ i : ℚ) - 1 / 2) (fun _ : Fin h => (1 / 2 : ℚ))) :=
  prop_3_1_3_bwb_proof w h τ last hlast hlow hup

/-! ## Proposition 3.2 -/

/-- Proposition 3.2, the Pieri step. Let `μ ∈ Y_{w,h}` with `μ_w ≥ 1` and `μ̃ = μ - (1^w)`. Then
`μ̃ ∈ Y_{w,h-1}`, and every `ν` obtained from `μ̃` by adding at most one box to each row, with at
most `w - 1` boxes added (`|ν| < |μ̃| + w`), lies in `Y_{w,h}` and has `|ν| < |μ|`. -/
theorem prop_3_2_pieri (w h : ℕ) (μ : Fin w → ℕ) (hμ : InRect w h μ) (last : Fin w)
    (hlast : last.val + 1 = w) (hpos : 1 ≤ μ last) :
    InRect w (h - 1) (fun i => μ i - 1) ∧
    ∀ ν : Fin w → ℕ, PieriStrip (fun i => μ i - 1) ν →
      diagSize ν < diagSize (fun i => μ i - 1) + w →
      InRect w h ν ∧ diagSize ν < diagSize μ :=
  prop_3_2_pieri_proof w h μ hμ last hlast hpos

/-- Proposition 3.2, the induction on `|μ|`. A property `P` of diagrams that holds on `Y_{w-1,h}`
(the diagrams with `μ_w = 0`), and that holds at `μ ∈ Y_{w,h}` with `μ_w ≥ 1` as soon as it holds at
every `ν` obtained from `μ - (1^w)` by adding at most one box to each row with `|ν| < |μ|`, holds on
all of `Y_{w,h}`. -/
theorem prop_3_2_induction (w h : ℕ) (last : Fin w) (hlast : last.val + 1 = w)
    (P : (Fin w → ℕ) → Prop) (hbase : ∀ μ, InRect (w - 1) h μ → P μ)
    (hstep : ∀ μ, InRect w h μ → 1 ≤ μ last →
      (∀ ν, PieriStrip (fun i => μ i - 1) ν → diagSize ν < diagSize μ → P ν) → P μ) :
    ∀ μ, InRect w h μ → P μ :=
  prop_3_2_induction_proof w h last hlast P hbase hstep

/-! ## Propositions 4.1 and 4.2: the Borel–Weil–Bott steps -/

/-- Proposition 4.1, on the fibre `OGr(h, 2h + 1)` of `q`. For `α ∈ Y_{h,h}` let
`v = (1/2 - α_h, …, 1/2 - α_1) + ρ_{B_h}`. If `v` is regular, then `{|v_1|, …, |v_h|} = {1, …, h}`;
its decreasing arrangement `(h, …, 1)` satisfies `(h, …, 1) - ρ_{B_h} = (1/2, …, 1/2)`. -/
theorem prop_4_1_bwb (h : ℕ) (α : Fin h → ℕ) (hα : InRect h h α)
    (hreg : BRegular ((fun j => (1 / 2 : ℚ) - α (Fin.rev j)) + rhoB h)) :
    univ.image (fun j => |((fun j => (1 / 2 : ℚ) - α (Fin.rev j)) + rhoB h) j|) =
      (Icc 1 h).image (fun m : ℕ => (m : ℚ)) ∧
    (fun i : Fin h => (h : ℚ) - i) - rhoB h = fun _ => 1 / 2 :=
  prop_4_1_bwb_proof h α hα hreg

/-- Proposition 4.2(1), on the fibre `Gr(w, 𝒰_n)` of `p`. For `μ ∈ Y_{w-1,h}` (written with
`μ_w = 0`) and `0 ≤ k ≤ h`, let `u^{(k)} = (μ - (1/2)^w; (1/2)^k, (-1/2)^{h-k}) + ρ_{A_{n-1}}`.
For `k ≥ 1` two entries of `u^{(k)}` coincide (the `w`-th and the `(w+1)`-st), so the piece
vanishes; `u^{(0)}` is strictly decreasing (degree `0`). -/
theorem prop_4_2_1_bwb (w h : ℕ) (hw : 1 ≤ w) (μ : Fin w → ℕ) (hμ : InRect (w - 1) h μ)
    (k : ℕ) (hk : k ≤ h) :
    (1 ≤ k → ¬ Function.Injective (shiftA (fun i => (μ i : ℚ) - 1 / 2)
        (fun j : Fin h => if j.val < k then (1 / 2 : ℚ) else -1 / 2))) ∧
    (k = 0 → StrictAnti (shiftA (fun i => (μ i : ℚ) - 1 / 2)
        (fun j : Fin h => if j.val < k then (1 / 2 : ℚ) else -1 / 2))) :=
  prop_4_2_1_bwb_proof w h hw μ hμ k hk

/-- Proposition 4.2(2). For `μ ∈ Y_{w,h-1}`, `(μ; 0^h) + ρ_{A_{n-1}}` is strictly decreasing
(degree `0`). -/
theorem prop_4_2_2_bwb (w h : ℕ) (μ : Fin w → ℕ) (hμ : InRect w (h - 1) μ) :
    StrictAnti (shiftA (fun i => (μ i : ℚ)) (fun _ : Fin h => (0 : ℚ))) :=
  prop_4_2_2_bwb_proof w h μ hμ

/-! ## Lemma 5.1 and Proposition 5.2: the Borel–Weil–Bott steps -/

/-- Lemma 5.1, condition (1). Let `η = (η_1 ≥ ⋯ ≥ η_{h'})` be half-integral with
`η_1 ≤ w' - 1/2`, and `u = ((1/2)^{w'}; η) + ρ_{A_{n-1}}`, `n = w' + h'`.
(i) If `η_1 ≥ 3/2`, two entries of `u` coincide (the piece vanishes).
(ii) If `η_1 ≤ 1/2`, `u` is strictly decreasing (degree `0`).
(iii) If `η_1 ≤ 1/2` and `-η_{h'+1-i} ≤ γ_i + 1/2` for all `i`, then
`μ = (1/2 - η_{h'}, …, 1/2 - η_1)` satisfies `0 ≤ μ_i ≤ γ_i + 1`, i.e. `0 ⊆ μ ⊆ γ + (1^{h'})`. -/
theorem lemma_5_1_bwb (w' h' : ℕ) (η : Fin h' → ℚ) (hη : Antitone η)
    (hhalf : ∀ i, IsHalfInt (η i)) (first : Fin h') (hfirst : first.val = 0)
    (htop : η first ≤ (w' : ℚ) - 1 / 2) :
    (3 / 2 ≤ η first → ¬ Function.Injective (shiftA (fun _ : Fin w' => (1 / 2 : ℚ)) η)) ∧
    (η first ≤ 1 / 2 → StrictAnti (shiftA (fun _ : Fin w' => (1 / 2 : ℚ)) η)) ∧
    (∀ γ : Fin h' → ℕ, η first ≤ 1 / 2 → (∀ i, -η (Fin.rev i) ≤ (γ i : ℚ) + 1 / 2) →
      ∀ i, 0 ≤ 1 / 2 - η (Fin.rev i) ∧ 1 / 2 - η (Fin.rev i) ≤ (γ i : ℚ) + 1) :=
  lemma_5_1_bwb_proof w' h' η hη hhalf first hfirst htop

/-- Lemma 5.1, condition (2), the fibre step: for weakly decreasing `α = (α_1, …, α_{h'})` with
`α_{h'} = 0`, the last entry of `(α - (1/2)^{h'}) + ρ_{B_{h'}}` is `0`, so the weight is singular
and `R^•q'_*` vanishes. -/
theorem lemma_5_1_cond2_bwb (h' : ℕ) (α : Fin h' → ℕ) (last : Fin h') (hlast : last.val + 1 = h')
    (hzero : α last = 0) :
    ((fun i => (α i : ℚ) - 1 / 2) + rhoB h') last = 0 ∧
    ¬ BRegular ((fun i => (α i : ℚ) - 1 / 2) + rhoB h') :=
  lemma_5_1_cond2_bwb_proof h' α last hlast hzero

/-- Lemma 5.1, condition (2), and Proposition 5.2, Step 2: the invariant step. If a weight `λ` has
all coordinates `≥ 0` and the absolute values of `λ + ρ_{B_n}` are a rearrangement of `ρ_{B_n}`
(so that the trivial representation `V^{[0]}` occurs in the Borel–Weil–Bott theorem), then
`λ = 0`. -/
theorem invariant_weight_zero (n : ℕ) (lam : Fin n → ℚ) (hnn : ∀ i, 0 ≤ lam i)
    (hperm : ∃ σ : Equiv.Perm (Fin n), ∀ i, |(lam + rhoB n) i| = rhoB n (σ i)) :
    lam = 0 :=
  invariant_weight_zero_proof n lam hnn hperm

/-- Proposition 5.2, Step 2: if `τ_1 ≥ 1`, then `(τ + ρ_{B_n})_1 ≥ n + 1/2` exceeds every entry
of `ρ_{B_n}`, so the absolute values of `τ + ρ_{B_n}` are not a rearrangement of `ρ_{B_n}` (no
`G`-invariant cohomology). -/
theorem prop_5_2_step2_bwb (n : ℕ) (τ : Fin n → ℚ) (first : Fin n) (hfirst : first.val = 0)
    (h1 : 1 ≤ τ first) :
    ¬ ∃ σ : Equiv.Perm (Fin n), ∀ i, |(τ + rhoB n) i| = rhoB n (σ i) :=
  prop_5_2_step2_bwb_proof n τ first hfirst h1

/-- Proposition 5.2, Step 1, Case A. Let `γ = (γ_1 ≥ ⋯ ≥ γ_h)` be half-integral with
`γ_1 ≤ -1/2` and `u = ((-1/2)^w; γ) + ρ_{A_{n-1}}`. Then `u` is strictly decreasing (degree `0`);
and if `-γ_{h+1-i} ≤ β_i + 1/2` for all `i`, then `μ = (-γ_h - 1/2, …, -γ_1 - 1/2)` satisfies
`0 ≤ μ_i ≤ β_i`, i.e. `0 ⊆ μ ⊆ β`. -/
theorem prop_5_2_caseA (w h : ℕ) (γ : Fin h → ℚ) (hγ : Antitone γ) (first : Fin h)
    (hfirst : first.val = 0) (hA : γ first ≤ -1 / 2) :
    StrictAnti (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) γ) ∧
    ∀ β : Fin h → ℕ, (∀ i, -γ (Fin.rev i) ≤ (β i : ℚ) + 1 / 2) →
      ∀ i, 0 ≤ -γ (Fin.rev i) - 1 / 2 ∧ -γ (Fin.rev i) - 1 / 2 ≤ (β i : ℚ) :=
  prop_5_2_caseA_proof w h γ hγ first hfirst hA

/-- Proposition 5.2, Step 1, Case B. If `γ` is half-integral and weakly decreasing with
`1/2 ≤ γ_1 ≤ w - 1/2`, then two entries of `u = ((-1/2)^w; γ) + ρ_{A_{n-1}}` coincide (the piece
vanishes). -/
theorem prop_5_2_caseB (w h : ℕ) (γ : Fin h → ℚ) (hhalf : ∀ i, IsHalfInt (γ i)) (first : Fin h)
    (hfirst : first.val = 0) (hB1 : 1 / 2 ≤ γ first) (hB2 : γ first ≤ (w : ℚ) - 1 / 2) :
    ¬ Function.Injective (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) γ) :=
  prop_5_2_caseB_proof w h γ hhalf first hfirst hB1 hB2

/-- Proposition 5.2, Step 1, Case C. Let `γ` be half-integral and weakly decreasing with
`γ_1 = w + 1/2`, and `u = ((-1/2)^w; γ) + ρ_{A_{n-1}}`. If `h ≥ 2` and `γ_2 ≥ 3/2`, two entries of
`u` coincide. If `γ_2 ≤ 1/2` (or `h = 1`), the entries of `u` are distinct, `u` has exactly `w`
inversions (degree `w`), and the strictly decreasing rearrangement of `u` is
`((1/2)^{w+1}, γ_2, …, γ_h) + ρ_{A_{n-1}}`. -/
theorem prop_5_2_caseC (w h : ℕ) (γ : Fin h → ℚ) (hγ : Antitone γ)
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
          (fun j : Fin h => if j.val = 0 then (1 / 2 : ℚ) else γ j))) :=
  prop_5_2_caseC_proof w h γ hγ hhalf first hfirst hC

/-- Proposition 5.2, Step 3, on the `ℙ^w`-fibre `Gr(w, W')` of `r` (with
`ρ_{A_w} = (w, w - 1, …, 0)`). For half-integral `k` with `|k| ≤ w + 1/2`, the vector
`((-1/2)^w; k) + ρ_{A_w} = (w - 1/2, …, 1/2; k)` is strictly decreasing if `k ≤ -1/2` (degree `0`),
has two equal entries if `1/2 ≤ k ≤ w - 1/2`, and if `k = w + 1/2` has distinct entries, exactly
`w` inversions (degree `w`) and decreasing rearrangement `(1/2)^{w+1} + ρ_{A_w}`. In degree `0`
the central `GL(W')`-weight `-w/2 + k` is at most `-(w+1)/2`. -/
theorem prop_5_2_step3_fiber (w : ℕ) (k : ℚ) (hk : IsHalfInt k) :
    (k ≤ -1 / 2 → StrictAnti (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) (fun _ : Fin 1 => k))) ∧
    (1 / 2 ≤ k → k ≤ (w : ℚ) - 1 / 2 →
      ¬ Function.Injective (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) (fun _ : Fin 1 => k))) ∧
    (k = (w : ℚ) + 1 / 2 →
      Function.Injective (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) (fun _ : Fin 1 => k)) ∧
      invCount (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) (fun _ : Fin 1 => k)) = w ∧
      univ.image (shiftA (fun _ : Fin w => (-1 / 2 : ℚ)) (fun _ : Fin 1 => k)) =
        univ.image (shiftA (fun _ : Fin w => (1 / 2 : ℚ)) (fun _ : Fin 1 => (1 / 2 : ℚ)))) ∧
    (k ≤ -1 / 2 → -(w : ℚ) / 2 + k ≤ -((w : ℚ) + 1) / 2) :=
  prop_5_2_step3_fiber_proof w k hk

/-- Proposition 5.2, Step 3, row `b = 0` of the Leray spectral sequence. Let `k` be half-integral
with `-(w + 1/2) ≤ k ≤ -1/2`, and `g = (g_2 ≥ ⋯ ≥ g_h)` half-integral with `g_j ≤ w + 1/2`
(`h = h' + 1`, `n = w + h`). If `u = ((-1/2)^w, k; g_2, …, g_h) + ρ_{A_{n-1}}` has distinct entries,
then `u` has at most `w` inversions; so the piece contributes only in degrees `≤ w`. -/
theorem prop_5_2_step3_row0 (w h' : ℕ) (k : ℚ) (hk : IsHalfInt k)
    (hklow : -((w : ℚ) + 1 / 2) ≤ k) (hkup : k ≤ -1 / 2)
    (g : Fin h' → ℚ) (hg : Antitone g) (hghalf : ∀ j, IsHalfInt (g j))
    (hgup : ∀ j, g j ≤ (w : ℚ) + 1 / 2)
    (hinj : Function.Injective
      (shiftA (Fin.append (fun _ : Fin w => (-1 / 2 : ℚ)) (fun _ : Fin 1 => k)) g)) :
    invCount (shiftA (Fin.append (fun _ : Fin w => (-1 / 2 : ℚ)) (fun _ : Fin 1 => k)) g) ≤ w :=
  prop_5_2_step3_row0_proof w h' k hk hklow hkup g hg hghalf hgup hinj

/-! ## Theorem 1.1: the deduction of `𝒯(1) ⊆ 𝒯` -/

/-- Theorem 1.1, part (A). Diagrams are written with `n` rows. Let
`InT i β` be any property ("`ℰ^β(i) ∈ 𝒯`") such that
* `InT (2t) μ` for every `μ ∈ Y_{t, n-1-t}`, `0 ≤ t ≤ n - 1` (the block `𝒜_{2t}`), and
* for every nonzero `β` with `h(β) + w(β) ≤ n`, writing `h = n - w(β)`: if `InT (2h - 2) β'`
  then `InT (2h) β` (the triangle `ℰ^{β'}(2h-2)[w] → (R^•p_*q^*𝒮_B^-(β))^*(2h-1) → ℰ^β(2h)`
  obtained from Propositions 5.2 and 6.1).

Then `InT (2(n - w(β))) β` for every nonzero `β` with `h(β) + w(β) ≤ n`. -/
theorem thm_1_1_partA (n : ℕ) (InT : ℕ → (Fin n → ℕ) → Prop)
    (hgen : ∀ t : ℕ, t < n → ∀ μ : Fin n → ℕ, InRect t (n - 1 - t) μ → InT (2 * t) μ)
    (hstep : ∀ β : Fin n → ℕ, Antitone β → β ≠ 0 → diagHeight β + diagWidth β ≤ n →
      InT (2 * (n - diagWidth β) - 2) (primeDiag n β) → InT (2 * (n - diagWidth β)) β) :
    ∀ β : Fin n → ℕ, Antitone β → β ≠ 0 → diagHeight β + diagWidth β ≤ n →
      InT (2 * (n - diagWidth β)) β :=
  thm_1_1_partA_proof n InT hgen hstep

/-- Theorem 1.1, part (B), reduced to the column diagrams. With `InT` as in `thm_1_1_partA`,
suppose `InT (2t) μ` and `InT (2t+1) μ` for every `μ ∈ Y_{t, n-1-t}`, `0 ≤ t ≤ n - 1`, the
triangle step of part (A), and the column step `hcol`: if `InT (2n-1) ∅` (`𝒪(2n-1) ∈ 𝒜_{2n-1}`, so `S_{B_n} ⊗ 𝒪(2n-1) ∈ 𝒯`)
and `InT (2n-2) μ` for every `μ ∈ Y_{n-1,1}` (the columns `(1^k)`, `0 ≤ k ≤ n-1`; by Lemma 2.1 these
give `Λ^k 𝒰_n^*(2n-2) ∈ 𝒯`), then `InT (2n) ∅` (the filtration of `S_{B_n} ⊗ 𝒪(2n-1)`). Then
`InT (2n) ∅`, i.e. `𝒪_{X_n}(2n) ∈ 𝒯`. -/
theorem thm_1_1_partB (n : ℕ) (InT : ℕ → (Fin n → ℕ) → Prop)
    (hgen : ∀ t : ℕ, t < n → ∀ μ : Fin n → ℕ, InRect t (n - 1 - t) μ →
      InT (2 * t) μ ∧ InT (2 * t + 1) μ)
    (hstep : ∀ β : Fin n → ℕ, Antitone β → β ≠ 0 → diagHeight β + diagWidth β ≤ n →
      InT (2 * (n - diagWidth β) - 2) (primeDiag n β) → InT (2 * (n - diagWidth β)) β)
    (hcol : InT (2 * n - 1) 0 → (∀ μ : Fin n → ℕ, InRect (n - 1) 1 μ → InT (2 * n - 2) μ) →
      InT (2 * n) 0)
    (hn : 1 ≤ n) :
    InT (2 * n) 0 :=
  thm_1_1_partB_proof n InT hgen hstep hcol hn

/-- Theorem 1.1, `𝒯(1) ⊆ 𝒯` on the generators. With `InT`, `hgen`, `hstep` and `hcol` as in
`thm_1_1_partB`, every generator `ℰ^μ(i)` of `𝒯` (`i ∈ {2t, 2t+1}`, `μ ∈ Y_{t, n-1-t}`) has
`InT (i + 1) μ`. -/
theorem thm_1_1_twist_closed (n : ℕ) (InT : ℕ → (Fin n → ℕ) → Prop)
    (hgen : ∀ t : ℕ, t < n → ∀ μ : Fin n → ℕ, InRect t (n - 1 - t) μ →
      InT (2 * t) μ ∧ InT (2 * t + 1) μ)
    (hstep : ∀ β : Fin n → ℕ, Antitone β → β ≠ 0 → diagHeight β + diagWidth β ≤ n →
      InT (2 * (n - diagWidth β) - 2) (primeDiag n β) → InT (2 * (n - diagWidth β)) β)
    (hcol : InT (2 * n - 1) 0 → (∀ μ : Fin n → ℕ, InRect (n - 1) 1 μ → InT (2 * n - 2) μ) →
      InT (2 * n) 0) :
    ∀ t : ℕ, t < n → ∀ μ : Fin n → ℕ, InRect t (n - 1 - t) μ →
      InT (2 * t + 1) μ ∧ InT (2 * t + 2) μ :=
  thm_1_1_twist_closed_proof n InT hgen hstep hcol

/-! ## The triangulated-category steps -/

section Triangulated

open CategoryTheory Limits Pretriangulated

/-- Theorem 1.1, part (A), in a pretriangulated category `C` (`D^b(X_n)`) with a triangulated
subcategory `T` (`𝒯`) closed under isomorphisms. Let `E i β` stand for `ℰ^β(i)` and `M β` for
`(R^•p_*q^*𝒮_B^-(β))^*(2h - 1)`. Suppose `E (2t) μ ∈ T` for `μ ∈ Y_{t,n-1-t}`, `M β ∈ T`
(Proposition 6.1), and for every nonzero `β` with `h(β) + w(β) ≤ n` there is a distinguished
triangle `ℰ^{β'}(2h - 2)[w] → M β → ℰ^β(2h) → ` (Proposition 5.2, dualized and twisted;
`w = w(β)`, `h = n - w`). Then `ℰ^β(2(n - w(β))) ∈ T` for every such `β`. -/
theorem thm_1_1_partA_triangulated {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    (T : ObjectProperty C) [T.IsTriangulated] [T.IsClosedUnderIsomorphisms]
    (n : ℕ) (E : ℕ → (Fin n → ℕ) → C) (M : (Fin n → ℕ) → C)
    (hgen : ∀ t : ℕ, t < n → ∀ μ : Fin n → ℕ, InRect t (n - 1 - t) μ → T (E (2 * t) μ))
    (hM : ∀ β : Fin n → ℕ, Antitone β → β ≠ 0 → diagHeight β + diagWidth β ≤ n → T (M β))
    (htri : ∀ β : Fin n → ℕ, Antitone β → β ≠ 0 → diagHeight β + diagWidth β ≤ n →
      ∃ D ∈ distTriang C,
        Nonempty (D.obj₁ ≅ (shiftFunctor C (diagWidth β : ℤ)).obj
          (E (2 * (n - diagWidth β) - 2) (primeDiag n β))) ∧
        Nonempty (D.obj₂ ≅ M β) ∧ Nonempty (D.obj₃ ≅ E (2 * (n - diagWidth β)) β)) :
    ∀ β : Fin n → ℕ, Antitone β → β ≠ 0 → diagHeight β + diagWidth β ≤ n →
      T (E (2 * (n - diagWidth β)) β) :=
  thm_1_1_partA_triangulated_proof T n E M hgen hM htri

/-- Proposition 6.1, the triangulated argument. Let `G : C ⥤ D` (`R^•p_*q^*`) and
`F : C ⥤ D` (`S_{B_n} ⊗ R^•p_*q^*`) be triangulated functors between pretriangulated categories
with `G X` a direct summand of `F X` for every `X`, let `P` (`𝒟_h(-1)`) be a triangulated
subcategory of `D` closed under isomorphisms, and let `X → S → Y → X[1]` be a distinguished
triangle in `C` (the decomposition of `𝒮_B^-(β)` along `D^b(Y_w) = ⟨𝒜_*^⊥, 𝒜_*⟩`). If `F X ∈ P`
(Proposition 4.2(3)), `F S ∈ P` (Proposition 5.2 and Lemma 2.3), and `F Y` is right orthogonal to
`P` (Proposition 4.1), then `G Y = 0` and `G` maps `X → S` to an isomorphism. -/
theorem prop_6_1_triangulated {C D : Type*} [Category C] [Category D]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive]
    [Pretriangulated C]
    [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ m : ℤ, (shiftFunctor D m).Additive]
    [Pretriangulated D]
    (F G : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [G.CommShift ℤ] [G.IsTriangulated]
    (hsummand : ∀ X : C, ∃ (i : G.obj X ⟶ F.obj X) (r : F.obj X ⟶ G.obj X), i ≫ r = 𝟙 _)
    (P : ObjectProperty D) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (Tr : Triangle C) (hTr : Tr ∈ distTriang C)
    (hX : P (F.obj Tr.obj₁)) (hS : P (F.obj Tr.obj₂))
    (hY : ∀ Z : D, P Z → ∀ f : Z ⟶ F.obj Tr.obj₃, f = 0) :
    IsZero (G.obj Tr.obj₃) ∧ IsIso (G.map Tr.mor₁) :=
  prop_6_1_triangulated_proof F G hsummand P Tr hTr hX hS hY

/-- The filtration step used at the end of Proposition 3.2 and of part (B) of Theorem 1.1, in a
pretriangulated category `C` with a triangulated subcategory `T` closed under isomorphisms. Let
`0 = F_0 → F_1 → ⋯ → F_m` come with distinguished triangles `F_k → F_{k+1} → G_k → F_k[1]`
(`k < m`; `G_k` the graded pieces), and let `F_m ∈ T` (`S_{B_n} ⊗ Σ^{μ̃} W^*`, resp.
`S_{B_n} ⊗ 𝒪(2n-1)`). If every piece `G_k` with `k ≠ j` lies in `T`, then so does `G_j`
(`𝒰^μ`, resp. `𝒪(2n)`). -/
theorem filtration_piece_triangulated {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    (T : ObjectProperty C) [T.IsTriangulated] [T.IsClosedUnderIsomorphisms]
    (m : ℕ) (Fil G : ℕ → C) (ι : ∀ k, Fil k ⟶ Fil (k + 1)) (π : ∀ k, Fil (k + 1) ⟶ G k)
    (δ : ∀ k, G k ⟶ (shiftFunctor C (1 : ℤ)).obj (Fil k))
    (htri : ∀ k, k < m → Triangle.mk (ι k) (π k) (δ k) ∈ distTriang C)
    (h0 : IsZero (Fil 0)) (hm : T (Fil m)) (j : ℕ) (hj : j < m)
    (hG : ∀ k, k < m → k ≠ j → T (G k)) :
    T (G j) :=
  filtration_piece_triangulated_proof T m Fil G ι π δ htri h0 hm j hj hG

end Triangulated

/-! ## Proposition 7.1 -/

/-- Proposition 7.1, the Borel–Weil–Bott computation. Let `h = h' + 1`, `n = w + h`,
`β = (w, β_2, …, β_h) ∈ Y_{h,w}` with `β_1 = w`, `β̄ = (β_2, …, β_h)`, and `μ ∈ Y_{w,h-1}`. Let
`v = (-μ_w - 1/2, …, -μ_1 - 1/2; w + 1/2, β_2 + 1/2, …, β_h + 1/2) + ρ_{B_n}`. Then `v` is regular
exactly when `μ = β̄^T`. In that case the entries of `v` are `1, …, n` (so the highest weight is
`(n, …, 1) - ρ_{B_n} = (1/2)^n`, that of `S_{B_n}`) and the degree is `ℓ = |β|`. -/
theorem prop_7_1_bwb (w h' : ℕ) (β : Fin (h' + 1) → ℕ) (hβ : InRect (h' + 1) w β)
    (hβ1 : β 0 = w) (μ : Fin w → ℕ) (hμ : InRect w h' μ) :
    (BRegular (shiftB (fun i => -(μ (Fin.rev i) : ℚ) - 1 / 2) (fun j => (β j : ℚ) + 1 / 2)) ↔
      μ = transposeDiag w (Fin.tail β)) ∧
    (μ = transposeDiag w (Fin.tail β) →
      univ.image (shiftB (fun i => -(μ (Fin.rev i) : ℚ) - 1 / 2) (fun j => (β j : ℚ) + 1 / 2)) =
        (Icc 1 (w + (h' + 1))).image (fun m : ℕ => (m : ℚ)) ∧
      bLength (shiftB (fun i => -(μ (Fin.rev i) : ℚ) - 1 / 2) (fun j => (β j : ℚ) + 1 / 2)) =
        diagSize β) :=
  prop_7_1_bwb_proof w h' β hβ hβ1 μ hμ

/-! ## Section 7 -/

/-- Sections 7.1 and 7.2. On `X_4`, the nonzero diagrams `β` with `h(β) + w(β) ≤ 4` and
`t(β) ≥ 2` are `(1,1)`, `(1,1,1)` and `(2,2)`; and the chains `β ↦ β'` traced in the paper:
`(2,2) → (3) → ∅` on `X_4`; `(1^4) → (2^3) → (3^2) → (4) → ∅` on `X_5`;
`(1^5) → (2^4) → (3^3) → (4^2) → (5) → ∅` on `X_6`. -/
theorem sec7_chains :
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
  sec7_chains_proof

end SpinorFull
