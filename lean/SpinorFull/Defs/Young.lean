-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Young diagrams as row-length vectors

A Young diagram with at most `m` rows is written as its vector of row lengths
`μ : Fin m → ℕ`, weakly decreasing (`Antitone μ`). Row `i` of the paper (counted from `1`) is
`μ ⟨i - 1, _⟩` here (counted from `0`).

* `InRect a b μ` is membership in the paper's `Y_{a,b}` (at most `a` nonzero rows, all of length
  at most `b`); when `m > a` the diagram is padded with zero rows, as in Section 2.2 of the paper.
* `diagSize`, `diagHeight`, `diagWidth` are `|μ|`, `h(μ)`, `w(μ)`.
* `topRows μ` is `t(β)` of Section 6: the number of rows of maximal width.
* `primeDiag n β` is `β' = (β_2 + 1, …, β_h + 1)` of Section 5, with `h = n - w(β)`.
* `transposeDiag b μ` is the transpose `μ^T`, with `b` rows.
* `PieriStrip μt ν` says that `ν` arises from `μt` by adding at most one box to each row
  (the constituents of `Λ^k W^* ⊗ Σ^{μt} W^*` in Pieri's rule).
-/

@[expose] public section

namespace SpinorFull

open Finset

/-- `μ ∈ Y_{a,b}`: the row lengths `μ` are weakly decreasing, every row of index `≥ a` is empty,
and every row has length at most `b`. -/
def InRect {m : ℕ} (a b : ℕ) (μ : Fin m → ℕ) : Prop :=
  Antitone μ ∧ (∀ i : Fin m, a ≤ i.val → μ i = 0) ∧ ∀ i : Fin m, μ i ≤ b

/-- The size `|μ| = μ_1 + μ_2 + ⋯`. -/
def diagSize {m : ℕ} (μ : Fin m → ℕ) : ℕ := ∑ i, μ i

/-- The height `h(μ)`: the number of nonzero rows. -/
def diagHeight {m : ℕ} (μ : Fin m → ℕ) : ℕ := (univ.filter fun i => μ i ≠ 0).card

/-- The width `w(μ)`: the largest row length (`0` for the empty diagram). -/
def diagWidth {m : ℕ} (μ : Fin m → ℕ) : ℕ := univ.sup μ

/-- `t(μ)`: the number of rows of maximal width `w(μ)`. -/
def topRows {m : ℕ} (μ : Fin m → ℕ) : ℕ := (univ.filter fun i => μ i = diagWidth μ).card

/-- `β'` of Section 5. For `β` written with `n` rows, `w = w(β)` and `h = n - w`, row `i` of `β'`
(counted from `0`) is `β_{i+2} + 1` when `i + 1 < h`, and `0` otherwise; that is,
`β' = (β_2 + 1, …, β_h + 1)` padded with zero rows. -/
def primeDiag (n : ℕ) (β : Fin n → ℕ) : Fin n → ℕ :=
  fun i =>
    if hi : i.val + 1 < n then
      if i.val + 1 < n - diagWidth β then β ⟨i.val + 1, hi⟩ + 1 else 0
    else 0

/-- The transpose `μ^T` with `b` rows: row `j` (counted from `0`) has length
`#{i | j < μ_i}`. -/
def transposeDiag {a : ℕ} (b : ℕ) (μ : Fin a → ℕ) : Fin b → ℕ :=
  fun j => (univ.filter fun i => j.val < μ i).card

/-- Pieri's rule for `Λ^k W^* ⊗ Σ^{μt} W^*`: `ν` is a Young diagram obtained from `μt` by adding
at most one box to each row (the number of added boxes is `k = |ν| - |μt|`). -/
def PieriStrip {m : ℕ} (μt ν : Fin m → ℕ) : Prop :=
  Antitone ν ∧ ∀ i : Fin m, μt i ≤ ν i ∧ ν i ≤ μt i + 1

end SpinorFull
