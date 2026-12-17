-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Rat.Cast.Order

/-!
# Weights and the combinatorics of the Borel–Weil–Bott theorem

Weights of type `B_n` and `A_{n-1}` are vectors `Fin n → ℚ` in the standard basis
`ε_1, …, ε_n` (coordinate `i` of the paper, counted from `1`, is coordinate `i - 1` here).

* `rhoB n = (n - 1/2, n - 3/2, …, 1/2)` and `rhoA n = (n - 1, n - 2, …, 0)` (Section 2.1).
* `shiftB α κ = (α; κ) + ρ_{B_n}` and `shiftA α γ = (α; γ) + ρ_{A_{n-1}}` with `n = w + h`: the
  vectors to which the paper applies the two forms of the Borel–Weil–Bott theorem in Section 2.1.
* `BRegular v`: no coordinate of `v` is zero and the absolute values `|v_i|` are pairwise
  distinct. The type-`B` theorem gives zero cohomology exactly when `v` is not `BRegular`.
* `bLength v = #{i | v_i < 0} + #{i < j | v_i < v_j} + #{i < j | v_i + v_j < 0}`: the
  cohomological degree in the type-`B` theorem (Section 2.1, form 1).
* The type-`A` theorem gives zero exactly when `u` is not injective (two entries coincide), and
  otherwise the degree is `invCount u = #{i < j | u_i < u_j}` (Section 2.1, form 2).
* `IsHalfInt x`: `x ∈ 1/2 + ℤ`.
-/

@[expose] public section

namespace SpinorFull

open Finset

/-- `ρ_{B_n} = (n - 1/2, n - 3/2, …, 1/2)`. -/
def rhoB (n : ℕ) : Fin n → ℚ := fun i => (n : ℚ) - i - 1 / 2

/-- `ρ_{A_{n-1}} = (n - 1, n - 2, …, 0)`. -/
def rhoA (n : ℕ) : Fin n → ℚ := fun i => (n : ℚ) - 1 - i

/-- `(α; κ) + ρ_{B_n}` for `α` on the first `w` coordinates and `κ` on the last `h`. -/
def shiftB {w h : ℕ} (α : Fin w → ℚ) (κ : Fin h → ℚ) : Fin (w + h) → ℚ :=
  Fin.append α κ + rhoB (w + h)

/-- `(α; γ) + ρ_{A_{n-1}}` for `α` on the first `w` coordinates and `γ` on the last `h`. -/
def shiftA {w h : ℕ} (α : Fin w → ℚ) (γ : Fin h → ℚ) : Fin (w + h) → ℚ :=
  Fin.append α γ + rhoA (w + h)

/-- Type-`B` regularity: every coordinate is nonzero and the absolute values are pairwise
distinct. -/
def BRegular {n : ℕ} (v : Fin n → ℚ) : Prop :=
  (∀ i, v i ≠ 0) ∧ ∀ i j, i ≠ j → |v i| ≠ |v j|

/-- The number of inversions `#{i < j | u_i < u_j}`: the degree in the type-`A` theorem. -/
def invCount {n : ℕ} (u : Fin n → ℚ) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ u p.1 < u p.2).card

/-- The length `ℓ` of the Weyl group element of type `B_n` carrying `v` to its dominant
representative: `#{i | v_i < 0} + #{i < j | v_i < v_j} + #{i < j | v_i + v_j < 0}`. -/
def bLength {n : ℕ} (v : Fin n → ℚ) : ℕ :=
  (univ.filter fun i => v i < 0).card + invCount v +
    (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ v p.1 + v p.2 < 0).card

/-- `x` is a half-integer: `x ∈ 1/2 + ℤ`. -/
def IsHalfInt (x : ℚ) : Prop := ∃ z : ℤ, x = z + 1 / 2

end SpinorFull
