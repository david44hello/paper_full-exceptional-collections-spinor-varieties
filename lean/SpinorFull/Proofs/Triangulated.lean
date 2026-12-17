-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.Triangulated

/-!
# The triangulated-category steps

* `partA_triangle_step`: the triangle step of Theorem 1.1, part (A).
* `prop_6_1_triangulated_proof`: Proposition 6.1.
* `filtration_piece_triangulated_proof`: the filtration step (only 2-out-of-3 is needed).
-/

@[expose] public section

namespace SpinorFull

section Triangulated

open CategoryTheory Limits Pretriangulated

/-- Part (A), the triangle step: if `A[w] → M → B → ` is distinguished (up to isomorphism) with
`A, M ∈ T`, then `B ∈ T`. -/
theorem partA_triangle_step {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    (T : ObjectProperty C) [T.IsTriangulated] [T.IsClosedUnderIsomorphisms]
    (A M B : C) (w : ℤ) (hA : T A) (hM : T M)
    (htri : ∃ D ∈ distTriang C, Nonempty (D.obj₁ ≅ (shiftFunctor C w).obj A) ∧
      Nonempty (D.obj₂ ≅ M) ∧ Nonempty (D.obj₃ ≅ B)) : T B := by
  obtain ⟨D, hD, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := htri
  have hAw : T ((shiftFunctor C w).obj A) := T.le_shift w A hA
  have h₁ : T D.obj₁ := T.prop_of_iso e₁.symm hAw
  have h₂ : T D.obj₂ := T.prop_of_iso e₂.symm hM
  exact T.prop_of_iso e₃ (T.ext_of_isTriangulatedClosed₃ D hD h₁ h₂)

theorem prop_6_1_triangulated_proof {C D : Type*} [Category C] [Category D]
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
    IsZero (G.obj Tr.obj₃) ∧ IsIso (G.map Tr.mor₁) := by
  have hFY : P (F.obj Tr.obj₃) :=
    P.ext_of_isTriangulatedClosed₃ (F.mapTriangle.obj Tr) (F.map_distinguished Tr hTr) hX hS
  have hFzero : IsZero (F.obj Tr.obj₃) :=
    (IsZero.iff_id_eq_zero _).2 (hY _ hFY (𝟙 _))
  have hGzero : IsZero (G.obj Tr.obj₃) := by
    obtain ⟨i, r, hir⟩ := hsummand Tr.obj₃
    rw [IsZero.iff_id_eq_zero, ← hir, hFzero.eq_of_tgt i 0, Limits.zero_comp]
  refine ⟨hGzero, ?_⟩
  exact (Triangle.isZero₃_iff_isIso₁ (G.mapTriangle.obj Tr) (G.map_distinguished Tr hTr)).1
    hGzero

/-- Upward half of the filtration step: `Fil k ∈ T` for `k ≤ j`. -/
theorem filtration_lower {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    (T : ObjectProperty C) [T.IsTriangulated] [T.IsClosedUnderIsomorphisms]
    (m : ℕ) (Fil G : ℕ → C) (ι : ∀ k, Fil k ⟶ Fil (k + 1)) (π : ∀ k, Fil (k + 1) ⟶ G k)
    (δ : ∀ k, G k ⟶ (shiftFunctor C (1 : ℤ)).obj (Fil k))
    (htri : ∀ k, k < m → Triangle.mk (ι k) (π k) (δ k) ∈ distTriang C)
    (h0 : IsZero (Fil 0)) (j : ℕ) (hj : j < m)
    (hG : ∀ k, k < m → k ≠ j → T (G k)) :
    ∀ k, k ≤ j → T (Fil k) := by
  intro k
  induction k with
  | zero => exact fun _ => T.prop_of_isZero h0
  | succ k ih =>
    intro hk
    exact T.ext_of_isTriangulatedClosed₂ _ (htri k (by omega)) (ih (by omega))
      (hG k (by omega) (by omega))

/-- Downward half of the filtration step: `Fil k ∈ T` for `j < k ≤ m`. -/
theorem filtration_upper {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    (T : ObjectProperty C) [T.IsTriangulated] [T.IsClosedUnderIsomorphisms]
    (m : ℕ) (Fil G : ℕ → C) (ι : ∀ k, Fil k ⟶ Fil (k + 1)) (π : ∀ k, Fil (k + 1) ⟶ G k)
    (δ : ∀ k, G k ⟶ (shiftFunctor C (1 : ℤ)).obj (Fil k))
    (htri : ∀ k, k < m → Triangle.mk (ι k) (π k) (δ k) ∈ distTriang C)
    (hm : T (Fil m)) (j : ℕ)
    (hG : ∀ k, k < m → k ≠ j → T (G k)) :
    ∀ d k, k + d = m → j < k → T (Fil k) := by
  intro d
  induction d with
  | zero =>
    intro k hk _
    rw [Nat.add_zero] at hk
    rw [hk]
    exact hm
  | succ d ih =>
    intro k hk hjk
    exact T.ext_of_isTriangulatedClosed₁ _ (htri k (by omega)) (ih (k + 1) (by omega) (by omega))
      (hG k (by omega) (by omega))

theorem filtration_piece_triangulated_proof {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C]
    [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    (T : ObjectProperty C) [T.IsTriangulated] [T.IsClosedUnderIsomorphisms]
    (m : ℕ) (Fil G : ℕ → C) (ι : ∀ k, Fil k ⟶ Fil (k + 1)) (π : ∀ k, Fil (k + 1) ⟶ G k)
    (δ : ∀ k, G k ⟶ (shiftFunctor C (1 : ℤ)).obj (Fil k))
    (htri : ∀ k, k < m → Triangle.mk (ι k) (π k) (δ k) ∈ distTriang C)
    (h0 : IsZero (Fil 0)) (hm : T (Fil m)) (j : ℕ) (hj : j < m)
    (hG : ∀ k, k < m → k ≠ j → T (G k)) :
    T (G j) := by
  have hlow : T (Fil j) :=
    filtration_lower T m Fil G ι π δ htri h0 j hj hG j le_rfl
  have hup : T (Fil (j + 1)) :=
    filtration_upper T m Fil G ι π δ htri hm j hG (m - (j + 1)) (j + 1) (by omega) (by omega)
  exact T.ext_of_isTriangulatedClosed₃ _ (htri j hj) hlow hup

end Triangulated

end SpinorFull
