-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinorFull.Proofs.Twist
public import SpinorFull.Proofs.Triangulated

/-!
# Part (A) of Theorem 1.1 in a pretriangulated category

The induction of `thm_1_1_partA_proof`, applied to the property `T (E i β)`; its step is the
triangle step `partA_triangle_step`.
-/

@[expose] public section

namespace SpinorFull

open CategoryTheory Limits Pretriangulated

theorem thm_1_1_partA_triangulated_proof {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C]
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
  thm_1_1_partA_proof n (fun i β => T (E i β)) hgen
    (fun β hβ hne hhw hprev =>
      partA_triangle_step T _ (M β) _ (diagWidth β : ℤ) hprev (hM β hβ hne hhw)
        (htri β hβ hne hhw))

end SpinorFull
