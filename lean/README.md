# Lean proofs: steps of the fullness proof for exceptional collections on spinor varieties

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_full-exceptional-collections-spinor-varieties).

This folder proves in Lean 4, with Lean's mathematical library, selected steps of the paper's proof that the Kuznetsov–Polishchuk exceptional collection on every spinor variety is full: the counts of Section 1.1 and Proposition 3.1; weight calculations to which the paper applies the Borel–Weil–Bott theorem in Propositions 3.1, 4.1, 4.2, 5.2 and 7.1 and Lemma 5.1; the induction on Young diagrams of Proposition 3.2; the filtration step of Proposition 3.2 and of part (B), in any pretriangulated category; and the chains of Section 7. The deduction of `𝒯(1) ⊆ 𝒯` in the proof of Theorem 1.1 (including its induction on Young diagrams) and the triangulated-category argument of Proposition 6.1 are proved with the paper's statements about derived categories of sheaves as explicit hypotheses. Every theorem uses only Lean's three standard axioms. Theorem 1.1 and Corollary 1.2 themselves are not formalized: Lean's library does not yet contain the bounded derived categories of coherent sheaves on orthogonal Grassmannians and flag varieties, their equivariant vector bundles and pushforwards, or the Borel–Weil–Bott theorem.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 27 distinct declarations across 27 mapped rows (15 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
