# Kuznetsov–Polishchuk Conjecture Solved for Every Spinor Variety

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Kuznetsov–Polishchuk Conjecture Solved for Every Spinor Variety*.

## Summary

For every spinor variety `X_n = OGr(n, 2n + 1) ≅ OGr^+(n + 1, 2n + 2)` (`n >= 2`) over an algebraically closed field of characteristic zero, we prove that the Kuznetsov–Polishchuk exceptional collection of length `2^n = rk K_0(X_n)` in `D^b(X_n)` is full, establishing the existence of a full exceptional collection as predicted by Dubrovin's conjecture for all spinor varieties. On each orthogonal Grassmannian `OGr(w, 2n + 1)`, we introduce an admissible subcategory combining one spinor block with a block of Schur functors of the dual tautological bundle, transport spinor-twisted bundles to `X_n` via the isotropic flag variety `OFl(w, n; 2n + 1)` to produce canonical exact triangles relating `O(-1)` and `O(1)` twists, and conclude fullness by Orlov's generation criterion.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/full_exceptional_collections_spinor_varieties_v1.pdf` | Frozen `v1` manuscript PDF (22 pages) |
| `paper/full_exceptional_collections_spinor_varieties.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`SpinorFull`, `22` unconditional `PROVED` + `5` conditional `PROVED GIVEN` = `27` mapped declarations across `14` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`22` unconditional `PROVED` + `5` conditional `PROVED GIVEN` = `27` mapped declarations, `0` custom axioms; Theorem 1.1 and Corollary 1.2 kept in paper):** Selected algebraic, weight, and triangulated steps of the proofs are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, including the counts of Sections 1.1 and 3, selected Borel–Weil–Bott weight calculations of Propositions 3.1, 4.1, 4.2, 5.2, and 7.1 and Lemma 5.1, the Young-diagram induction of Proposition 3.2, the pretriangulated filtration step, the chains of Section 7, and the conditional deductions of `T(1) ⊆ T` in Theorem 1.1 and Proposition 6.1 taking the paper's derived-category statements as hypotheses. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
