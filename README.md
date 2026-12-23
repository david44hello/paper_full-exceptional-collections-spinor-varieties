# Kuznetsov–Polishchuk Conjecture Solved for Every Spinor Variety

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/MEXXK.XFKDA  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25563628  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25345200  
**Hexagon:** https://hexagonmath.org/2612.03672  

## Summary

For every spinor variety `X_n = OGr(n, 2n + 1) ≅ OGr^+(n + 1, 2n + 2)` (`n >= 2`) over an algebraically closed field of characteristic zero, we prove that the Kuznetsov–Polishchuk exceptional collection of length `2^n = rk K_0(X_n)` in `D^b(X_n)` is full, establishing the existence of a full exceptional collection as predicted by Dubrovin's conjecture for all spinor varieties. On each orthogonal Grassmannian `OGr(w, 2n + 1)`, we introduce an admissible subcategory combining one spinor block with a block of Schur functors of the dual tautological bundle, transport spinor-twisted bundles to `X_n` via the isotropic flag variety `OFl(w, n; 2n + 1)` to produce canonical exact triangles relating `O(-1)` and `O(1)` twists, and conclude fullness by Orlov's generation criterion.

## Repository Contents

- `paper/full_exceptional_collections_spinor_varieties_v2.pdf` — Frozen `v2` manuscript PDF (22 pages).
- `paper/full_exceptional_collections_spinor_varieties_v2.tex` — Standalone public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_full-exceptional-collections-spinor-varieties/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_full-exceptional-collections-spinor-varieties/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_full-exceptional-collections-spinor-varieties/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 19 of 27 checked statements are proved unconditionally (Young-diagram and collection-length counts in Sections 1.1 and 3.1, Pieri bounds in Proposition 3.2, the pretriangulated filtration step of Proposition 3.2 and Theorem 1.1 part B, Borel–Weil–Bott weight calculations in Propositions 3.1, 4.1, 4.2, 5.2, and 7.1 and Lemma 5.1 condition 2, the invariant-weight criterion, and the diagram chains of Section 7), and 8 (the Young-diagram induction step of Proposition 3.2, the weight steps of Lemma 5.1 condition 1 and Proposition 5.2 Step 1 Case A, the triangulated argument of Proposition 6.1, and the four induction and twist-closure deductions of Theorem 1.1) are proved from unformalized premises established in the paper's own text: base membership and the filtration step for Proposition 3.2, the Levi branching bounds of Lemma 2.4 for Lemma 5.1 and Proposition 5.2, and the derived-category statements of Propositions 4.1, 4.2 part 3, 5.2, and 6.1 together with Lemmas 2.1 and 2.3 for Proposition 6.1 and Theorem 1.1, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.1, Corollary 1.2, Lemmas 2.1–2.4 and 5.1, Propositions 3.1, 3.2, 4.1, 4.2, 5.2, 6.1, and 7.1, the K-theory rank check of Section 7.1, Orlov's generation criterion, and the derived-category, equivariant-bundle, and Borel–Weil–Bott geometric arguments are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:40:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
