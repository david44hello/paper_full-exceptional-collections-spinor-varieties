# What is proved, and what is outside the formalization

The paper proves that the Kuznetsov–Polishchuk exceptional collection on the spinor variety `X_n = OGr(n, 2n+1)` is full for every `n ≥ 2` (Theorem 1.1). The proof works in bounded derived categories of coherent sheaves on orthogonal Grassmannians and flag varieties and uses the Borel–Weil–Bott theorem. Lean's mathematical library has abstract derived and triangulated categories, but not yet the bounded derived categories of coherent sheaves on orthogonal Grassmannians and flag varieties, their equivariant vector bundles and pushforwards, or the Borel–Weil–Bott theorem, so Theorem 1.1 and Corollary 1.2 are not formalized here. This folder proves, for every `n`, selected steps of the proof: the counts, selected weight calculations to which the paper applies the Borel–Weil–Bott theorem, the induction of Proposition 3.2, and the deduction and triangulated-category arguments of Proposition 6.1 and of the proof of Theorem 1.1. Where a step uses the paper's statements about derived categories of sheaves, those statements enter as explicit hypotheses. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the paper's main claims and selected proof steps, each with its Lean theorem or the reason it is not formalized.

## How the paper's objects are written in Lean

- **Young diagrams** (`SpinorFull/Defs/Young.lean`). A diagram with at most `m` rows is the vector of its row lengths, `μ : Fin m → ℕ`, weakly decreasing; rows are counted from `0`. `InRect a b μ` is the paper's `μ ∈ Y_{a,b}` (rows of index `≥ a` are empty, every row has length `≤ b`); a diagram may be padded with empty rows. `diagSize`, `diagHeight` and `diagWidth` are `|μ|`, `h(μ)` and `w(μ)`, and `topRows` is `t(μ)` for nonempty diagrams; `primeDiag n β` is `β' = (β_2 + 1, …, β_h + 1)` with `h = n − w(β)`; `transposeDiag` is the transpose; `PieriStrip μ̃ ν` says that `ν` arises from `μ̃` by adding at most one box to each row.
- **Weights** (`SpinorFull/Defs/Weights.lean`). A weight is a vector `Fin n → ℚ` in the basis `ε_1, …, ε_n`. `rhoB n = (n − 1/2, …, 1/2)` and `rhoA n = (n − 1, …, 0)`; `shiftB α κ = (α; κ) + ρ_{B_n}` and `shiftA α γ = (α; γ) + ρ_{A_{n−1}}`. In the type-`B` form of the Borel–Weil–Bott theorem the cohomology vanishes exactly when the shifted weight is not `BRegular` (a zero entry or two entries of equal absolute value), and otherwise sits in degree `bLength`; in the type-`A` form it vanishes exactly when two entries coincide, and otherwise sits in degree `invCount` (the number of inversions). The rows state these weight calculations; the Borel–Weil–Bott theorem itself is not formalized.
- **Membership in `𝒯`** (Theorem 1.1). A property `InT i β` of a twist `i` and a diagram `β` with `n` rows stands for "`ℰ^β(i)` lies in `𝒯`".
- **Triangulated categories.** Mathlib's pretriangulated categories; a triangulated subcategory is an `ObjectProperty` with `IsTriangulated`, closed under isomorphisms.

## What is proved

Using only Lean's three standard axioms, for every `n`:

- **Section 1.1:** `|Y_{h,w}| = C(h+w, h)`, and the blocks of the collection have `∑_{t=0}^{n−1} 2 |Y_{t,n−1−t}| = 2^n` objects in all.
- **Proposition 3.1:** the lengths `|Y_{w−1,h}| = C(n−1,h)`, `|Y_{w,h−1}| = C(n−1,w)` and their sum `C(n,w)`; the weight calculations of parts (2) and (3).
- **Proposition 3.2:** the Pieri bounds and the induction on `|μ|`; and the filtration step that ends the proof (in any pretriangulated category: if the total object and every graded piece but one lie in a triangulated subcategory, so does the remaining piece; the same step ends part (B) of Theorem 1.1).
- **Propositions 4.1 and 4.2(1)–(2):** the weight calculations on the fibres of `q` and `p`.
- **Lemma 5.1:** the weight calculations of conditions (1) and (2), and the containment `0 ⊆ μ ⊆ γ + (1^{h'})`, with the bounds of Lemma 2.4 as hypotheses.
- **Proposition 5.2:** In Step 1 the weight calculations cover Cases A, B and C, with exactly `w` inversions in the nonsingular branch of Case C. In Step 2 a first coordinate at least one rules out a rearrangement of `ρ`, and for nonnegative weights only the zero weight can give `ρ` after shifting, taking absolute values and sorting. In Step 3 the proofs cover the three fibre cases and bound the inversion count in row `b = 0` by `w` when the entries are distinct.
- **Proposition 7.1:** the shifted weight is regular exactly when `μ = β̄^T`, and then its entries are `1, …, n` and the degree is `|β|`.
- **Section 7:** the diagrams with `t(β) ≥ 2` on `X_4`, and the chains `β ↦ β'` on `X_4`, `X_5` and `X_6`.

Given the paper's statements about derived categories of sheaves as explicit hypotheses:

- **Theorem 1.1, the deduction of `𝒯(1) ⊆ 𝒯`:** part (A), part (B) and the closure of the generators under the twist, for every property `InT` that holds on the generators of `𝒯` and satisfies two steps: the triangle step (Propositions 5.2 and 6.1) and the column step (Lemma 2.1 and the filtration of `S_{B_n} ⊗ 𝒪(2n−1)`).
- **Theorem 1.1, part (A), in a pretriangulated category:** given the distinguished triangles of Proposition 5.2 and the membership of Proposition 6.1.
- **Proposition 6.1, the triangulated argument:** given Propositions 4.1, 4.2(3) and 5.2 (with Lemma 2.3) as hypotheses on a distinguished triangle and triangulated functors.

## Where a Lean proof takes another route

- **Theorem 1.1, part (A).** The paper inducts on `t(β)`; the Lean proof inducts on `h = n − w(β)`, with the paper's split according to whether the second row of `β` has full width.
- **Proposition 5.2, Case C.** In the surviving branch, the sorted weight is identified as the strictly decreasing vector with the same set of entries, without writing the sorting permutation.
- **The filtration step.** Two-out-of-three suffices; the octahedral axiom is not used.

## What is outside the formalization

- Theorem 1.1 and Corollary 1.2 themselves, with Orlov's generation theorem, the results of Kuznetsov–Polishchuk on the collection, and the semisimplicity of quantum cohomology by Chaput, Manivel and Perrin.
- Lemmas 2.1–2.4, and the statements about derived categories in Propositions 3.1, 3.2, 4.1, 4.2, 5.2, 6.1 and 7.1 and in Lemma 5.1.
- The Borel–Weil–Bott theorem, the Littlewood–Richardson and Pieri rules for representations, the branching bounds of Lemma 2.4, and the spectral sequences of Proposition 5.2.
- The relation in the equivariant Grothendieck group of `X_4` in Section 7.1.

## How this release was checked

- `bash scripts/check.sh` exits with the three lines shown in [README.md](README.md).
- For each of the 27 theorems, `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` (see [AUDIT.md](AUDIT.md) for all 27; `PrintAxioms.lean` prints eight of them). For the five theorems with the paper's statements as hypotheses, this concerns the deduction; the hypotheses themselves are not proved.
- Lean's kernel replay re-checked every declaration of the library.
- The exported declarations were checked again in seven checker runs, and all seven passed: Lean's kernel in default and paranoid mode, Lean4Lean, con-leche, con-ron, and NanoDa (the bundled version and version 0.4.32, two runs of one implementation).
- `lake comparator`, in standard mode, in `--paranoid` mode, and in standard mode with NanoDa 0.4.32, ended with `Your solution is okay!` each time.
