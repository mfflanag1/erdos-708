# Lean formalization of Sections 1–2

This directory machine-checks the reduction **interval lemma (6) ⇒ theorem** in Lean 4 with Mathlib. The proof is sorry-free and uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

```lean
theorem Erdos708.erdos708_of_lemma6 (h6 : Lemma6) (M K : ℕ) (A : Finset ℕ)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M) :
    ∃ B ⊆ Finset.Icc (K + 1) (K + M), B.card ≤ 2 * A.card ∧ (∏ a ∈ A, a) ∣ ∏ b ∈ B, b
```

`Lemma6` is the manuscript's (6). For every prime r and all s, N ≥ 0:

  Σ_{1 ≤ m ≤ N, P⁺(m) ≥ r} w_r(m) ≤ Σ_{s < m ≤ s+N} w_r(m),  where w_r(m) = 2^{−Σ_{q<r} v_q(m)}.

The lemmas `wr_eq` and `not_smooth_iff` in `Main.lean` show that the Lean definitions say exactly this. **(6) itself, which is §3–§4 of the manuscript, is not formalized.** It rests on the finite checks in `verify.py` and `independent.py` and on Rosser–Schoenfeld estimates.

## Files

| File | Manuscript | Content |
|---|---|---|
| `Farkas.lean` | §1.2 | Finite Farkas–Bartl lemma over ℝ |
| `LP.lean` | §1.2, (3)–(4) | `lp_round`: capped dual prices and vertex rounding for the residual covering LP |
| `S1Lemmas.lean` | §1.1 | Maximal matching, prime counting, disjoint reserved multiples |
| `Section1.lean` | §1.3 | `sec1`: the interface (★) = (1) + (2) implies the theorem |
| `Expect.lean` | §1 | Half-sample expectation `Ex` and its algebra |
| `Gap.lean` | (2) | `gap`: 2g ≥ min(1, (L − 1)₊) |
| `S2Basic.lean` | §2.1 | Price lists of integers, `H`, the mixed difference |
| `S2Decomp.lean` | (8) | Telescoping decomposition of H(x) |
| `S2Expand.lean` | (9) | Largest-index expansion with nonnegative coefficients |
| `S2Transfer.lean` | §2.3 | `Lemma6`; transfer of (6) to every nonnegative kernel and to multiples |
| `Section2.lean` | §2.3, (7) | At most one lost term per source, and (7) pays for it |
| `Main.lean` | (1) | `ineq1`, `star_of_lemma6`, `erdos708_of_lemma6` |

Two steps differ from the manuscript's wording but prove the same statements:

- **(2).** The manuscript argues by convexity and smoothing. The Lean proof uses E f(S) = t/2 − 1 + E(1 − S)₊ and bounds E(c − S)₊ ≤ max(c − t/2, min(c/2, (2c + 1 − t)/4), c/4) by induction on the list.
- **LP duality.** The Lean proof does not use general LP duality. It obtains the multipliers at an extreme optimal point from Farkas–Bartl.

## Build

Lean toolchain `v4.32.1`, Mathlib `v4.32.1`:

```sh
lake exe cache get        # downloads prebuilt Mathlib
lake build
lake env lean AxiomCheck.lean
```
