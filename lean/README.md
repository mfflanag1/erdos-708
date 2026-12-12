# Lean formalization of the whole proof

This directory machine-checks the whole proof in Lean 4 with Mathlib. The only assumptions are four published prime-number estimates of Rosser and Schoenfeld, stated as the hypothesis `RSHyp`. There is no `sorry`.

```lean
theorem Erdos708.erdos708 (h : RSHyp) (M K : ℕ) (A : Finset ℕ)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M) :
    ∃ B ⊆ Finset.Icc (K + 1) (K + M), B.card ≤ 2 * A.card ∧ (∏ a ∈ A, a) ∣ ∏ b ∈ B, b
```

**Trust base.** `#print axioms Erdos708.erdos708` lists the standard `propext`, `Classical.choice` and `Quot.sound`. It also lists four `native_decide` certificates, which trust Lean's compiler:

- `check_ok`: the §3.1 bounds for N ≤ 2500, covering every prime cutoff r ≤ N.
- `lcheck_ok`: the §3.3 chord inequality for 2500 < N ≤ 2·10⁶.
- `recip_sum_8192_q`: an exact rational bound on Σ_{p ≤ 8192} 1/p.
- `pp_sum_1000_q`: an exact rational bound on Σ_{p ≤ 1000} 1/(p(p−1)).

**`RSHyp`.** These are Rosser and Schoenfeld, Illinois J. Math. 6 (1962), pp. 69–70, as printed there:

- (3.2) π(x) < x/log x · (1 + 3/(2 log x)) for 1 < x.
- (3.5) x/log x < π(x) for 17 ≤ x.
- (3.17) log log x + B − 1/(2 log² x) < Σ_{p≤x} 1/p for 1 < x.
- (3.18) Σ_{p≤x} 1/p < log log x + B + 1/(2 log² x) for 286 ≤ x.

The hypothesis only asserts that some such constant B exists.

**The interval lemma.** `Lemma6` is the manuscript's (6). For every prime r and all s, N ≥ 0:

  Σ_{1 ≤ m ≤ N, P⁺(m) ≥ r} w_r(m) ≤ Σ_{s < m ≤ s+N} w_r(m),  where w_r(m) = 2^{−Σ_{q<r} v_q(m)}.

The lemmas `wr_eq` and `not_smooth_iff` in `Main.lean` show that the Lean definitions say exactly this. `erdos708_of_lemma6` proves the theorem from (6) alone, using only the standard axioms. `lemma6_of_RS` proves (6) from `RSHyp`.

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
| `L6Basic.lean` | §3 | F, G, R, interval sums, one-step recurrences in the cutoff, `RSHyp` |
| `L6Small.lean` | §3.1, §4.2 | `small_N`: (6) for N ≤ 2500 via certified bounds B ≤ Σ ≤ U |
| `L6Mid.lean` | §3.2 | `mid_case`: (6) for 3r ≤ N from shorter lengths |
| `L6Large.lean` | §3.3 | `large_r`: (6) for N/3 < r ≤ N, by site removal with the chord or tangent bound |
| `L6Tail.lean` | §4.1 | `tail_bound`: the estimate for N > 2·10⁶ from `RSHyp` |
| `L6Main.lean` | — | `lemma6_of_RS` (strong induction on N) and `erdos708` |

Some steps differ from the manuscript's wording but prove the same statements:

- **(2).** The manuscript argues by convexity and smoothing. The Lean proof uses E f(S) = t/2 − 1 + E(1 − S)₊ and bounds E(c − S)₊ ≤ max(c − t/2, min(c/2, (2c + 1 − t)/4), c/4) by induction on the list.
- **LP duality.** The Lean proof does not use general LP duality. It obtains the multipliers at an extreme optimal point from Farkas–Bartl.
- **§3.2 without (12).** The only loss in (11) is at ⌊N/p⌋ = 4. Lean bounds those five quotients directly from their residues mod 12, giving Σ ≤ 13/4. With that bound, every prime p ≥ 3 contributes a nonnegative term. The induction step therefore needs neither the prime-counting inequality (12) nor N > 2500.
- **§3.1 bounds.** In Lean, the lower bound is clipped at 0 at every prime step, not only at the end. This gives a value at least as large as the manuscript's B.
- **§4.1 constants.** Lean uses t ≥ 14 in place of 14.5. It bounds B < 0.2756 from (3.17) at x = 8192, and it uses log t + 1.06 in place of log t + 1.05.

## Build

Lean toolchain `v4.32.1`, Mathlib `v4.32.1`:

```sh
lake exe cache get        # downloads prebuilt Mathlib
lake build
lake env lean AxiomCheck.lean
```
