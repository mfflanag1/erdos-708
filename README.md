# Erdős problem #708 and the exact interval product bound

**New preprint · 13 December 2026** — [An eventual exact value for the Erdős–Surányi interval product problem](eventual/Eventual708.pdf) proves $g(n)=2n+1-w$ for all sufficiently large $n$, where $w$ is the least natural number with $w(w+1)\ge6n$. The proof gives no explicit threshold. [Lean sources and replay](eventual/) cover both this equality and the [earlier sharp asymptotic](sharp/Sharp708.pdf). Human refereeing is pending.

## Original result for every $n$

**Human refereeing is pending.** On 13 December 2026, [Erdős Problem a Day](https://erdosproblemaday.com/day/708-two-n-for-every-n-flanagan-lean-rebuilt) marked [revision 1 at `67c87ba`](https://github.com/mfflanag1/erdos-708/tree/67c87baa52d138f4d74a90188435cb289fb00c2b) **VERIFIED**. Its [AI review](https://erdosproblemaday.com/submission/yydptb) included a Lean rebuild and independent recomputation of the four finite checks. A separate AI audit is included in `audit/`.

The Lean 4 proof uses Mathlib and contains no `sorry`. It assumes four published Rosser–Schoenfeld estimates (1962) and trusts four `native_decide` computations. See [the Lean notes](lean/README.md) for the precise assumptions.

## Statement

Let M ≥ 1 and K ≥ 0 be integers, and let A ⊆ {1, …, M} have n elements. The claim is that some set B of distinct integers in {K+1, …, K+M} satisfies |B| ≤ 2n and ∏_{a∈A} a divides ∏_{b∈B} b. Divisibility counts every prime power with its multiplicity, and the shift K is unbounded. Taking M = max A answers Erdős's question whether g(n) ≤ 2n. See [erdosproblems.com/708](https://www.erdosproblems.com/708).

## Contents

| File | What it is |
|---|---|
| [Source](proof.md), [PDF](Erdos-708-exact.pdf) | The manuscript (revision 2, 13 December 2026) |
| [Reading guide](READING_GUIDE.md) | The correspondence between the manuscript and the Lean theorems |
| `verify.py` | Exact-arithmetic checks of the finite steps in Sections 3–4, plus diagnostics |
| `independent.py` | A second, separately written check of the same finite inequalities |
| `replay.txt` | Expected output of both scripts |
| `audit/AUDIT.md` | An independent step-by-step audit, keyed to equation numbers |
| `audit/scripts/` | The audit's own tests of (1), (2), (6) and the full construction, with outputs |
| `lean/` | Lean 4 / Mathlib proof of the theorem from the Rosser–Schoenfeld estimates (§1–§4), sorry-free |

## Proof outline

1. **§1.** Match some inputs to distinct prime factors (a maximal matching), and reserve multiples of the cofactors. The remaining prime demands are solved by a covering LP. Rounding up its vertex solution costs at most Σ(1 − z_p) over the dual prices. This cost is paid by the gap between f(L) and a half-sample term H. The bound is 2n + 1/2, which integrality brings down to 2n.
2. **§2.** The half-sample comparison (1) is reduced to an interval inequality (6) for the weight 2^{−Ω_{<r}(m)}. The reduction uses a telescoping expansion and a largest-index divisor expansion.
3. **§§3–4.** (6) is proved by induction on the length. Lengths up to 2,500 and up to 2,000,000 are covered by finite checks, and larger lengths by explicit Rosser–Schoenfeld estimates.

## Revision 2

The introduction credits [begcdn's asymptotic proof](https://github.com/begcdn/erdos-708/tree/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f) of 29 November and the earlier Lean developments of the 2n bound by [John Tripodo](https://github.com/jjtripodo-lgtm/erdos-708-unrestricted/tree/6219cdae3c8231dd1f90c8592f893a3cda472f8e) and [Rian-T](https://github.com/Rian-T/erdos-708/tree/d14b226db70f2bdb6c8d6d23ed21eea59cb3c69f) on 12 December. Section 3.2 now explains how the Lean proof uses residues modulo 12 to avoid (12). The theorem, Lean sources and verification scripts are unchanged.

## Revision 1

The audit found one slip, in §4.1. The bound for π(N/10) in (12) used the factor 1 + 1.5/v, but log(N/10) < v. Revision 1 uses 1 + 1.5/(v − 0.7) instead. The corrected inequality reads 0.39785 < 2/5, and both scripts now check it. No other step changed.

## Reproduce

Python 3.10 or later, standard library only:

```sh
python3 verify.py        # about 20 s, ends with PASS
python3 independent.py   # about 5 s, ends with PASS
shasum -a 256 -c SHA256SUMS
```

For the Lean check, see `lean/README.md` (`lake exe cache get && lake build`).

The audit scripts in `audit/scripts/` also need `scipy` (for `t_algo.py`).

## Help wanted

A specialist reading of the sifted interval lemma (6) in §§3–4 would be particularly welcome. The [reading guide](READING_GUIDE.md) maps the three cases of the induction to the Lean proof. Please open an issue with any questions or corrections.
