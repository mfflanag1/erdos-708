# The sharp second-order asymptotic for the Erdős–Surányi interval product problem

**Maxwell Flanagan · 13 December 2026 · Preprint 1**

[Read the paper (PDF)](Sharp708.pdf) · [LaTeX source](Sharp708.tex) · [Erdős problem 708](https://www.erdosproblems.com/708)

For an $n$-element set $A$ of distinct integers at least two, put $M=\max A$. Let $g(n)$ be the least upper bound on the number of distinct sites needed in an arbitrary interval of $M$ consecutive integers so that their product is divisible by $\prod A$. The proposed result is

$$g(n)=2n-\sqrt{6n}+o(\sqrt n).$$

**Status.** This is an AI-assisted proof proposal awaiting human review. The [second preprint and complete Lean proof](../eventual/) now establish both this asymptotic and the eventual exact value. The replay in this directory preserves the original partial checks. The [earlier review](https://erdosproblemaday.com/submission/yydptb) concerns the $2n$ bound only.

## What the paper adds

The [two-band construction](https://isitsolved.com/journal/71cd057a4258) gives a lower bound on $g$. [Denis Paliy](https://github.com/DenisUkranian/erdos-708-research/blob/62a747597e212490a5bc533727a148a501cd5ba5/paper/SquareRoot.tex) proves that $2n-g(n)$ has order $\sqrt n$ for unrestricted inputs. The new claim is the matching limiting coefficient $\sqrt6$. The argument leaves the exact finite formula open.

For very large $M$, the construction in §§2–3 groups prime occurrences and counts pairs of sites. For the remaining range, §§3–6 adapt Paliy’s comparison and rounding arguments. A referee can start with the following three points.

1. **§7, equation (10).** Truncating prime powers in the quotients bounds the number of retained divisor lists through any site, independently of the shift.
2. **§§8–9.** The estimates force almost all inputs in a hypothetical counterexample to be products of two primes priced close to one. The negative rounding contributions must total $o(\sqrt n)$.
3. **§§10–11, equations (13)–(15).** The same translated gain is used for different cofactors. Summing the resulting $CR/q^2$ coefficients makes this loss negligible. A forest and prime squares then give the sharp coefficient.

## Lean scope and reproduction

Run `sh replay.sh` from this directory with Git, elan and Lake on PATH. The script creates a separate build folder, fetches Paliy’s [pinned source](https://github.com/DenisUkranian/erdos-708-research/tree/9726e364d0d1a15eb68c1f048c9fec614e08848c/lean), builds the required modules with Lean 4.30.0 and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/c5ea00351c28e24afc9f0f84379aa41082b1188f), checks both local files with warnings as errors and compares the axiom reports with [the transcript](axioms.txt). This is separate from the original proof’s Lean 4.32.1 project.

| File and declarations | Scope |
|---|---|
| [CheckInputs.lean](CheckInputs.lean) | Restates comparison (4) for prices with a common denominator, and checks the lower and upper bounds for $g$ against Paliy’s theorems. |
| [Sharp.lean](Sharp.lean) · `component`, `forest`, `forest_sqrt` | §1 arithmetic on component counts, given the incidence bounds. |
| `retained_divisors` | §7 common bounded multiple, assuming the divisibility, nesting and size estimates. |
| `site_gain`, `fixed_cofactor` | §10 pointwise inequality and summation over an interval, under the stated weight and incidence hypotheses. |
| `forest_site`, `cofactor_sum` | §11 gain per site and the sum over cofactors, given the respective finite bounds. |

The [full formalization](../eventual/proof/SharpFinal.lean) adds the constructions, analytic estimates and limit argument connecting these statements. The reported declarations use only Lean’s standard axioms of propositional extensionality, classical choice and quotient soundness.

## Arithmetic and examples

Run the following with Python 3.10 or later, standard library only.

```sh
python3 check_transfer.py
python3 examples.py
shasum -a 256 -c SHA256SUMS
```

[Expected results](arithmetic.txt). The first program checks (A.2) at the initial cutoff $b_0$ in [Paliy’s Appendix A](https://github.com/DenisUkranian/erdos-708-research/blob/62a747597e212490a5bc533727a148a501cd5ba5/paper/EP708_Integral_Bound.tex) for every integer from 9 to 2,000,000. The minimum is $1/4$ at 13 and 19. Raising the required lower bound by $1/2$ makes the check fail at 13, 19 and 109. This arithmetic check is separate from the Lean proof. The second program exercises finite examples only.

## Authorship and review

Maxwell Flanagan directed the investigation. OpenAI Codex developed the proof, text, programs and formal lemmas. Claude Code (Fable 5.2, xhigh) reviewed an earlier draft. A fresh Codex session reviewed §§7–11 of the same draft assuming §§1–6. Both reviews concerned the draft with SHA-256 `9f01df8912d5aa3b03d09ed458eae59457eddf1ddafaf3cf753f9d64e465eadd`. This release incorporates their clarifications. Neither review constitutes human refereeing. Corrections and specific objections are welcome via [GitHub issues](https://github.com/mfflanag1/erdos-708/issues).
