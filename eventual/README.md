# An eventual exact value for the Erdős–Surányi interval product problem

**Maxwell Flanagan · 13 December 2026 · Preprint 2**

[Paper (PDF)](Eventual708.pdf) · [LaTeX](Eventual708.tex) · [Lean statement checks](proof/EventualCheck.lean) · [Axiom reports](axioms.txt) · [Erdős #708](https://www.erdosproblems.com/708)

Choose any set of $n$ distinct integers at least two and write $M$ for its largest member. How many distinct numbers must we take from an arbitrary run of $M$ consecutive integers for their product to be divisible by the product of the set? Write $g(n)$ for the smallest budget that always works.

For **all sufficiently large** $n$, let $w$ be the least natural number with $w(w+1)\ge 6n$. Then

$$g(n)=2n+1-w.$$

The lower bound holds for every positive $n$. The upper bound has no explicit starting point here. Whether this particular formula holds for every $n\ge 11$ remains outside the proof.

The [earlier paper](../sharp/Sharp708.pdf) determines the leading term of the saving $2n-g(n)$. It shows that nearly every allocated input in a hypothetical worst case must be a product of two primes. The new argument removes one copy of the smallest prime and counts how many places to put it back must already be occupied. The inputs cannot supply that many copies unless **every** allocated input has exactly two prime factors. A graph bound then gives the integer saving.

## What Lean checks

Both the eventual equality and the earlier asymptotic are proved against Denis Paliy’s definition of $g$. The last page of the paper explains differences between the written and formal proofs. In particular, the written proof gives a forest argument for repeated pairs. Lean uses John Tripodo’s colored graph bound and a smaller cutoff for the wide case.

| Part | Lean entry point |
|---|---|
| Lower bound and transfer from records | [EventualTarget](proof/EventualTarget.lean) |
| Repeated pairs and wide intervals | [EventualPairs](proof/EventualPairs.lean), [EventualWide](proof/EventualWide.lean) |
| Concentration and the limit $(2n-g(n))/\sqrt n\to\sqrt6$ | [SharpFinal](proof/SharpFinal.lean) and its imports |
| Upper bound for the least prime’s exponent | [EventualClassify](proof/EventualClassify.lean), [EventualUpper](proof/EventualUpper.lean) |
| Counting blocked replacements and finishing | [EventualSites](proof/EventualSites.lean), [EventualDensity](proof/EventualDensity.lean), [EventualNarrow](proof/EventualNarrow.lean), [EventualFinal](proof/EventualFinal.lean) |
| Restatements with the least integer written out | [EventualCheck](proof/EventualCheck.lean) |

The two main theorems and the four checks report only Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`. The original $2n$ project in [lean/](../lean/) is separate. The [earlier external review](https://erdosproblemaday.com/submission/yydptb) covered that project alone. Human refereeing of these preprints is pending.

## Replay

From this directory run the following with Git, Python 3, tar, patch, shasum, diff and elan with Lake on PATH. The first run needs network access and room for Mathlib and its cache.

```sh
sh replay.sh
```

The script prints the new temporary directory and leaves the project there for inspection. It checks [the release files](SHA256SUMS), obtains the two pinned upstream sources, applies the compatibility patch and verifies [all 313 project input hashes](build.sha256). It then builds `SharpFinal`, `EventualFinal` and `EventualCheck` with Lean 4.30.0 and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/c5ea00351c28e24afc9f0f84379aa41082b1188f), runs the statement checks and compares all six reports with [axioms.txt](axioms.txt).

To reuse local resources, set `PALIY_REPO` and `TRIPODO_REPO` to absolute paths to Git repositories containing the commits below. Optionally point `LAKE_PACKAGES` at a populated, matching `.lake/packages` directory. The script links that directory into the temporary project. Leave these variables unset to fetch the sources and cache.

## Sources and authorship

* [Denis Paliy’s Lean development](https://github.com/DenisUkranian/erdos-708-research/tree/9726e364d0d1a15eb68c1f048c9fec614e08848c/lean/src) supplies the definition, the lower construction and the underlying comparison and square-root estimates. The replay reads the 241 upstream Lean files at `9726e36` without edits.
* [John Tripodo’s SharpBlocks](https://github.com/jjtripodo-lgtm/erdos-708-sharp-blocks/tree/9bd6d42bc80577ccd3edebdc87960b2f7c2cfb58/SharpBlocks) supplies five modules at `9bd6d42`. The script normalizes trailing whitespace at the end of each file and checks [the hashes](upstream.sha256) before applying [a Lean 4.30 proof-script patch](tripodo-430.patch). The [patched hashes](patched.sha256) cover the same theorem statements.
* The paper credits erdos-sweep and S. Keerthan for the split construction, Zhisui Chen for the forest method and the earlier work on this problem. References in Lean comments to Cutoff and PROVENANCE describe development notes. The arithmetic and provenance needed for replay are included here.

Maxwell Flanagan directed the work. OpenAI Codex developed the argument and manuscript. Anthropic Claude (Fable) developed the Lean formalization on top of the credited sources. [Corrections and questions](https://github.com/mfflanag1/erdos-708/issues) are welcome.
