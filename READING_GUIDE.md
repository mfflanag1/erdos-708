# Reading guide to the proof of g(n) ≤ 2n (Erdős #708)

This is a one-page map of `proof.md`. For each step it says what is claimed, why it is true, and which Lean theorem checks it. Read the manuscript alongside it.

**Theorem.** For any M ≥ 1, K ≥ 0 and any A ⊆ {1..M} with |A| = n, there is a set B ⊆ {K+1..K+M} of distinct integers with |B| ≤ 2n and ∏A ∣ ∏B. Lean: `Erdos708.erdos708` (assumes `RSHyp`).

## §1 — Rounding: from one interval inequality to 2n (Lean: `sec1`, `lp_round`, `gap`)

Each prime p gets a price z_p ∈ [0,1]. L(x) is the total price of x's prime factors. H(x) is 2·E (S − 1)₊, where S is the price of a random half of those factors.

- **(1)**, Σ_{b∈I} H(b) ≥ Σ_{a≤M} (L(a) − 2)₊, is the only analytic input. It is proved in §2–§4.
- **(2)** says the gap g = (L − 1)₊ − H satisfies 2g ≥ min(1, (L − 1)₊). This is a statement about random sums. Lean proves it by a different route from the manuscript (`gap`).
- **§1.1.** Take a maximal matching from inputs to primes dividing them, say a_i = p_i·m_i. Reserve one multiple of m_i in I for each i: two for i ≥ 2, and one for i = 1. These reserved sites already cover every unmatched prime.
- **§1.2.** The remaining demands form a covering LP. At optimal prices z (capped at 1), its value is (3): Σ_A L − Σ_I f(L) + a correction on the reserved sites. Rounding a vertex costs at most Σ (1 − z_{p_i}), which is (4). Lean avoids general LP duality: Farkas–Bartl gives the prices at an extreme optimum (`lp_round`).
- **§1.3.** Combining (1), (3) and (4) gives |B| ≤ 2n + Σ c_i − Σ g. Each c_i ≤ h_i, and the two reserved multiples of m_i have gaps that pay h_i. The first match pays only half, losing at most 1/2. So |B| ≤ 2n + ½, and since |B| is an integer, |B| ≤ 2n.

**Where to look hardest:** how the reservations cover the unmatched primes (maximality), and the inequality c_i ≤ h_i.

## §2 — From (1) to the interval lemma (6) (Lean: `ineq1`, `star_of_lemma6`)

- **(8)** decomposes H(x) by telescoping over the groups of each prime. The terms are prime-group pieces, plus nonnegative mixed second differences Δ for pairs of primes r < p.
- The prime-group pieces move from [1,M] to I by counting multiples of p^i.
- **(9)** writes each mixed term as Σ_{D | x, D smooth} c_D·w_r(x/(eD)) with c_D ≥ 0. Here w_r(m) = 2^{−Ω_{<r}(m)}, and the expansion records the largest sampled index of each prime.
- **(6)** then moves each term from [1,M] to I, except for the r-smooth quotients. Each source x loses at most one such term: the one for its two largest primes. Inequality **(7)** pays for that loss.

## §3–§4 — The interval lemma (6) (Lean: `lemma6_of_RS`)

(6) says Σ_{m∈J} w_r(m) ≥ R_r(N) for any N consecutive integers J. Here R_r(N) is the w_r-mass of the integers up to N that have a prime factor ≥ r. The proof is a strong induction on N.

- **N ≤ 2500** (`small_N`). Recursive bounds B ≤ Σ_J w_r ≤ U hold on every interval. The recursion is over prime cutoffs, and the quotient intervals have length ⌊N/p^j⌋ or ⌈N/p^j⌉. An exact computation checks B ≥ R for every prime r ≤ N.
- **3r ≤ N** (`mid_case`). The recurrence (10) turns Σ_J w_r − R_r(N) into (11), which is 1 + Σ_{p<r} t_p. Here t_p compares the quotient sums with F + G, using (6) at shorter lengths. Then t_2 ≥ −½ and t_p ≥ 0 for p ≥ 3. The one delicate case is ⌊N/p⌋ = 4. There, five consecutive integers carry weight at most 13/4, by a check on residues mod 12. With that bound the Lean proof needs neither (12) nor N > 2500.
- **N/3 < r ≤ N** (`large_r`). Here R_r(N) counts only primes p ≥ r and their doubles 2p, so R ≤ T. For each prime below r, remove from J a site of maximal valuation. This leaves at least D sites with total Ω_{<r} at most V. A chord bound (2500 < N ≤ 2·10⁶, checked by computation) or the tangent-line form of Jensen (N > 2·10⁶) gives Σ ≥ T.
- **N > 2·10⁶** (`tail_bound`). The Rosser–Schoenfeld estimates (3.2), (3.5), (3.17) and (3.18) bound π and Σ 1/p.

**What the Lean proof assumes:** those four Rosser–Schoenfeld inequalities (`RSHyp`, which matches the 1962 paper, pp. 69–70) and four `native_decide` computations. It uses no `sorry`. The audit in `audit/` found one slip, in the constant of §4.1. Revision 1 fixes it, and the Lean route does not depend on that inequality at all.
