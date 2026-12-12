# Erdős 708 manuscript: independent AI audit (Claude, 12 December 2026)

This audit covers the manuscript dated 11 December 2026, before revision 1. The revised manuscript in this repository (`proof.md`, revision 1) fixes the §4.1 slip reported below. The audit was done by an AI model (Claude, Anthropic), not a human referee.

## Verdict

I read every step by hand and found no gap in the logic. I found one slip in a stated inequality in §4.1. The slip is repairable: the corrected inequality still holds, with margin 0.0022. The claim stands as a **proposed proof that survived one independent AI audit**. It has not been refereed by a human or formalized, so it is not an accepted solution.

## Dependency map

Theorem ⇐ §1 (matching, reservations, LP, rounding, (2), (5)) + (1)
(1) ⇐ (8) telescoping + (9) largest-index expansion + (7) + (6)
(6) ⇐ N ≤ 2500: B_r ≥ R_r (finite check, `small` / `short`)
    N > 2500, r ≤ N/3: (11) + C_p table + (12)
    N > 2500, r > N/3: chord bound (finite check to 2·10^6, `medium` / `mid`), then §4.1 analytic
§4.1 ⇐ Rosser–Schoenfeld (3.2), (3.5), (3.17), (3.18), plus rational constant checks

## Findings by equation

- **(2)** Correct. H is convex, so its maximum on {sum = t} ∩ [0,1]^N is at a vertex. Such a vertex has at most one fractional entry. The cases t ≤ 1 and 1 ≤ t ≤ 2 (list (1, t−1), so g = (t−1)/2) check out. For t ≥ 2, start from (1,1), where g = 1/2. Appending an entry raises f(total) by exactly c and raises H by at most c, because f is 1-Lipschitz.
- **§1.1** Correct. Maximality means an unmatched prime q divides only matched inputs. For such an input q ≠ p_i, so v_q(m_i) = v_q(a_i). Distinct b_i then cover q in full. Every prime of an unmatched input is matched. There are ⌊M/m_i⌋ ≥ p_i ≥ 2i−1 multiples, and 2i−3 sites are already taken, so two free multiples remain.
- **(3)** Correct. LP duality gives y_b = (L(b)−1)_+. On capping: once z_p ≥ 1, every b with p | b has L(b) ≥ 1 along the whole path, so f is linear there. The penalty therefore drops by exactly (z_p−1)Σ_J v_p(b), which is at least (z_p−1)r_p. The capped z is still optimal.
- **(4)** Correct. At a vertex, the tight rows restricted to the fractional columns T have rank |T|. Each chosen row gets an integer from the integral columns and has an integer RHS, so its T-part is a positive integer. This holds even when r_p ≤ 0. Complementary slackness with the capped optimal dual gives L(b) = 1 on T.
- **(5) and the h_i bound** Correct. I checked the three cases of X and that E_i are disjoint. g ≥ 0 elsewhere by (2). The b_i ∈ U appear only through the (1−L(b_i))_+ term and their own g, so nothing is counted twice. The result is |B| ≤ 2n + h_1/2 ≤ 2n + 1/2.
- **(7)** Correct. H(W,c) + H(W,d) − H(W) = E[f(S+c) + f(S+d)]. This is at least (2ES + c + d − 2)_+ = (L − 2)_+.
- **(8)** Correct. It is the standard 2-D telescoping, with background W_{<r}. The first sum transfers to I because φ_p is nondecreasing and the multiples of p^j in I number at least ⌊M/p^j⌋.
- **(9)** Correct, and this is the key point. Subsets with largest-index code D exist iff D | x. Their number and values are independent of x, since each is a subset of {1..d_q} containing d_q. The probability factors as 2^{−Ω(D)} w_r(x/(eD)), and e is coprime to D.
- **Loss accounting after (9)** Correct. A loss needs x/(eD) to be r-smooth. That forces p and r to be the two largest distinct primes of x, with i = v_p(x) and j = v_r(x). So at most one term per x can lose, and (7) pays for it.
- **(10), B/U recursion** Correct. I checked both the floor/ceil directions and the tail 2^{−k} (from U_p(1) = 1). Primes above N subtract 1 from B and leave U unchanged.
- **§3.2 upper lemma, C_p, (11)** Correct. B_3 ≥ F_3 − 1 gives B_3 − R_3 ≥ G_3 − 1 ≥ 1/2 for u ≥ 2. C_p ≥ 1/2 for p ≥ 3, and C_p ≥ 1 for p ≥ 5 with H ≥ 5. The H = 4 loss of 1/8 is compensated by the primes in (N/10, N/5] through (12).
- **§3.3** Correct. Primes in (N/3, N] contribute through p and 2p. The removal count gives ⌈N/p^j⌉ − 1 ≤ ⌊N/p^j⌋. The chord inequality holds at integers. The code computes 2^{k+1}T as `right<<k`.
- **§4.1, (12) — SLIP (repairable).** The bound for π(N/10) uses the factor (1 + 1.5/v) with v = t − 1.61. But log(N/10) = t − 2.30 < v, so the factor goes the wrong way. Corrected bound: use (1 + 1.5/(v − 0.7)) for that term, i.e. (1 + 1.5/v)/4 + (1 + 1.5/(v−0.7))·v/(10(v−0.7)) < 2/5. At v = 12.89 this equals 0.39785. Every factor decreases in v. Both scripts check the uncorrected expression (0.39714), so the replay certifies the mis-stated inequality, not the right one. The manuscript text and the `constants` / `numerical` checks should both be fixed.
- **§4.1, §3.3 constants** Correct. At t = 14.5 the values are 0.9409 > 0.905 and 0.815 > 0.61. B_1 < 0.27 and Σ1/(p(p−1)) < 0.777 hold. The bound x·2^{−V/x} increases in x, so the Jensen step with D' ≥ D is fine.

## Computations I replayed

Proof-critical:
- `verify.py` and `independent.py`: both print PASS. They take 22 s and 5 s, and their output matches `replay.txt` line for line.
- §4.1 corrected inequality, exact rationals: holds.

My own independent checks (not proof inputs; they test the lemmas directly rather than through the authors' recursions):
- `scripts/t_gap_lemma6.py`: (2) holds on 20,000 random rational lists. (6) was checked as the **true infimum over all shifts**, enumerating residues mod q^E per prime and letting one position have infinite depth, for every prime r ≤ N ≤ 14 (49 pairs): all hold. The tightest margin is 1/2 at (r,N)=(3,3), and gap (2) has minimum slack 0, so (2) is sharp. The negative control (the unsifted comparison against F_r(N)) correctly fails in 36 of 49 cases, so the test is sensitive.
- `scripts/t_ineq1.py`: (1) checked directly (target Σ_I H against source Σ(L−2)_+) on 1,476 cases. These cover M ≤ 40 plus 60, 90 and 120, random prices in [0,1], random shifts and CRT shifts with deep prime powers. All pass, with minimum ratio 1.68. Side observation: in every case the stronger Σ_I H ≥ Σ_{[1,M]} H also held.
- `scripts/t_algo.py`: the full construction, implemented independently. It uses a random maximal matching, random E_i sites and a HiGHS dual-simplex vertex, then rounds up and checks divisibility exactly. 4,801 instances, M ≤ 400, shifts up to 10^15, plus K_k pair families. All have |B| ≤ 2n, and the worst case is |B| = 2n at n = 2.

## Not verified

- No human referee and no Lean formalization.
- I did not open the Rosser–Schoenfeld PDF. The equation numbers and hypotheses (x ≥ 17; x > 1; x ≥ 286) are from memory and match the standard statements.
- The begcdn reference was not consulted. The manuscript does not depend on it.
