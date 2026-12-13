# The exact bound in Erdős problem 708

**Proposed proof · 11 December 2026 · Revision 2 of 13 December 2026**

*Revision 1 (12 December) corrected the estimate for \(\pi(N/10)\) in Section 4.1. Revision 2 adds related work and explains the alternative proof used in Lean in Section 3.2.*

**Theorem.** Let \(M\ge1\) and \(K\ge0\) be integers. Given any set \(A\subseteq\{1,\ldots,M\}\) of size \(n\), there exists a set of distinct integers \(B\subseteq I=\{K+1,\ldots,K+M\}\) such that
\[
                   |B|\le 2n,\qquad \prod_{a\in A}a\ \Big|\ \prod_{b\in B}b .
\]

Taking \(M=\max A\) gives the \(2n\) bound in [Erdős problem 708](https://www.erdosproblems.com/708) for every \(n\ge1\). The [Lean 4 formalization](https://github.com/mfflanag1/erdos-708/tree/67c87baa52d138f4d74a90188435cb289fb00c2b/lean) uses Mathlib, assumes the four Rosser–Schoenfeld estimates in Section 4.1 and trusts four `native_decide` computations. [Erdős Problem a Day](https://erdosproblemaday.com/submission/yydptb) reviewed revision 1 (commit `67c87ba`) using AI and rebuilt the Lean proof. Human refereeing is pending.

**Idea.** Match some inputs to distinct primes that divide them. For each match \(a=pm\), reserve one multiple of \(m\) in the target. Maximality of the matching makes these reservations cover every unmatched prime. Only the matched primes can now incur a rounding cost. We assign each of those costs to a distinct source and use two multiples of its cofactor to bound it. Only the first match may lack a second multiple disjoint from the other assignments. The resulting loss is at most \(1/2\), which disappears by integrality.

**Related work.** On 29 November 2026, [begcdn](https://github.com/begcdn/erdos-708/tree/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f) posted a proof of the \((2+\varepsilon)n\) bound for every fixed \(\varepsilon>0\) and all sufficiently large \(n\). We adapt begcdn's [half-sample method](https://github.com/begcdn/erdos-708/blob/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f/HalfSampleHinge.lean), retaining a term on the target side that pays for rounding. On 12 December 2026, [John Tripodo](https://github.com/jjtripodo-lgtm/erdos-708-unrestricted/tree/6219cdae3c8231dd1f90c8592f893a3cda472f8e) (05:47 UTC) and [Rian-T](https://github.com/Rian-T/erdos-708/tree/d14b226db70f2bdb6c8d6d23ed21eea59cb3c69f) (09:49 UTC) posted Lean developments of the \(2n\) bound for every \(n\). Both proof commits precede [the first commit of this manuscript](https://github.com/mfflanag1/erdos-708/commit/e3a18c0377a6a8036c4a23fe2e5677d24d96bcb8) (13:43 UTC).

## 1. From a weighted comparison to distinct integers

For prices \(0\le z_p\le1\) on the primes \(p\le M\), give each copy of \(p\) price \(z_p\), and put
\[
 L(x)=\sum_{p\le M} z_p v_p(x),\qquad f(t)=(t-1)_+,\qquad u_+=\max(u,0).
\]
For a finite list \(W\) of prices let \(S_W\) be the sum of a random sublist formed by retaining each entry independently with probability \(1/2\). Define
\[
 H(W)=2\mathbb E f(S_W),\qquad H(x)=H(\text{price list of }x),\qquad
 g(x)=f(L(x))-H(x).
\]
The price list of \(x\) includes \(v_p(x)\) copies for each \(p\le M\). We may ignore primes above \(M\). The only interval estimate used in Section 1 is
\[
 \boxed{\displaystyle \sum_{b\in I} H(b)\ \ge\ \sum_{a=1}^M (L(a)-2)_+.} \tag{1}
\]

**Pointwise gap.** We have
\[
                 2g(x)\ge\min\{1,(L(x)-1)_+\}. \tag{2}
\]
Indeed \(H\) is convex in the entries. With a fixed total \(t\), its maximum on the slice of the unit cube occurs at an extreme point, where at most one entry is strictly between zero and one. For \(t\le1\), \(H\) is zero. For \(1\le t\le2\), the list \((1,t-1)\), up to zeros, gives \(H=(t-1)/2\). For \(t\ge2\), an extreme maximizing list contains two units. Their gap is \(1/2\), and appending an entry of size \(c\) to a list of total at least one increases \(f\) of the total by \(c\) and \(H\) by at most \(c\), by conditioning on its inclusion. This proves (2).

### 1.1. Reservations

Make a bipartite graph on \(A\) and the primes dividing the source product, joining \(a\) to \(p\) if \(p\mid a\). Choose any maximal matching, for example greedily. List its edges as
\[
             (a_i,p_i),\qquad p_1<\cdots<p_k,\qquad m_i=a_i/p_i.
\]
If \(k=0\) the empty set suffices. For \(k>0\) choose pairwise disjoint sets \(E_i\subseteq I\) of multiples of \(m_i\), of size one for \(i=1\) and two for \(i\ge2\). This works in the displayed order. At least \(\lfloor M/m_i\rfloor\ge p_i\) multiples exist, and \(p_i\ge2i-1\) since only one prime is even. For \(i\ge2\) exactly \(2i-3\) sites have previously been assigned.

Choose a single \(b_i\in E_i\) and require \(U=\{b_1,\ldots,b_k\}\) to be selected. **The other sites in the \(E_i\) remain free** for the optimization below. By maximality every unmatched prime divides only matched inputs. In each such input its full power is retained in \(m_i\), and the \(b_i\) are distinct. Thus \(U\) already covers all unmatched prime demands, even if an unmatched prime occurs in several inputs.

### 1.2. The residual linear program and its rounding cost

For \(p\in P=\{p_1,\ldots,p_k\}\), set
\[
 D_p=\sum_{a\in A}v_p(a),\qquad r_p=D_p-\sum_{b\in U}v_p(b).
\]
Keep the signed residuals, including any negative ones. On \(J=I\setminus U\) minimize \(\sum_{b\in J}x_b\) subject to
\[
             0\le x_b\le1,\qquad \sum_{b\in J} v_p(b)x_b\ge r_p\quad(p\in P).
\]
Taking all sites is feasible because \(I\) has at least \(\lfloor M/p^j\rfloor\) multiples of each \(p^j\). Let \(C\) be the optimum **including** the \(k\) reserved sites. For fixed nonnegative multipliers \(z_p\), minimizing each term \((1-L(b))x_b\) over the unit interval gives \(-f(L(b))\). Finite linear programming duality therefore gives
\[
 C=k+\sum_{p\in P}z_pr_p-\sum_{b\in J}f(L(b))
\]
for optimal nonnegative prices \(z\), extended by zero off \(P\). We may cap each price at one. Lowering \(z_p>1\) to one reduces the target penalty by exactly \((z_p-1)\sum_{b\in J}v_p(b)\), at least the decrease in the linear term by feasibility. Rewriting gives
\[
             C=\sum_{a\in A}L(a)-\sum_{b\in I} f(L(b))
                       +\sum_{b\in U}(1-L(b))_+. \tag{3}
\]

Take an optimal primal vertex and let \(T\) consist of its strictly fractional sites. The tight prime rows restricted to these columns have rank \(|T|\). Otherwise a sufficiently small move along a nonzero null vector in either direction would preserve feasibility, contradicting extremality. Choose \(|T|\) independent tight rows \(R\). Each row in \(R\) receives a positive integer from the fractional columns, since it is nonzero there, is tight with integer right hand side, and receives an integer from the other columns. Complementary slackness gives \(L(b)=1\) on \(T\). Therefore
\[
 \sum_{b\in T}x_b=\sum_{p\in P}z_p\sum_{b\in T}v_p(b)x_b\ge\sum_{p\in R}z_p.
\]
Rounding all fractional entries up gives an integral cover \(B\) with
\[
                  |B|\le C+\sum_{p\in R}(1-z_p)
                       \le C+\sum_{i=1}^k(1-z_{p_i}). \tag{4}
\]


### 1.3. Closing the budget

Combine (1), (3) and (4), using \(f(L(b))=H(b)+g(b)\) and discarding the nonnegative excess terms for \(a\notin A\). The identity \(L(a)-(L(a)-2)_+=2-(2-L(a))_+\) yields, after dropping the savings on unmatched inputs,
\[
 |B|\le 2n+\sum_{i=1}^k c_i-\sum_{b\in I}g(b),\qquad
 c_i=1-z_{p_i}+(1-L(b_i))_+-(2-L(a_i))_+. \tag{5}
\]
Write \(X=L(m_i)\), \(\delta=1-z_{p_i}\). We have \(L(b_i)\ge X\) and \(L(a_i)=X+z_{p_i}\), even if \(p_i\mid m_i\). Hence
\[
 c_i\le \delta+(1-X)_+-(1+\delta-X)_+
       =\min\{\delta,(X-1)_+\}=:h_i.
\]
Every site \(b\in E_i\) has \(L(b)\ge X\), so (2) gives \(g(b)\ge h_i/2\). For \(i\ge2\) the two sites pay \(h_i\) in full. For \(i=1\) the uncovered amount is at most \(h_1/2\le1/2\). The sets \(E_i\) are disjoint, and \(g\ge0\) elsewhere. Substituting in (5) proves
\[
                          |B|\le 2n+\tfrac12.
\]
Since \(|B|\) is an integer, this proves the theorem once (1) is established. The proof uses the gaps of all the sites in \(I\), regardless of which free sites the LP ultimately selects.

## 2. The sampled comparison

We use the following interval lemma, proved in Sections 3–4. For a prime \(r\) put
\[
 w_r(m)=2^{-\sum_{q<r}v_q(m)},\qquad
 R_r(N)=\sum_{\substack{m\le N\\P^+(m)\ge r}}w_r(m),
\]
where \(q\) ranges over primes, \(P^+(m)\) denotes the largest prime factor for \(m>1\), and \(P^+(1)=1\). All sums over integers start at one unless otherwise specified. On any interval \(J\) of \(N\) consecutive positive integers,
\[
                         \sum_{m\in J}w_r(m)\ge R_r(N). \tag{6}
\]
The restriction on the right will cost at most one term of a telescoping sum per source integer.

### 2.1. How much can a source lose?

For nonnegative entries \(c\) and \(d\) and a list \(W\) define the mixed difference
\[
 \Delta_{c,d}(W)=H(W,c,d)-H(W,c)-H(W,d)+H(W).
\]
Writing \(S=S_W\), conditioning on the two new entries gives
\[
 \Delta_{c,d}(W)=\tfrac12\mathbb E[f(S+c+d)-f(S+c)-f(S+d)+f(S)]\ge0
\]
by convexity. If \(s(W)\) is the sum of all entries of \(W\), then
\[
 \begin{aligned}
 H(W,c,d)-\Delta_{c,d}(W)
   &=\mathbb E[f(S+c)+f(S+d)]\\
   &\ge(s(W)+c+d-2)_+ . \end{aligned} \tag{7}
\]
Indeed the expectation is nonnegative and at least \(2\mathbb E S+c+d-2\). Thus a source may lose one mixed difference involving two chosen occurrences and the list of **all** its remaining occurrences.

### 2.2. Telescoping over prime groups

Denote the group of occurrences of \(p\) in \(x\) by \(W_p(x)\), its prefix of length \(i-1\) by \(W_{p,<i}\), and the list of all occurrences of primes below \(r\) by \(W_{<r}(x)\). Include every prime up to \(M\), even at zero price. We have
\[
 \begin{aligned}
 H(x)={}&\sum_{p\le M}H(W_p(x))\\
 &+\sum_{r<p\le M}\sum_{i=1}^{v_p(x)}\sum_{j=1}^{v_r(x)}
 \Delta_{z_p,z_r}\big(W_{<r}(x),W_{p,<i},W_{r,<j}\big).
 \end{aligned} \tag{8}
\]
First add the prime groups in increasing order. For the marginal of the \(p\) group, add the smaller groups \(r\) to its background in increasing order, starting from the empty background. The initial marginal is \(H(W_p(x))\). The change when adding \(r\) is the mixed difference for the two entire groups on background \(W_{<r}(x)\). Telescoping this difference separately in the two group sizes gives the double sum over \(i,j\). This proves (8).

The first sum in (8) transfers from \([1,M]\) to \(I\) without loss. Each summand is nondecreasing with the exponent and vanishes at exponent zero, so this follows by summing its successive increments times the counts of multiples of \(p^i\).

### 2.3. Exact treatment of powers in the second sum

Fix \(r<p,i,j\), write \(e=p^ir^j\), and consider \(e\mid x\). The corresponding summand is of the form
\[
 \Delta_{z_p,z_r}\big(W_{<r}(x),W_{p,<i},W_{r,<j}\big)
  =\sum_{\substack{D\mid x\\P^+(D)<r}} c_D\,w_r(x/(eD)),\qquad c_D\ge0 . \tag{9}
\]
The coefficients depend on the indices and prices, independently of \(x\).

To verify this, index the individual occurrences of each prime \(q\) below \(r\) by \(1,\ldots,v_q(x)\). For a sampled subset of these occurrences, let the exponent of \(q\) in \(D\) be the **largest sampled index** for \(q\), or zero if none was sampled. The subset with its given indices exists exactly when \(D\mid x\). For example, sampling just the third occurrence of 2 requires \(8\mid x\). Each particular subset has probability
\[
          2^{-\sum_{q<r}v_q(x)}
          =2^{-\Omega(D)} w_r(x/(eD)),\qquad \Omega(D)=\sum_q v_q(D).
\]
For its contribution to \(c_D\), take \(2^{-\Omega(D)}\) times one half the expected second difference of \(f\) from Section 2.1, keeping the given subset fixed and sampling the two fixed prefixes. Sum over the finitely many subsets with code \(D\). Convexity gives the required sign. The divisor \(e\) is coprime to \(D\), so the quotient is integral.

Sum (9) over \(I\). For \(eD\le M\), the quotients of the multiples of \(eD\) form a consecutive list of length at least \(N=\lfloor M/(eD)\rfloor\). By (6), this recovers at least the corresponding terms on \([1,M]\) with \(P^+(x/(eD))\ge r\). For \(eD>M\) there are no initial terms. All summations needed for a given pair of finite intervals are finite.

Fix \(x\le M\). Losing any part of a term in (8) requires \(P^+(x/(eD))<r\). Since \(D\) has no prime factor at least \(r\), this forces \(p\) and \(r\) to be the largest and second largest **distinct** prime factors of \(x\), and \(i=v_p(x), j=v_r(x)\). There is at most one such term for this \(x\). The lists in this term contain all occurrences of \(x\) except the final copies of \(p\) and \(r\). Even discarding it entirely leaves at least \((L(x)-2)_+\) by (7). When \(x\) has at most one distinct prime, there is no loss and \(H(x)\ge(L(x)-2)_+\) by Jensen's inequality. Summing proves (1) subject to (6).

## 3. Proof of the interval lemma

For the weight in (6) write
\[
 F_r(N)=\sum_{m\le N} w_r(m),\qquad
 G_r(N)=\sum_{\substack{m\le N\\P^+(m)<r}} w_r(m),\qquad
 R_r(N)=F_r(N)-G_r(N).
\]
Equation (6) is immediate for \(N=0\) or \(r>N\). The removal of the smooth part matters. For example \(w_3(8)<w_3(1)\).

### 3.1. Recurrences and short intervals

Telescoping the product in increasing prime order gives
\[
 w_r(x)=1-\sum_{p<r}\sum_{j\ge1}2^{-j}\mathbf{1}_{p^j\mid x}w_p(x/p^j).
\]
Factors in a term with zero indicator need not be evaluated. Thus for \(N\ge1\), with \(h=\lfloor N/p^j\rfloor\),
\[
 F_r(N)=N-\sum_{p<r,j\ge1}2^{-j}F_p(h),\qquad
 G_r(N)=1+\sum_{p<r,j\ge1}2^{-j}G_p(h). \tag{10}
\]
The second equality partitions smooth integers greater than one by their largest prime and its exact exponent. We use \(F_r(0)=G_r(0)=R_r(0)=0\).

A finite check of (6) for \(1\le N\le2500\) uses the following bounds. With \(l=\lceil N/p^j\rceil\) recursively define
\[
 U_r(N)=N-\sum_{p<r,j\ge1}2^{-j} B_p(h),\qquad
 B_r(N)=\max\{0,N-\sum_{p<r,j\ge1}2^{-j} U_p(l)\}.
\]
Both are zero at zero. They bound any interval sum above and below, respectively, by induction on the prime cutoff. The quotient list is consecutive and has \(h\) or \(l\) entries. Use a subinterval of size \(h\) for the lower bound and an extension to \(l\) for the upper bound. The infinite tail in the second formula contributes \(2^{-\lfloor\log_p N\rfloor}\) per prime because \(U_p(1)=1\). The function `small` in `verify.py` checks \(B_r(N)\ge R_r(N)\) for every prime \(r\le N\), 497,055 cuts. It also stores the bounds for larger cutoffs needed in recursive calls. Each step adding a prime greater than \(N\) subtracts one from the unclipped lower bound and leaves the upper bound unchanged. Section 4.2 gives a separate way to reproduce this finite check.

### 3.2. Induction for \(N>2500\) and \(r\le N/3\)

Assume (6) at all smaller lengths and all prime cutoffs. For \(H\ge1\), \(H+1<N\), the sum of \(w_p\) over any \(H+1\) consecutive integers is at most
\[
 F_p(H)+G_p(H)-C_p(H).
\]
Indeed, (10) gives \(F_p(H)+G_p(H)=H+1-\sum_{q<p,i\ge1}2^{-i} R_q(\lfloor H/q^i\rfloor)\).
In the shifted recurrence subtract at least this same sum by induction. There is additional saving. For \(q\) equal to 2 or 3, replace the bound for the corresponding quotients by \(B_q(\lfloor(H+1)/q^i\rfloor)\) and define
\[
 C_p(H)=\sum_{q\in\{2,3\},\ q<p}\sum_{i\ge1}2^{-i}
 \left[B_q(\lfloor(H+1)/q^i\rfloor)-R_q(\lfloor H/q^i\rfloor)\right].
\]
These differences are nonnegative since \(R_q\) is nondecreasing and \(B_q(u)\ge R_q(u)\) for \(q=2,3\) at every length, as the next calculation shows. In fact \(B_2(u)=u\), and for \(u\ge1\),
\[
 B_3(u)=u-\sum_{i\ge1}2^{-i}\lceil u/2^i\rceil\ge F_3(u)-1,
\]
so \(B_3(u)-R_3(u)\ge G_3(u)-1\), which is at least \(1/2\) for \(u\ge2\).

For \(p\ge3\), \(C_p(H)\ge1/2\) from the first power of 2, since \(R_2(m)=\max(0,m-1)\). For \(p\ge5\), \(H\ge5\), the first two powers of 2 and first power of 3 give at least \(3/4+1/4=1\). Direct substitution for \(p\ge5\) gives

| \(H\) | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|
| \(C_p(H)\) | 5/4 | 3/4 | 7/4 | 5/4 | 17/8 | 13/8 | 13/8 |

Now use the shifted recurrence for \(w_r\). For each \(p<r\), let \(k=\lfloor\log_p N\rfloor\). For \(j\le k\) bound the quotient sum by extending to \(h+1\) as above. For \(j>k\), at most one multiple occurs at each power, costing at most \(2^{-k}\) combined. By (10),
\[
 R_r(N)=N-1-\sum_{p<r}\sum_{j=1}^{\lfloor\log_p N\rfloor}
        2^{-j}\big(F_p(\lfloor N/p^j\rfloor)+G_p(\lfloor N/p^j\rfloor)\big).
\]
Subtracting gives
\[
 \sum_{x\in J}w_r(x)-R_r(N)\ge
 1+\sum_{p<r}\left[\sum_{j=1}^k 2^{-j} C_p(\lfloor N/p^j\rfloor)-2^{-k}\right]. \tag{11}
\]
The initial one pays for \(p=2\), where \(C_2=0\). For \(p\ge3,k\ge2\), the first term alone gives \(1/4\ge 2^{-k}\). For \(k=1\), \(p>\sqrt N\), the only possible loss is \(1/8\) at \(H=4\), since \(H\ge3\). Here the table covers \(3\le H\le9\), and \(C_p(H)\ge1\) for larger \(H\). If any prime with \(H=4\) occurs then all primes in \((N/10,N/5]\) also occur and have \(k=1\), each saving at least \(1/8\). Writing \(\pi(y)\) for the number of primes up to \(y\), we need
\[
                 2\pi(N/5)\ge\pi(N/4)+\pi(N/10). \tag{12}
\]
Sections 3.3 and 4.1 verify (12), completing the proof of (6) in this range.

**Lean proof without (12).** When \(k=1\) and \(H=\lfloor N/p\rfloor=4\), the quotient interval has at most five consecutive integers. Since \(p\ge5\), we have \(w_p(m)\le 2^{-e(m)}\) with \(e(m)=\mathbf{1}_{2\mid m}+\mathbf{1}_{4\mid m}+\mathbf{1}_{3\mid m}\). For \(m=1,\ldots,12\), the values of \(8\cdot 2^{-e(m)}\) are \(8,4,4,2,8,2,8,2,4,4,8,1\). They repeat modulo 12, and any five consecutive entries sum to at most 26. Thus the quotient sum is at most \(13/4\) (`five_le` in [L6Mid.lean](https://github.com/mfflanag1/erdos-708/blob/67c87baa52d138f4d74a90188435cb289fb00c2b/lean/Erdos708/L6Mid.lean#L326-L526)). Since \(F_p(4)+G_p(4)=9/2\), this gives a saving of \(9/2-13/4=5/4\) in place of the tabulated \(C_p(4)=3/4\). After weighting and subtracting the tail, the prime contributes at least \((1/2)(5/4)-1/2=1/8\) (`tm_four` and `tq_bound`). This removes the only possible loss for \(p\ge3\) in (11).

### 3.3. The range \(N/3<r\le N\)

Only integers \(p\) or \(2p\) with \(p\ge r\) contribute to \(R_r\), with weights one and one half. Use \((a,b)=(3,2)\) when \(r\le N/2\), otherwise \((a,b)=(2,1)\). An upper bound is
\[
 T=\pi(N)-\pi(N/a)+\tfrac12\mathbf{1}_{a=3}\big(\pi(N/2)-\pi(N/3)\big).
\]
For every prime \(p<r\) remove a site of maximum \(p\)-valuation, allowing the removals to coincide. At least \(D=N-\pi(N/b)\) sites remain. On these the total number of prime factors below \(r\) with multiplicity is at most
\[
 V=\sum_{m\le N}\Omega(m)-\big(\pi(N)-\pi(N/b)\big).
\]
Indeed, before removal there are at most \(\lceil N/p^j\rceil\) hits at each threshold. If any exist, the site of maximum valuation is one of them. Thus at most \(\lfloor N/p^j\rfloor\) survive. The primes above \(N/b\) are all outside the cutoff, so we can subtract at least one per such prime up to \(N\).

For \(2500<N\le2{,}000{,}000\), `medium` checks (12) and for each choice of \(a,b\) finds an integer \(1\le k\le6\) with
\[
                   (k+2)D-V\ge 2^{k+1}T.
\]
This suffices since \(2^{-s}\ge(k+2-s)2^{-k-1}\) at every nonnegative integer \(s\) by convexity and the chord through \(k\) and \(k+1\).

\newpage

## 4. Explicit estimates and reproducibility

### 4.1. Estimates above two million

We finish both cases of the induction for \(N>2{,}000{,}000\). Write \(t=\log N\ge14.5\), using natural logarithms. We use [Rosser and Schoenfeld (1962), pp. 69–70](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6), (3.2), (3.5), (3.17), (3.18). In particular for \(x\ge17\),
\[
 x/\log x <\pi(x)<(1+1.5/\log x)x/\log x.
\]
For (12), take \(v=t-1.61\le\lambda=\log(N/5)\). Since \(\log(N/4)>\lambda\), the upper estimate gives \(\pi(N/4)<(1+1.5/v)\,N/(4\lambda)\). For the last term, note that \(\mu=\log(N/10)=\lambda-\log2>\lambda-0.7\ge v-0.7\). This is smaller than \(v\), so the factor \(1+1.5/\mu\) must be bounded at \(v-0.7\), not at \(v\). As \(x/(x-0.7)\) decreases and \(\lambda\ge v\),
\[
 \pi(N/10)<\Big(1+\frac{1.5}{v-0.7}\Big)\frac{N}{10(\lambda-0.7)}
 \le\Big(1+\frac{1.5}{v-0.7}\Big)\frac{v}{10(v-0.7)}\cdot\frac{N}{\lambda}.
\]
Relative to \(N/\lambda\), the right side of (12) is therefore bounded above by
\[
 \frac14\Big(1+\frac{1.5}{v}\Big)+\frac{v}{10(v-0.7)}\Big(1+\frac{1.5}{v-0.7}\Big)<\frac25 .
\]
Each factor decreases with \(v\), so it suffices to check \(v=12.89\), where the left side is \(0.39785\ldots\). The left side of (12) is greater than \((2/5)N/\lambda\), as required.

For the estimates of Section 3.3 we have \(\pi(N)<1.11N/t\), \(\pi(N/2)<0.59N/t\). Using \(\pi(N/a)>N/(at)\) for the subtracted terms, we get \(T\le cN/t\), \(D\ge N(1-d/t)\), with \((c,d)=(0.905,0.59)\) or \((0.61,1.11)\), respectively.
Since \(\sum_{j\ge1}\lfloor N/p^j\rfloor\le N/(p-1)\), we have
\[
 V/N\le\sum_{p\le N}1/(p-1)\le\log t+1.05.
\]
Indeed, writing \(B_1\) for the prime reciprocal constant, (3.17) and (3.18) give
\[
 \left|\sum_{p\le x}\frac1p-\log\log x-B_1\right|<\frac{1}{2\log^2 x}\qquad(x\ge286).
\]
At 10,000 this gives \(B_1<0.27\) by summing the prime reciprocals. Also \(\sum_p1/(p(p-1))<0.777\) by summing through 1,000 and telescoping the all-integer tail. Apply (3.18) for the remaining error \(1/(2t^2)\).

Apply Jensen's inequality to \(s\mapsto 2^{-s}\) on any \(D\) remaining sites. This gives at least \(D2^{-V/D}\) for the shifted sum. With \(b_0=1-d/14.5\), the ratio of this bound to \(N/t\) is at least
\[
 b_0 t\exp\big(-0.694(\log t+1.05)/b_0\big)> c.
\]
The expression increases with \(t\) since \(b_0>0.694\). At 14.5 use \(\log 14.5<2.68\). Function `constants` checks the numerical inequalities with rational series enclosures. This covers all lengths in the induction for (6), hence completes the proof of the theorem.


\newpage

### 4.2. Reproducing the finite parts

The two scripts use only the Python standard library and exact arithmetic. Run `python3 verify.py` and `python3 independent.py` from the directory containing this manuscript. Both should finish with `PASS`. The finite checks apply to the auxiliary length \(N\). They require no enumeration of shifts, input sets or price vectors.

**Short lengths.** The first script stores \(F,G,B,U\) multiplied by \(2^{60}\). Start each length \(N\) at prime cutoff 2 with the unscaled values \((N,1,N,N)\). At each prime \(p\le N\), check \(B\ge F-G\) before including \(p\). For each \(p^j\le N\) subtract \(2^{-j}(F_p(h),-G_p(h),U_p(l),B_p(h))\) from the four values. Every division is checked for exactness. Subtract the geometric tail from \(B\) and clip at zero. This uses only previously computed shorter lengths. Store the values needed for primes above \(N\) as in Section 3.1. The count of comparisons is \(\sum_{N=1}^{2500}\pi(N)=497{,}055\).

The second script uses rational numbers and processes all lengths in descending order for each successive prime. It evaluates \(R_r(N)\) directly from the largest prime factors and the individual weights. The smallest margin \(B_r(N)-R_r(N)\) was \(1/4\), at \((r,N)=(7,7)\).

**Intermediate lengths.** The first script adds one to \(\Omega(m)\) for every prime power dividing \(m\), then uses prefix sums to check (12) and both chord bounds of Section 3.3 at each length. The second uses a smallest-prime-factor sieve and certifies entire blocks \([l,u]\). For example it checks \(2\pi(l/5)\ge\pi(u/4)+\pi(u/10)\). For the chord inequality it takes the lower endpoint in each increasing positive term of the difference between the two sides, and the upper endpoint in each subtracted term. It bisects any block that fails this sufficient test. The 332 successful blocks cover all 1,997,500 lengths.

**Constants.** The first script checks the table in Section 3.2 and the rational inequalities in Section 4.1. For \(0<x<20\) it bounds \(e^x\) between the Taylor polynomial through degree 100 and that polynomial plus \(2x^{101}/101!\), since the ratios after the first omitted term are less than \(1/2\). For the estimate of \(B_1\) it uses \(e^{9.21}<10000\) and \(e^{2.22}<9.21\). The second script repeats the table and constant checks. It bounds logarithms by reducing the argument to \([1,2]\) and using the first 18 terms of \(2\operatorname{arctanh}((x-1)/(x+1))\) with a geometric bound on the remainder.

The remaining tests of the divisor expansion, sampling, matching, LP and final products are diagnostics. The general arguments for these steps are in Sections 1 and 2.

### 4.3. A worked example of the rounding argument

Let \(M=154,\ K=55\) and take
\[
 A=\{154,14,22,7,11,77,28,44,56,88\}.
\]
Match \(154,14,22\) to \(2,7,11\), respectively. Take
\[
 E_1=\{77\},\quad E_2=\{56,58\},\quad E_3=\{60,62\},\quad U=\{77,56,60\}.
\]
In prime order \(2,7,11\) the residual demands are \((8,4,5)\). One optimal solution selects \(121,154,176,196\) in full and \(98,198,209\) with weight \(1/2\) each, in addition to \(U\). Its cost \(17/2\) agrees with (3) at prices \((0,1/2,1)\). The three fractional columns are independent on the three tight rows. Rounding up costs \(3/2\), exactly the sum of \(1-z_p\) over the rows.

The first match has \(L(77)=L(154)=3/2\). In (5) it gives \(c_1=1/2\), while the single assigned site contributes \(g(77)=1/4\). This illustrates why the proof allows a residual amount in the first match. The other two matches have nonpositive charges. The ten selected integers after rounding cover the full product.

