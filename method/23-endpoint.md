---
id: TP01-T23
type: theorem-with-proof
subject: "Separating an exact value from the critical lower bound"
depends_on: [TP01-T14, TP01-T15, TP01-T17, TP01-T18]
status: "Lean 4.27, main theorem TP01.Size.Edge.cost"
keywords: [endpoint, power comparison, stabilising limit, proof reuse, limit inferior]
---

# Given the exact limit inferior, does that very lower bound hold?

Continue with the classes in [T18](18-cells.md) for which **all power comparisons have already been fixed**. Count positive elements by $a(n)=|A\cap[1,n]|$ and put $r_A(n)=a(n)/\sqrt n$. Let
$$
H_A(p)\iff \exists N\,\forall n\ge N,\ r_A(n)\ge p,\qquad
v(A)=\liminf_{\mathbb R}r_A(n).
$$
Write $E(A)$ for $r_A(n)\to+\infty$. Here $H_A(v(A))$ means that eventually this **weak lower bound** is always met. Equality need never occur. The examples $1-1/n$ and $1+1/n$ show that the limit of a general real sequence cannot answer this question. They do not meet this case’s constraints of integer counting, divisibility, a common prefix and an entire power table. We show that even these constraints leave ambiguity.

## 1 A sufficient summary of all lower bounds

Put $\sigma(A)=(E(A),v(A),H_A(v(A)))$. For any set,
$$
H_A(p)\iff E(A)\ \lor\ p<v(A)\ \lor\ [p=v(A)\land H_A(v(A))].
$$
Indeed, if $E$ fails, the set of eventual lower bounds contains 0, is bounded above and has supremum v. Every strictly smaller number belongs to it. Whether the supremum itself belongs requires a separate judgement. If $E$ holds every lower bound holds, while real-valued v is 0 by the library convention. Conversely, all truth values of $H_A$ determine E, v and the endpoint truth value. Two objects therefore have identical $\sigma$ exactly when they agree on every H. See `criterion`, `sufficient` and `necessary` in [Cuts](../TP01/replay/edge/Cuts.lean).

The equivalence makes no claim that the three entries are mutually independent. In the ambiguous class below, for example, $v=0$ holds exactly when E holds. Nor is a finite page presumed to accommodate an arbitrary exact real.

## 2 Even if only one entry is missing

Fix an ambiguous $\mathcal C=\mathcal C(U,T,F,n)$ and take any $S\subseteq\mathbb R$. A bottom-level judgement has E, v and $H_A(q)$ for every $q\in S$ and can inspect finitely many memberships at each object. Any function of the given information is allowed without charge.

> **Theorem T23.** The minimum height of binary stabilising limits for $H_A(p)$ on $\mathcal C$ is
> $$
> 0\quad(p\le 1\ \text{or}\ p\in S),\qquad
> 2\quad(p>1\ \text{and}\ p\notin S).
> $$
> For each $p>1$ the class contains two objects both satisfying $\neg E$ and $v=p$, agreeing at every $q\ne p$ but giving opposite answers at p. Even with this value and all other answers fixed, one can continuously simulate any local test of the form $\exists i\,\forall j$.

The main checks are `pair` and `cost` in [EndpointCost](../TP01/replay/edge/EndpointCost.lean) and `carry` in [EndpointFamily](../TP01/replay/edge/EndpointFamily.lean). If S consists of all rationals, any preselected irrational $p>1$ can still be this gap. Density of values and readability of an endpoint are different properties.

**Easy direction.** Here $L(1/2)$ holds, so all $p\le1$ qualify. A supplied answer for p can be read directly. All other cases take at most two layers. Fix N, check $N,\ldots,N+j$ successively and take the stabilising limit over j. Then test whether some candidate among an increasing initial segment of N values succeeds, giving the second layer. The bottom level needs membership only up to the point under comparison.

## 3 Changing just the endpoint

Take the witness $A$ from T18 in the same class satisfying E and $L_A(c)\iff c\ge1/2$. Let $p>1$. Following [T17](17-recovery.md) construct $C\subseteq A$, preserving the original prefix through R and thinning thereafter to quota $\lfloor p\sqrt m\rfloor+1$. Choose R sufficiently large and at least n and 2. Write $x_m=c(m)$ for the count of C and $y_m=a(m)-x_m$. Lower-case c denotes a count only in this section. Put $D=R+2$.

- For $m\ge R$ we have $x_m\ge p\sqrt m$. Arbitrarily late contact positions j satisfy $x_j<p\sqrt j+D$. This bounds the error from restoring at most R initial members and from the thinning quota.
- Both $x_m$ and $y_m$ are nondecreasing and tend to infinity. The latter claim follows by contradiction. If the counts of A exceeded those of C by only a bounded amount, $r_A\to+\infty$ would force $r_C\to+\infty$, contradicting the contact positions.
- Choose $K\ge R$ so that for $m\ge K$ we have $(p-1)\sqrt m\ge D$. For each i take a contact position $j_i>K+i$ satisfying $x_{j_i}\ge x_{K+i}+D$. The positions are chosen in advance independently of later signals. See [Contact](../TP01/replay/edge/Contact.lean) and [Window](../TP01/replay/edge/Window.lean).

Given an arbitrary binary signal $b_i$ write $[t]_+=\max(t,0)$. If $b_i=1$ prescribe at m a temporary deficit
$$
d_i(m)=\big[D-[x_{j_i}-x_m]_+-[y_m-y_{j_i}]_+\big]_+ .
$$
For $b_i=0$ put $d_i(m)=0$. Set $d(m)=\max_i d_i(m)$. The maximum is attained because of the integer bound. For given m all terms with $K+i\ge m$ vanish, so only finitely many signals are needed. Each active curve reaches D at $j_i$ and later vanishes as the available slack grows. Taking the maximum keeps the deficit at most D even with several curves active.

**Why these numbers count an actual set.** Write $\Delta$ for the difference from m to $m+1$. Every curve satisfies
$$
-\Delta y \le \Delta d_i \le \Delta x .
$$
Use the next point’s maximiser for the upper bound and the current one’s for the lower bound to obtain the same inequality for d. Thus
$$
0\le\Delta(x-d)\le\Delta x+\Delta y=\Delta a .
$$
The initial value is 0. Each increase of $x-d$ must be by 1 and can occur only at a member of A. Include the positions of increase in B and give 0 the same membership as in C to obtain $B\subseteq A$. The size of D and choice of K ensure $r_B\ge1$ from R onwards. Membership through R is preserved, B is infinite and P is inherited. By the same-table argument of T17, $B\in\mathcal C$. See [Deficit](../TP01/replay/edge/Deficit.lean), [Shift](../TP01/replay/edge/Shift.lean) and `Window.same_record`.

**Endpoint.** Prefix counts of B and C differ by at most D, so v is still p. With finitely many active signals d eventually vanishes and $H_B(p)$ holds. With infinitely many, every active $j_i$ gives
$$
|B\cap[1,j_i]|=x_{j_i}-D<p\sqrt{j_i},
$$
and $j_i>K+i$, so $\neg H_B(p)$. This proves `fixed` and `endpoint` in [Attainment](../TP01/replay/edge/Attainment.lean). Neither case gives E. Both C and B are obtained from A. B need not be a subset of C. Deletion without restoration would change the subsequent judgement.

## 4 Why one layer is insufficient

As in [T15](15-limits.md), for locally decidable $Q_{ij}$ repeatedly test whether the first few candidate proposals have all been refuted. Signal the first time each finite initial segment is fully refuted. Signals eventually cease exactly when $\exists i\,\forall j\, Q_{ij}$. With a valid proposal only finitely many initial segments preceding it can trigger. Without one every initial segment triggers, and the ith segment cannot trigger before step i.

The construction in the last section makes each output membership a function of finitely many signals with all remaining known fields fixed. If a single layer sufficed, substitution into that construction would settle all such two-quantifier questions and their negations in one layer. Taking `D2` from [Diagonal](../TP01/replay/inquiry/Diagonal.lean) gives a contradiction. Continuity here means that a finite prefix fixes each discrete response at each input. No executable generating program is claimed for arbitrary noncomputable real p.

## 5 Bearing on handover

Even if a proof gives a value sufficient for limit calculations, a recipient wishing to use it directly as an **eventual pointwise** lower bound still needs grounds concerning inclusion of the endpoint. In this example, inspecting every other threshold and even knowing the value exactly cannot replace those grounds. This goes beyond the danger that approximation error might affect an answer. All shared values are exact. [T24](24-reports.md) next asks which summaries suffice when the recipient selects a question only after handover.
