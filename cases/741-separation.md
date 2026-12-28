---
id: TP01-C741-R
type: theorem-with-proof
subject: "The same set, negligible modifications and cases where a witness really must change"
status: "Inferences in this study, rechecked in pinned Lean 4.27.0 and 4.33.1 projects. Original construction and partition lemmas due to Ilia Pauzner."
depends_on: [TP01-C741-L, TP01-C741-X]
keywords: [epistemology of mathematics, additive bases, semantic transfer, witness identity, bounded perturbations, proof provenance]
---

# Limits on reusing the same counterexample

Let $A_0$ be [Pauzner’s explicit set at line 374](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L360-L374) and X the [complete additive basis of order two constructed here](741-exact.md). Natural numbers start at 0 and repeated summands are allowed. Write $c(n)=|(A_0+A_0)\cap[0,n)|$.

**Result.** The set $A_0+A_0$ has lower density $1/8$ and upper density 1, with arbitrarily long gaps of consecutive integers. For any set B of natural numbers, assume only
$$
\exists d\in\mathbb N\ \forall b\in B\ \exists a\in A_0\quad |b-a|\le d .
$$
Then $B+B$ also has arbitrarily long gaps of consecutive integers. Hence adding any finite set to $A_0$, or taking any subset of a union of finitely many fixed translates, cannot give a complete basis of order two or even a self-sumset with bounded gaps. In contrast, $X+X=\mathbb N$ and for any disjoint $T,O\subseteq X$ one colour self-sumset has lower density zero. It follows that
$$
\forall d\in\mathbb N\ \exists x\in X\ \forall a\in A_0\quad |x-a|>d .
$$
Thus the difference between the constructions cannot be explained by an alteration of endpoints, starting points, notation or finitely many exceptions alone.

I also checked the [joint statement with named objects](741-provenance.md) in each of two native 4.33.1 environments. The relation between objects within the same version is explicit in `TP01.Pair741.named_separation`. There is no assumption that noncomputable enumerations coincide term by term across versions.

## 1. Provenance of the conclusions

| Question | Name and evidence | Warranted scope |
|---|---|---|
| Which set does the public source actually specify? | `Erdos741.CounterexampleA` at line 374. From line 734 the file proves positive lower density of its self-sumset. | The positive lower bound in that file is $3/256$. A bound alone cannot serve as an exact value. |
| Did the port change the set? | [Line 322 of the port](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/proofs/Erdos741.erdos_741.variants.lower.lean#L322), namespace `Erdos741.LowerDensityCounterexample`. Copy its 31 definitions through the set into the same 4.27 environment. The check `TP01.Compared.equal_objects` passes by `rfl'`. See the [record](../TP01/evidence/741-alignment427.json). | Equality of sets after placing both constructions in common notation and libraries. This does not identify all imports, execution histories or author contributions. |
| What are the densities for the original? | `TP01.Original.exact_lower`, `exact_upper` and `no_density`. See [OriginalLimits](../TP01/replay/targets/OriginalLimits.leaninc). | Additional derivations in this study, ruling out a natural density for this self-sumset. |
| Can the original be augmented to give the required basis? | `omitted`, `unbounded_gaps`, `not_all`, `robust`, `no_bound` and `finite_extras`. See [OriginalGap](../TP01/replay/targets/OriginalGap.leaninc) and [BoundedMove](../TP01/replay/targets/BoundedMove.leaninc). | Rules out arbitrary replacements at bounded one-sided distance. It does not rule out all infinite modifications. |
| What is the new set itself? | `TP01.Interfaces.X` abbreviates `TP01.Exact.CounterexampleA`. Lines 244–246 of generated `Design.lean` define the set, with the entry specified in the [generator](../TP01/replay/exact/construct.py). | The terminal name is shared with the original file. Full namespace and generation steps differ. |
| Do complete coverage and the partition obstruction concern this same X? | `X_selfsum`, `X_forces_zero` and `X_partition` at [FCAPI lines 53–66](../TP01/replay/FCAPI.lean), relying on `whole` at [AllX line 75](../TP01/replay/exact/AllX.lean) and `fixed_colour` at [ExactX line 49](../TP01/replay/exact/ExactX.lean). | They take the same X directly as argument. There is no splicing of two existential results lacking object identifiers. |
| How far apart are they? | `TP01.Original.X_far`, `X_fresh` and `distinct_sets` in [OriginalFar](../TP01/replay/targets/OriginalFar.leaninc). | Both sets of definitions and proofs are cited in the same 4.27 environment, also establishing that $X\setminus A_0$ is infinite. |

The set expression for `X` is
$$
[0,16)\cup\bigcup_k\left(I_k\cup J_k\cup H_k\cup\bigcup_{r<R_k}W_{k,r}\right).
$$
Here $m=7^{6(k+1)}$ and $I_k=[M_k,L_k)$. The set $J_k$ comprises all multiples of Q in $[M_k,N_0)$, and $H_k$ consists of numbers $(m+j)D+B^{\tau(j,u)}$. Three conditions define $W_{k,r}$. It may start two periods early, an offset must place the value at an admissible position, and when no higher digit is maximal the linear form must vanish. We have $P=mD$. See [§§2–4 of the construction](741-exact.md) for all quantities and the recursion for starting points. Here k starts at zero. The definition of $A_0$ looks similar, but $m=2(k+2),P=2mD$, J contains only certain multiples of L and the positions and selection rules for special numbers and W differ. The outer union alone does not identify a witness.

## 2. Locating each run of omissions without taking limits

Use the notation of [the reconstruction of the original set](741-lower.md) throughout this section. Keep it distinct from the periods used for X. Fix a stage and a configuration interval $[S,T)$ with $T=4mS$ and $P\mid S$. Take
$$
z=2S+(m+2)D+u,\qquad 1\le u<m.
$$
Since $m\ge4$ and $u<B\le Q<L<D$, we have $(m+2)D+u<P=2mD$. Moreover $40P\le S$, so $2S<z<T$.

Suppose $z=x+y$ with $x,y\in A_0$. At least one summand must belong to the current W. Call it y. Its residue modulo P is less than $D/2$. The other summand x has two possible kinds.

1. The current W, earlier W in this stage, all terms below L and all special numbers have residues modulo P below $(m+1)D$. The residue of the sum is therefore below $(m+2)D$, contradicting the residue of z.
2. The remaining terms belong to J and are multiples of Q. Adding such a term leaves the linear form unchanged modulo m, so $\phi(z)=\phi(y)=0$. But Q divides $2S+(m+2)D$ and $0<u<m<B$, giving $\phi(z)=u$. Again a contradiction.

Stage k omits $m-1$ consecutive numbers. As $m=2(k+2)$, this gives arbitrarily long gaps. For any $B$ satisfying the one-sided distance condition, every point of $B+B$ is within $2d$ of $A_0+A_0$. Trim $2d$ terms from each end of a gap of length $h+4d$ to get a new gap of length h. Since $0\in A_0$, one uniform d always accommodates any finite additions. This is an impossibility proof independent of any erroneous inference from “lower density less than 1” to “bounded gaps cannot be achieved by filling in points”.

## 3. Rechecking the exact lower density

The [earlier analytical proof, §§4–7](741-lower.md), also treats the spectrum of lower densities under colourings. Here I add integer estimates for mechanical verification specifically for $A_0$. The two upper-bound arguments differ slightly.

**Right endpoint of a configuration.** Temporarily remove the selected special numbers. For the remainder E the original theorem `target_sumset_ncard_bound` gives $m c_{E+E}(T)\le 2T$. Every remaining sum uses at least one removed special number. If the other summand is old, the sum is below $2S$. If new, the sum lies modulo P in q intervals of width at most $D/2+Q$. One interval suffices per selected group because the shifts of the different special numbers in each group are all below Q. By $q=m/2,\ D=4mL,\ Q<L$,
$$
8m\lfloor T/P\rfloor q(D/2+Q)\le(m+1)T .
$$
Add $8m\cdot2S=4T$ and $8m c_{E+E}(T)\le16T$ to obtain $8m c(T)\le(m+21)T$. [OriginalUpper](../TP01/replay/targets/OriginalUpper.leaninc) uses this estimate.

**Each complete period.** An aligned Q-interval admits $h=(B-1)^{2m^2}\cdot8m^2$ choices satisfying the digit restrictions and linear form. From $B^d\le(B-1)^d+d B^{d-1}$ with $d=2m^2$, obtain $mQ\le m^2h+Q$. When adding a special number to a new term, recover the input successively from the group position, the linear form modulo m and the remaining digits. Distinct inputs therefore give distinct sums. The count increment $\Delta$ per complete P-period satisfies $mP\le8m\Delta+P$. See [OriginalMass](../TP01/replay/targets/OriginalMass.leaninc), [OriginalLabels](../TP01/replay/targets/OriginalLabels.leaninc) and [OriginalPeriod](../TP01/replay/targets/OriginalPeriod.leaninc).

**Uniform lower bound.** On $[M,L]$ count each successive integer. In each complete aligned segment in $[L,N_0]$ use J and I to get $n\le4c(n)$, handling the zero multiple of L via $0\in A_0$. Complete periods then concatenate without loss across configurations. The inequality $mP\le n$ absorbs the loss from an incomplete period, giving $mn\le8mc(n)+2n$. The endpoint estimate from the previous stage connects to the initial part of each new stage. For every $K\in\mathbb N$ and all $n\ge M_{K+1}$,
$$
Kn\le8Kc(n)+2n .
$$
See [OriginalBridge](../TP01/replay/targets/OriginalBridge.leaninc) and [OriginalTails](../TP01/replay/targets/OriginalTails.leaninc).

Fix K, let n become sufficiently large and then let K grow. This yields lower density at least $1/8$. The upper bound at the right endpoint of the first configuration of each stage yields the reverse inequality. Further, $[M,L)\subseteq A_0\subseteq A_0+A_0$ and $M/L\to0$ give upper density 1. Start the check with [objects741.py](../TP01/replay/objects741.py). The [record of 45 additional queries](../TP01/evidence/741-objects.json) and [readable output](../TP01/evidence/741-objects.txt) are separate. These 45 queries do not establish the attainable vectors for arbitrarily many colours in the analytical proof.

## 4. Epistemological consequence and a limitation

For a reader who wants only “no”, both constructions refute the positive-lower-density variant. For a reader reusing the witness to refute the positive-natural-density variant, $A_0$ fails even the premise for the parent set, whereas X works directly. For readers allowed to repair the original witness within bounded limits, the first two sections give mathematical evidence of continued impossibility. If unbounded redesign is allowed, X shows that another suitable witness can be built. Usability must therefore be indexed to the permitted relation between an object and its replacement. The distance condition above is a mathematical test case. It cannot be imposed as a duty assumed by every author.
