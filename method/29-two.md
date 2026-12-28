---
id: TP01-T29
type: theorem-with-proof
subject: "Under a common existential conclusion, does the textual lower bound apply to the example in the supplement?"
depends_on: [TP01-T11, TP01-T22, TP01-T26]
status: "Comparison of reconstructed prose with the original code, Lean 4.27. Readers must review the correspondence between text and definition."
keywords: [actual case, mathematical understanding, proof translation, availability of evidence, definitional equality, technological mediation]
---

# A numerical judgement true in the paper and false for the example in the supplement

## 1 A dispute that can be located

Appendix B.4 of Tsoukalas et al. discusses Erdős Problem 12(i) in [v1, pp. 30–31](https://arxiv.org/pdf/2605.22763v1#page=30) and [v2, pp. 31–32](https://arxiv.org/pdf/2605.22763v2#page=31). The numerical statement at the end of the proof is
$$
\liminf_{N\to\infty}\frac{|A\cap[1,N]|}{\sqrt N}\ \ge\ \frac{1}{\sqrt 2}.
$$
The formal question requires only strict positivity. The appendix directs readers to a related [Lean file](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_12.parts.i.lean#L1228-L1236). Its existence proof explicitly uses `Erdos12.MyGoodSet`.

Make the question precise. Can readers use the supplement to infer that there exists an admissible A with positive limit inferior? Yes. Can they also enter **the value in the appendix** in the entry for **the set used in that file**? For the fixed version the answer is no. See [TwoWitnesses](../TP01/replay/printed/TwoWitnesses.lean).

| Two sources for the same problem | Set | Real-valued limit inferior v | Eventually $r(N)\ge1$ | $v\ge 1/\sqrt2$ |
|---|---|---:|---|---|
| Present reconstruction of the prose formula in B.4 | `TP01.PaperA.paper` | 1 | Yes | Yes |
| Object actually used by the original Lean file | `Erdos12.MyGoodSet` | 1/2 | No | No |

Both rows give infinite sets of positive integers satisfying $P^+$ and hence the public distinctness condition. Arbitrary finite additions and deletions preserve the last three columns. Exact values and finite-modification results in the table are derived in this project. Credit for the original formula in prose and the corresponding proof belongs to the original authors. Howe et al. [p. 3](https://hexagonmath.org/pdf/2611.00765v1#page=3) already give explicit arguments for the single-block capacity and finiteness of the real-valued limit inferior for a construction like the one in the supplement.

## 2 Choices in reconstructing the object in the text

Reading the natural numbers as beginning at 0, let $F_i$ be the ith odd prime with $F_0=3$. Put
$$
f(0)=0,\qquad f(n)=3f(\lfloor n/2\rfloor)+(n\bmod2),\qquad
M_i=\prod_{j<i} F_j,\quad V_i=F_i M_i .
$$
Let $C_i$ be the unique integer in $[0,V_i)$ congruent to 0 modulo $F_i$ and to 1 modulo $M_i$. Set
$$
k_i=(i+20)^3,\quad Y_i=3^{k_i},\quad
P_i=10V_iY_i+C_i,\quad u_i=\lfloor\sqrt{P_i}\rfloor,
\quad B_i=\{P_i+V_i f(y):0\le y<u_{i+1}\}.
$$
The object reconstructed here is $D=\bigcup_{i\ge0} B_i$. The symbols $P_i,M_i$ follow the paper locally in this section and differ from the notation for the supplement in [T26](26-named.md).

Under this reading $M_0=1$ and hence $C_0=0$. The argument in the same passage of the original uses $P_i>10V_iY_i$ at one point. At $i=0$ the weak inequality $\ge$ suffices. We establish the scale inequalities for all $i\ge0$. This particular script does not cover a reading indexed from 1 that also changes the entire prime sequence and exponents. If one merely drops the first block, the finite-modification result applies.

[PaperBlocks](../TP01/replay/printed/PaperBlocks.lean) lists the definitions. The same extraction and normalisation on the two PDF versions yields the same 3,410 code points. See the [record](../TP01/evidence/printed.json). Extracted text can lose superscript and subscript positions, so the printed formulae on the two pages of v2 were checked separately. The program checks only file identity and text anchors. Correspondence with formulae still rests on contestable human reading.

## 3 Why the blocks work

A Bertrand-type upper bound gives $V_i\le2^{(i+2)^2}$. Using $3^5<2^8$ and
$$
5\big(4+(i+4)^2\big)+8(i+21)^3\le 10(i+20)^3
$$
gives $P_{i+1}<4^{k_i}$ and hence $u_{i+1}<2^{k_i}$. The recurrence gives $f(y)<3^k$ whenever $y<2^k$. Thus
$$
P_i\le x<P_i+V_iY_i\le1.1P_i\quad(x\in B_i).
$$
Also $P_{i+1}\ge(i+2)^4P_i$ and the blocks are strictly separated. See [PrintedRadius](../TP01/replay/printed/PrintedRadius.lean).

Suppose a lies in block i. If at least one of the larger summands is in a later block, their sum has residue 1 or 2 modulo $F_i$. If both are in the same block as a, then $2a<b+d<3a$. Either case precludes divisibility, allowing $b=d$. The original discusses absence of three-term arithmetic progressions. Under the larger-summand condition in this question the interval width suffices within a block. This tests **whether deleting a step still leaves a proof of the target**, without a causal inference about the authors’ process of discovery. See [PaperLegal](../TP01/replay/printed/PaperLegal.lean).

## 4 Exact margin throughout the interval

Write $d(N)=|D\cap[1,N]|$ and $s_i=|D\cap[1,P_i)|$. Strict increase of f and exact capacities of the disjoint blocks give
$$
s_0=0,\qquad s_{i+1}=s_i+u_{i+1},\qquad
i\le s_i\le 2u_i .
$$
The last upper bound uses $u_{i+1}\ge(i+2)^2u_i$. See [PaperCount](../TP01/replay/printed/PaperCount.lean).

**The key is a lower bound when a block is only partly filled.** [TernaryMap](../TP01/replay/printed/TernaryMap.lean) gives $f(y)^3\le y^5$. The even step uses $3^3<2^5$. For odd $y=2t+1$ with $t\ge1$, use $f(t)\ge t$ to get $(3f(t)+1)t\le (3t+1)f(t)$, cube both sides and apply the induction hypothesis and $(3t+1)^3t^5\le(2t+1)^5 t^3$. Check $y=0,1$ directly.

Also $V_i^6\le P_i$. For $y\le u_i$,
$$
(V_i f(y))^3\le (u_i+1)y^5\le (u_i+1)^3y^3.
$$
For $y>u_i$ the block width suffices. Thus for every $0\le y<u_{i+1}$,
$$
P_i+V_i f(y)\le (u_i+1+y)^2 .
$$
When $P_i\le N<P_{i+1}$ take $t=\max(0,\lfloor\sqrt N\rfloor-u_i-1)$. The first t positions have all been counted and $d(N)\ge s_i+t$. Since $s_i=u_i+s_{i-1}$, earlier blocks absorb all rounding losses. Specifically, for a natural number k,
$$
N\ge P_{k+3}\ \Longrightarrow\
d(N)\ge \lfloor\sqrt N\rfloor+k+1\ge\sqrt N+k .
$$
Thus $d(N)-\sqrt N\to+\infty$. See [PaperMargin](../TP01/replay/printed/PaperMargin.lean).

Conversely, at the starting positions,
$$
d(P_{i+1})\le s_{i+1}+1\le u_{i+1}+2u_i+1,\quad
\frac{d(P_{i+1})}{\sqrt {P_{i+1}}}\le1+\frac{3}{(i+2)^2}.
$$
The real-valued limit inferior is therefore exactly 1 and the lower bound 1 itself is eventually met. Both upper and lower estimates tolerate any fixed constant perturbation of counts. The formal conclusion `robust` in [PaperCut](../TP01/replay/printed/PaperCut.lean) concerns finite changes of membership.

## 5 Limits of the verdict

* In Lean `same_claim` identifies both existential proofs with the public affirmative answer at the level of proof values. This uses proof irrelevance for propositions and identifies neither scripts nor witnesses.
* The declarations `different` and `robust` show that the original numerical criterion gives opposite responses for the two listed objects. The declaration `separation` further proves that $D\setminus\mathrm{MyGoodSet}$ is infinite.
* The declaration `hidden` refutes an even weaker request. Given only the existential proof value one cannot accurately recover for all introduction terms even the single bit indicating whether the set introduced clears the numerical threshold in the paper. Inspection of the scripts can distinguish them. There is thus reason to list the two construction routes separately.
* Both proofs support an affirmative answer to the same problem. The foregoing does not show that the appendix must translate any one script line by line, that no other formal proof exists in the materials or that the authors promised identical sets. An error arises only in attributing the additional conclusion of one route to the other without grounds.
