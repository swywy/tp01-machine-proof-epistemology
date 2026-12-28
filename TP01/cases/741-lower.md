---
id: TP01-C741-L
type: "case-study-and-proof"
subject: "第 741(i) 题下密度版的既有否定证明及其适用边界"
source_class: [公开提案, 版本化代码, 移植记录, 本轮解析证明]
status: "原反例及反驳归于 Pauzner。本轮另给该指定集合自和的精确上下密度与任意有限分色情形的下密度向量"
related: [TP01-C741, TP01-C741-S, TP01-T1, TP01-T8]
---

# 下密度反例的来源与可转移范围

## 1　先看证据如何进入档案

旧[题库快照](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/ErdosProblems/741.lean#L51-L60)标作开放。另有 [Ilia Pauzner 在 2026 年 10 月 29 日提交的提案](https://github.com/google-deepmind/formal-conjectures/pull/7679)，说明用 Gemini 协助，并指向 [aa88a549 的正式目标第 932–967 行](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L932-L967)。那里写的是整个下密度命题的否定，正号在量词之内。其余题目有占位声明，不能把目标的核验情况扩大到整个文件。

[2026 年 11 月 27 日的移植](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/proofs/Erdos741.erdos_741.variants.lower.lean#L16-L24)注明原作者与原文件。[Left to Solve](https://lefttosolve.com/p/Erdos741.erdos_741.variants.lower)报告移植通过其检查。[ProofXiv 的相应条目](https://proofxiv.org/problems/erdos-problem-741-erdos-741-variants-lower)又转述 Left to Solve 的结果。三者不能直接当作三条相互独立的数学路线。截至 2026 年 12 月 28 日此次核对，[提案 #7679](https://github.com/google-deepmind/formal-conjectures/pull/7679) 仍开放，提案的头提交与提案所链接的证明提交是两个记录。[Left to Solve #5190](https://github.com/lefttosolve2/open-math-agents/pull/5190) 已于 11 月 27 日合并。后者第 840 行仍在辅助引理内，最终声明 [`OMA.disproof`](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/proofs/Erdos741.erdos_741.variants.lower.lean#L864-L896) 在第 864–896 行。详见[来源元数据](../evidence/741-records.json)。此处追溯公开出处，不对全球发现优先权作判断。

[逐行比较脚本](../replay/lineage.py)与[输出](../evidence/741-lineage.json)保存了可复算的证据。原文件第 51–924 行与移植第 26–858 行分别去除空行、行首的类别标注和整行注释并清掉行尾空白，均余 769 行。两处差别是 RParam 与 getCfg 的不可约标注。移除这两项标注后，文本完全一致。原文件第 936–967 行与移植第 865–896 行的最后证明体 32 行逐行相同。二者的定理签名写法不同，移植借用题库声明的类型。此检查没有用字符串相似率代替目标核验。Pauzner 原依赖与本轮 APN 环境的密度定义文件第 42–102 行也相同。

**责任分配。** 下密度的否定答案、反例、配置安排、数位条件与两类计数的思路均来自 Pauzner 的代码。下文沿用构造并重写推导，用完整周期精确计数，求出该反例自和的下密度恰为 $1/8$，上密度为 1，再给出所有分色下密度向量。原文件第 734 行起用 $3/256$ 作为正下界，并未把该下界写成精确值。本轮这些定量论证按新推导记录，未作首创性断言。第 4–7 节给出解析证明。其中特定原集合的精确上下密度后来在本项目中[另作 Lean 证明](741-separation.md)。任意多色的可达向量仍按解析证明记录。新增结果均不属于原公开声明。

## 2　一个反例，三个不同结论

记 $A$ 为 [Pauzner 的 CounterexampleA](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L185-L225)，集合定义见同一文件[第 360–374 行](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L360-L374)。记 $c_S(n)=|S∩[0,n)|$，记下、上密度为 $\ell,u$。

> **命题。** $\ell(A)=0,\ u(A)=1$，且
> $$
> \ell(A+A)=1/8,\qquad u(A+A)=1 .
> $$
> 对任意固定 $r≥2$，将 A 分成 r 个互不相交的部分 $C_i$。所有可实现的向量 $d_i=\ell(C_i+C_i)$ 恰为
> $$
> 0≤d_i≤1/8,\qquad |\{i:d_i>0\}|≤1 .
> $$
> 每个向量都可同时令所有 $u(C_i+C_i)=1$，并使每色无限。

因此它反驳正下密度版。它连自然密度版对母集自和的前提也不满足。它还允许两种颜色的自和上密度都达到 1。与[自然密度反例](741-spectrum.md)并看，尽管两份证明答的都是否，两份**特定反例**恰好不能互换。

## 3　重建集合

初始放入 $[0,16)$。从 $M=M_0=16$ 开始，第 $k=0,1,\ldots$ 阶段依次置
$$
q=k+2,\quad m=2q,\quad d=2m^2,\quad B=8m^3,\quad Q=B^{d+1},
$$
$$
L=4MQ,\quad D=4mL,\quad P=2mD,\quad N_0=10mP=80m^3L.
$$
式中的 $N_0$ 是当前阶段的局部量。整数区间均取左闭右开。先加入

1. 整段 $I=[M,L)$。
2. 倍数集 $J=\{aL:1≤a<80m^3\}$。
3. m 组特殊数，每组 $2m$ 个。把数对 $(j,u)$ 与 $1,\dots,d$ 一一对应，记其编号为 $\tau(j,u)$。其中 $0≤j<m,\ 0≤u<2m$。特殊数为
$$
h_{j,u}=(j+1)D+B^{\tau(j,u)} .
$$

每个配置选取互异的 q 组，在各组选 m 个互异特殊数，依序给它们贴上 $0,\ldots,m-1$ 的标号。未选中的数系数一律为 0，选中的系数等于其标号。对应数位系数写作 $a_t$，$1≤t≤d$。与原文件一样，枚举所有这些有序选择。设共有 R 个配置，$R≥1$。把区间 $[N_j,N_{j+1})$ 依次配给它们，$N_{j+1}=4mN_j$。下文用 $[S,T)$ 代表任一配置区间，$T=4mS$。下一阶段起点为 $M_{k+1}=N_R$。

写 $x_t=\lfloor x/B^t\rfloor\bmod B$，对该配置定义
$$
\phi(x)=x_0+\sum_{t=1}^{d}a_t x_t \pmod m .
$$
在该区间中加入所有满足下列三项的 w，记为 W。
$$
w\bmod P<D/2,\qquad w_t≤B-2\ (1≤t≤d),\qquad \phi(w)=0 .
$$

所有集合都落在当前阶段内。尤其 $0<B^{\tau}≤Q/B<D/2$，故特殊数大于 L、小于 P，且不同于 J 中的 L 倍数。后者因为 $L$ 整除 $D$，而 $0<B^\tau<L$。各阶段及各配置区间无重叠。$Q$ 整除 $D/2,L,P$，后续的数位取模与周期计数因此合法。以上是按原定义重新排版，配置的具体顺序不影响证明。

## 4　一个完整周期给出的新增计数

配置区间的端点都是 P 的倍数。任一完整 P 周期内 W 的点数为
$$
w_k=\frac{D}{2m}\,\eta_k,\qquad
\eta_k=(1-1/B)^d \longrightarrow 1 .
$$
因为前 $D/2$ 个位置有 $D/(2Q)$ 个完整 Q 区块。在每个 Q 区块内，高 d 位各有 $B-1$ 种选择。给定它们，最低位有 $B/m$ 种选择使 $\phi=0$。又 $1-\eta_k≤d/B=1/(4m)$。这些计数与配置无关。

任取这个周期内 $z_k$ 个 W 元素，$0≤z_k≤w_k$。把每个元素与本配置选中的全部 $qm$ 个特殊数分别相加，得到**同一 P 周期内恰好 $qm z_k$ 个不同的和**。

- 和仍在本周期。周期内偏移小于 $D/2+mD+Q/B<(m+1)D≤P$。
- 由和在周期内落入哪个 $[(j+1)D,(j+2)D)$，可读出组 j。
- 加上 $(j+1)D$ 不改变模 Q 的低位。再加 $B^\tau$ 时，第 $\tau$ 位不产生进位，故和的 $\phi$ 恰是特殊数的标号。它在已知组内唯一确定选中的特殊数，减去它又唯一确定 w。

令 $\lambda_k=qm z_k/P$。若全部保留，则 $\lambda_k=\eta_k/8$。若固定 $0≤t≤1$，每周期只保留 $z_k=\lfloor t w_k\rfloor$ 个，则
$$
0≤t\eta_k/8-\lambda_k<qm/P=1/(16L).
$$
因此 $\lambda_k\to t/8$。这里的 $qm/P=m/(4D)$，用 $D=4mL$ 即得最后等式。

## 5　配置右端点的上界与反驳

设 $E⊆A$，只看 $T=4mS$ 以下的和。旧项指小于 S 的加数，新项指在当前配置区间中的加数。旧项的分类与 [Pauzner 第 794–924 行](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L794-L924)一致。任何小于 L 的项和此前配置的 W 项都满足模 P 的余数小于 $D/2$。

| 来源 | 和落入的范围 | 个数上界 |
|---|---|---:|
| 两个旧项 | $[0,2S)$ | $T/(2m)$ |
| 两个新项，或新项加一个余数小的旧项 | 模 P 余数小于 D | $T/(2m)$ |
| 新项加 J 中的数，或加未选中的特殊数 | $\phi=0$ | $T/m$ |
| 新项加选中的特殊数 | 每个新项最多 $qm$ 个和 | $qm\,|E∩[S,T)|$ |

第三行利用 J 为 Q 的倍数，或特殊数的相应系数为 0 且无进位。因 $B\mid T$，每个长 B 的对齐区间内满足 $\phi=0$ 的点恰有 $B/m$ 个。不必假设四行互斥。

若每周期 E 最多保留 $z_k$ 个 W 元素，则
$$
c_{E+E}(T)/T≤2/m+\lambda_k .
$$
若 E 不含本配置选中的任何一个特殊数，则上界降至 $2/m$。

**已有反驳的核心。** A 任意二分。每组至少有 m 个特殊数同色，至少 q 个组可取同一种颜色。故有一个已枚举的配置，其选中特殊数全属一色。另一色的自和比例在对应 T 处至多 $2/m$。无穷多阶段中至少一种颜色无穷多次遇到这一上界，故其下密度为 0。若两个互不相交的子集都具有正下密度自和，将其余项全分给其中之一就会产生矛盾。于是任意 r 分色至多一项严格为正。

## 6　所有前缀的下界与精确值

设 E 含初始段、全部 J 和全部特殊数，且每个 P 周期恰选 $z_k=\lfloor t w_k\rfloor$ 个 W 项。要求 E 在每个 I 中至少保留模 8 属于 $X=\{0,1,3,4\}$ 的点。取 $t=1$ 并保留所有 I 就得到 A。

**阶段前半。** 对 $M≤n≤L$，从 $M+7$ 到 $n-1$ 的整数都可由 I 中的 8 倍数和初始段的某个元素相加。因此
$$
c_{E+E}(n)≥c_{E+E}(M)+n-M-7 .
$$
对 $L≤n≤N_0$，用 0 与 J 平移所保留的 I。每个完整的长 L 区块贡献至少 $(L-M)/2-4$，互不重叠。令 $a=\lfloor n/L\rfloor≥1$，有 $aL/n≥1/2$，故此段所有前缀比例至少 $1/4-M/(4L)-2/L$。

**阶段后半。** 对 $N_0≤n≤M_{k+1}$，因各配置首尾都与 P 对齐，所有完整周期均可累加。即便配置数量极大，也只在当前 n 处至多损失一个不满周期。
$$
c_{E+E}(n)≥c_{E+E}(N_0)+\lambda_k P\left\lfloor\frac{n-N_0}{P}\right\rfloor.
$$
第一个比例最终至少 $1/8$，而 $\lambda_k≤1/8$，所以充分大 k 时，本段比例至少 $\lambda_k-\lambda_k/(10m)$。特别地，下一阶段的起点比例至少为 $t/8-o(1)$。代回前半第一式，取 $c(M)/M$ 与 1 的较小者再减 $7/M$，即知从 M 到 L 的间隔也没有遗漏。三段合起来给出 $\ell(E+E)≥t/8$。第 5 节的端点上界给出反向不等式。

由此 $\ell(A+A)=1/8$。在 $n=L$ 处 $c_A(L)/L≥1-M/L\to1$，又 $0∈A$，故 $u(A)=u(A+A)=1$。在任一配置右端点 $c_A(T)/T≤1/(4m)+w_k/P≤1/(4m)+1/(4m^2)$，所以 $\ell(A)=0$。

## 7　构造所有分色向量

给定目标中唯一可正的一色 E，令 $t=8d_E$。全零时任意指定一色 E。把初始段、J、全部特殊数、每周期任选的 $\lfloor t w_k\rfloor$ 个 W 元素、I 中模 8 属于 X 的点分给 E。每个阶段把所有未分配元素给另一色，轮流覆盖其余每色。第 6 节给出 $\ell(E+E)=d_E$。任何其余颜色在当前阶段没有 J 或特殊数，其全部更早阶段的项都小于 M。故在 $T$ 以下每个加数的模 P 余数都小于 $D/2$，自和比例至多 $D/P=1/(2m)$，下密度为 0。

最后 $X+X$ 与 $Y+Y$ 均覆盖模 8 的全部余类，其中 $Y=\{2,5,6,7\}$。对 $2M+7≤n≤2L-9$，能使 $a,n-a$ 都在 I 中的整数 a 构成至少含 8 个连续整数的区间，故总能选到两项均属于要求的余类集。因此 E 和轮到的另一色在该阶段均覆盖这整段自和，各自无穷多次在前缀 $2L$ 上达到 $1-o(1)$。相应的上密度均为 1，且所有颜色都无限。上界由第 5 节和 $C_i+C_i⊆A+A$ 得到。证毕。

**范围。** 本节不声称刻画所有可能的上下密度联合向量，也没有认领第 741(i) 题的新解。它给出一个能直接检验“同答是否等于同一个反例足够”的案例。数值方向与命题范围须分开归档。
