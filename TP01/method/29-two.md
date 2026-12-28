---
id: TP01-T29
type: theorem-with-proof
subject: "同一个存在结论下，正文下界能否用于附件原例"
depends_on: [TP01-T11, TP01-T22, TP01-T26]
status: "正文重建与原始代码对照，Lean 4.27。文本到定义的对应由读者复核"
keywords: [真实案例, 数学理解, 证明翻译, 证据可用性, 定义相等, 技术中介]
---

# 一个在论文里成立、在附件原例上为假的数值判断

## 1　可定位的争议

Tsoukalas 等的附录 B.4 在 [v1 第 30–31 页](https://arxiv.org/pdf/2605.22763v1#page=30)、[v2 第 31–32 页](https://arxiv.org/pdf/2605.22763v2#page=31) 讨论 Erdős 第 12(i) 题。证明结束处写出的数值为
$$
\liminf_{N\to\infty}\frac{|A\cap[1,N]|}{\sqrt N}\ \ge\ \frac{1}{\sqrt 2}.
$$
正式题目只要求严格大于零。附录把相关 [Lean 文件](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_12.parts.i.lean#L1228-L1236) 交给读者。该文件的存在证明明确使用 `Erdos12.MyGoodSet`。

把问题精确化。若读者只想用附件推出“存在一个符合条件的 A，其下极限为正”，可以。若读者要把**附录中的数值**填入**该文件所用集合**的条目，是否也可以？对固定版本，答案为否。结果见 [TwoWitnesses](../replay/printed/TwoWitnesses.lean)。

| 同一问题的两份材料 | 集合对象 | 实数下极限 v | $r(N)\ge1$ 最终成立 | $v\ge 1/\sqrt2$ |
|---|---|---:|---|---|
| B.4 文字公式的本文重建 | `TP01.PaperA.paper` | 1 | 是 | 是 |
| 原始 Lean 文件实际使用的对象 | `Erdos12.MyGoodSet` | 1/2 | 否 | 否 |

两行均为无限正整数集，均通过 $P^+$，从而通过公开的互异条件。任意有限增删都保留后三列。表中精确值和有限增删结论都是本项目的推导。文字公式的原始出处与相应证明归原作者。Howe 等 [第 3 页](https://hexagonmath.org/pdf/2611.00765v1#page=3) 已对附件式构造明确写出单段容量和实数下极限有限的论证。

## 2　重建文字对象时的选择

按自然数从 0 开始的读法，$F_i$ 为第 i 个奇素数，$F_0=3$。令
$$
f(0)=0,\qquad f(n)=3f(\lfloor n/2\rfloor)+(n\bmod2),\qquad
M_i=\prod_{j<i} F_j,\quad V_i=F_i M_i .
$$
$C_i$ 为 $[0,V_i)$ 内模 $F_i$ 余 0 且与 1 模 $M_i$ 同余的唯一整数。设
$$
k_i=(i+20)^3,\quad Y_i=3^{k_i},\quad
P_i=10V_iY_i+C_i,\quad u_i=\lfloor\sqrt{P_i}\rfloor,
\quad B_i=\{P_i+V_i f(y):0\le y<u_{i+1}\}.
$$
本文重建对象 $D=\bigcup_{i\ge0} B_i$。符号 $P_i,M_i$ 仅在本节按论文使用，与 [T26](26-named.md) 附件式记号不同。

在该读法下，$M_0=1$，故 $C_0=0$。原文同段论证有一处用 $P_i>10V_iY_i$，在 $i=0$ 用 $\ge$ 即可。我们把尺度不等式证到所有 $i\ge0$。从 1 编号且同时改变整个素数列和指数的读法未由这一具体脚本覆盖。若仅是去掉首个区块，则适用有限增删结论。

[PaperBlocks](../replay/printed/PaperBlocks.lean) 列出定义。两版 PDF 采用相同截取及规范化得到相同的 3,410 个码位，见 [收据](../evidence/printed.json)。提取文本会丢失上下标位置，故另按 v2 两页的印刷公式核对。程序只检查文件身份和文本锚点。公式对应依然是一项可以质疑的人工阅读。

## 3　区块成立的理由

由 Bertrand 型上界，$V_i\le2^{(i+2)^2}$。用 $3^5<2^8$ 及
$$
5\big(4+(i+4)^2\big)+8(i+21)^3\le 10(i+20)^3
$$
得到 $P_{i+1}<4^{k_i}$，故 $u_{i+1}<2^{k_i}$。由递归式，$y<2^k$ 蕴含 $f(y)<3^k$。于是
$$
P_i\le x<P_i+V_iY_i\le1.1P_i\quad(x\in B_i).
$$
此外 $P_{i+1}\ge(i+2)^4P_i$，各段严格分开。见 [PrintedRadius](../replay/printed/PrintedRadius.lean)。

若 a 在第 i 段，两个较大加数中至少一个在以后段，则它们的和模 $F_i$ 余 1 或 2。若都在同段，则 $2a<b+d<3a$。两者均排除整除，允许 $b=d$。原文论及无三项等差数列的性质。在此题较大加数的条件下，同段只需区间宽度。这是一个**删除论证步骤仍可证明目标**的检验，未作关于原作者发现过程的因果推断。详见 [PaperLegal](../replay/printed/PaperLegal.lean)。

## 4　全区间的精确剩余量

写 $d(N)=|D\cap[1,N]|$，$s_i=|D\cap[1,P_i)|$。由 f 严格递增、互不重叠的各段具有精确容量，
$$
s_0=0,\qquad s_{i+1}=s_i+u_{i+1},\qquad
i\le s_i\le 2u_i .
$$
最后一个上界用 $u_{i+1}\ge(i+2)^2u_i$。见 [PaperCount](../replay/printed/PaperCount.lean)。

**关键是只装入部分区块时的下界。** [TernaryMap](../replay/printed/TernaryMap.lean) 给出 $f(y)^3\le y^5$。偶数步由 $3^3<2^5$。奇数 $y=2t+1$ 且 $t\ge1$ 时，用 $f(t)\ge t$ 得 $(3f(t)+1)t\le (3t+1)f(t)$，立方并用归纳假设及 $(3t+1)^3t^5\le(2t+1)^5 t^3$。$y=0,1$ 直接检验。

又 $V_i^6\le P_i$。若 $y\le u_i$，有
$$
(V_i f(y))^3\le (u_i+1)y^5\le (u_i+1)^3y^3.
$$
若 $y>u_i$，用区块宽度即可。因此对所有 $0\le y<u_{i+1}$，
$$
P_i+V_i f(y)\le (u_i+1+y)^2 .
$$
当 $P_i\le N<P_{i+1}$，取 $t=\max(0,\lfloor\sqrt N\rfloor-u_i-1)$。前 t 个位置均已计入，$d(N)\ge s_i+t$。由于 $s_i=u_i+s_{i-1}$，更早的区块足以吸收所有取整损失。具体地，对于自然数 k，
$$
N\ge P_{k+3}\ \Longrightarrow\
d(N)\ge \lfloor\sqrt N\rfloor+k+1\ge\sqrt N+k .
$$
所以 $d(N)-\sqrt N\to+\infty$，见 [PaperMargin](../replay/printed/PaperMargin.lean)。

反向看开始位置，
$$
d(P_{i+1})\le s_{i+1}+1\le u_{i+1}+2u_i+1,\quad
\frac{d(P_{i+1})}{\sqrt {P_{i+1}}}\le1+\frac{3}{(i+2)^2}.
$$
因此实数型下极限恰为 1，且下界 1 本身最终达到。上、下估计均能容纳任意固定常数的计数扰动。形式结论 [PaperCut](../replay/printed/PaperCut.lean) 的 `robust` 针对有限成员改动。

## 5　判决的边界

* `same_claim` 在 Lean 中让两条存在证明与公开的肯定答案在证明值上相等。这里用的是命题的证明无关性，完全没有识别两条脚本或两个见证。
* `different` 与 `robust` 证明原文数值对列出的两个对象给出相反结论。`separation` 还证明 $D\setminus\mathrm{MyGoodSet}$ 无限。
* `hidden` 反驳一个更弱的请求。只读该存在证明值，连“它引入的集合是否通过论文的数值门槛”这一位答案都不能对所有引入项准确恢复。检查脚本可以区分。故这里有理由分列两条构造路径。
* 两个证明支持同一题目的肯定答复。以上没有证明附录必须逐行翻译某一个脚本，没有断定资料中另无其他形式证明，也没有认定作者曾许诺两个集合相同。错误只会发生在把一条路径的额外结论无依据地归到另一条路径时。
