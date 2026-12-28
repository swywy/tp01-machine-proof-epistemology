---
id: TP01-T30
type: theorem-with-proof
subject: "同一个 c、同一素数列和余数，印刷构造与附件能互相替代到什么程度"
depends_on: [TP01-T11, TP01-T19, TP01-T27]
status: "Lean 4.27 核查一般定理。第 5 节是独立整数复算"
keywords: [可复用性, 参数选择, 证明个体化, 数学理解, 数字构造, 见证]
---

# 何时可以说一份证明给的集合更强

比较只限于一个问题族。对两个集合 A、B，若 B 满足的每个最终幂次下界 $L_B(d)$，A 都满足，且至少有一个 d 只在 A 成立，就说 **A 支持更多的幂次下界**。这不要求 $B\subseteq A$。下面还会证明 $A\setminus B$ 无限。

[第 12 题](../cases/12.md)的公开 (ii) 证明先固定 $c\in(0,1)$。给定该 c，令 $a=\lceil3/\min(c,1/2)\rceil+1$。按附件实际用到的范围，在每个 $(2^{i+1},2^{i+2}]$ 中取素数 $p_i$。以最小非负余数实施同余条件。用 [T27](27-choices.md) 的附件式区块得到 U。另一路遵循 Tsoukalas 等 [v1 第 31–33 页](https://arxiv.org/pdf/2605.22763v1#page=31)、[v2 第 32–34 页](https://arxiv.org/pdf/2605.22763v2#page=32)，用同一列 $p_i$ 和同一余数做文字构造。字母表大小 m 可变，但每次构造开始时固定一次。

> **T30。** 对任何合格字母表及下述合格球面，每个文字对象与 U 之间恰有一个支持更多的幂次下界。没有平局。取 $m=2^{2a-1}$ 或 $2^{4a}$ 分别得到 F、G，两者都合格。在此问题族上有严格次序
> $$
> G\ \succ\ U\ \succ\ F .
> $$
> 三者满足原题给定的 c、严格整除条件 $P^+$ 和正整数要求。它们都不能单独承担所有正指数。即使把公开题的定理值、给定 c、素数列和余数规则全部交出，仍缺少判断文字对象能否严格胜过 U 的信息。

## 1　钉住文字对象

令 $b=2m+1$，$m\ge2$，$\theta=\log m/\log b$，$\lambda(m)=1-\theta$。原文要求 $m>b^{1-c/2}$，等价于 $\lambda(m)<c/2$。此处先取一般的两两互素 $3\le p_i\le4^{i+2}$。写 $L_i=\prod_{j=0}^i p_j$。$0\le R_i<L_i$，模 $p_i$ 余 0，模先前各因子余 1。原文只明写了上界。此节的非负代表元是具体解释选择。[T19b](19-choices.md) 的**上界**允许更一般的有符号平移。

记 $V_i=(i+10)^4$、$D_i=V_i-1$。任选整数列 $K_i$，使
$$
S_i=\big\{v\in\{1,\dots,m\}^{D_i}:\ \sum_j v_j^2=K_i\big\},\qquad
(V_i m^2+1)\,|S_i|\ge m^{D_i}.
$$
对每个 i 都能如此选择，因为平方和只有至多 $V_i m^2+1$ 个可能值。取
$$
A_i=\left\{L_i\Big(mb^{D_i}+\sum_{j=0}^{D_i-1}v_j b^j\Big)+R_i:\ v\in S_i\right\},\qquad
A=\bigcup_i A_i .
$$
采用原文向量公式中含两个端点的数字集。$K_i$ 是**平方**半径，可以随 i 变。若把 K 解释成跨所有维度的同一有限常数，则 $D_i>K$ 时没有允许向量，当然不满足上述容量条件。我们不采用这种读法。

[Shell](../replay/sphere/Shell.lean) 以有限抽屉原理证明存在性。[Numerals](../replay/sphere/Numerals.lean)验证数字编码单射和低位界。[SphereData](../replay/sphere/SphereData.lean) 以奇素数列给出非空实例。[SharedModuli](../replay/sphere/SharedModuli.lean) 的 `canonical`、`synchronized` 另证附件每种允许的素数列及项目所选最小非负余数均可直接用作本节参数。后者用到公开的 `sarkozy_CRT_single`。先前只知满足模条件的最小自然数。再对 $L_i$ 取余仍满足模条件，故它原已小于 $L_i$。

## 2　从完整区块到任意 N

设 $T_i=L_i b^{D_i}$、$H_i=(m+1)T_i$。所有 $x\in A_i$ 满足 $mT_i\le x<H_i$。各段分离。最小项 a 若与两大项都同段，则 $2a<b'+d'<3a$，后一不等式用 $2(m+1)\le3m$。若有后段项，则和模该段因子余 1 或 2。于是 $P^+$ 成立。这里仍不必证明球面没有三项等差数列。[SpherePieces](../replay/sphere/SpherePieces.lean)、[SphereLegal](../replay/sphere/SphereLegal.lean)。

令 $N\in[H_i,H_{i+1})$。已经完成第 i 段，因此
$$
(V_i m^2+1)a_A(N)\ge m^{D_i},\qquad
N\le b^{u_i},\qquad u_i=1+(i+3)^2+D_{i+1}.
$$
第二式利用 $L_{i+1}\le4^{(i+3)^2}$。不需要声称比值在下段开始前达到整个区间的最小值。令 $x=i+10$、$s_i=4x+3$，有
$$
V_i m^2+1\le b^{s_i},\qquad
s_i+1\le x^3,\qquad u_i\le x^4+6x^3 .
$$
第一式用 $x\le 2^x$。取 $\lambda(m)<d\le1$，$e=1-d$。当 $x(\theta-e)\ge7$ 时
$$
s_i+u_i e\le D_i\theta .
$$
因 $e<\theta<1$，将上式左侧估为 $x^3-1+(x^4+6x^3)e$ 可直接核对。于是 $(V_i m^2+1)N^{1-d}\le b^{D_i\theta}=m^{D_i}$。结论也适用于更大 d。用成功范围内稍小的参数即可得归一化比值趋于无穷。详见 [FourthMargin](../replay/sphere/FourthMargin.lean)、[SphereEdge](../replay/sphere/SphereEdge.lean)。

反向用 [T19b](19-choices.md) 的 $a_A(N)=o(N^\theta)$，适用于球面的一切选择，故
$$
\lim_{N\to\infty}\frac{a_A(N)}{N^{1-d}}=
\begin{cases}
0 & d\le \lambda(m),\\
+\infty & d>\lambda(m).
\end{cases}
$$
这比“选定 c 可以成功”多决定了一整族后续用途。对 U 的临界结论应看 T19a。其临界比值沿一列趋零，这里没有把 U 在临界处的全序列也判作趋零。

## 3　次序严格，两边皆能发生

U 支持的 d 恰为 $d>\delta=1/(2a)$。若 $\theta$ 是非负有理数 $r/s$，$s>0$，则 $m^s=b^r$，两边模 m 分别为 0 和 1。故 $\lambda(m)\ne\delta$。当 $m=2^n$、$n\ge1$，
$$
\frac{1}{n+1}<\lambda(2^n)<\frac{2}{n+2}.
$$
这是 $2^{n+1}<b<2^{n+2}$ 的直接推论。代入 $n=2a-1$、$4a$，并用 $1/a<c/2$，得到
$$
0<\lambda(2^{4a})<\delta<\lambda(2^{2a-1})<c/2 .
$$
因此两种 m 均为原文许可的取值，且相对 U 的比较方向相反。[IrrationalCut](../replay/sphere/IrrationalCut.lean)、[RankLoss](../replay/sphere/RankLoss.lean)。

若 A 的开阈值为 x、B 的为 y，$x<y<1$，则 B 不满足 $L_B(y)$。取中间的 d，A 的计数除以 $N^{1-y}$ 趋于无穷。若 $A\setminus B$ 有限，A 的计数只比 B 至多多一个常数，B 必通过 y，矛盾。[CompareGrowth](../replay/sphere/CompareGrowth.lean)。这条推理未证明反向差集有限或无限，也未声称这几类集合在其他用途上有类似次序。

## 4　与原始证明值的接合

[PairedB](../replay/sphere/PairedB.lean)中的五个声明分工如下。

| 名称 | 判定 |
|---|---|
| `read_answer` | 从固定的 `Erdos12.target_theorem_0` 经量词转换取得给定 c 的存在命题 |
| `joint` | 用任一合格文字对象或项目按附件重建的对象作存在引入，均与上项证明值定义相等 |
| `separates` | 对任一符合条件的文字对象与双边素数附件式对象，必有一方支持更多幂次下界 |
| `bracketed` | 同一组素数及最小非负代表元，构成两种合法、与附件比较方向相反的文字对象 |
| `no_rank` | 不存在从上述存在证明值到 `Prop` 的普通函数，能对每个引入项准确判断其见证是否胜过指定的 U |

`no_rank` 使用的是 Lean 的证明无关性。它没有排除检查原始语法、查看 m、直接追问某个全称估计或传递带有数据的结构。它期望评审时说明这类额外渠道是否存在，以及实际用到哪一条。无法知道未记录的原始搜索过程具体选中了谁，也不需要假定这个过程必定用过两个极端 m 中的任何一个。

## 5　两道整数复核题

取 $c=1/2$。则 $a=7$，F 用 8192 个数字，G 用 268435456 个数字。表中无需枚举字母表或区块。

| 后续要问的 d | F | U | G |
|---|---|---|---|
| $1/2$ | 是 | 是 | 是 |
| $1/14$ | 否 | 否 | 是 |
| $16385/229376$ | 否 | 是 | 是 |

最后一行的 d 只比 $1/14$ 多 $1/229376$。F 失败等价于 $8192^{229376}\le16385^{212991}$。令 $t=16384$，则 $212991=13t-1$，且 $8192^{229376}=t^{13t}$。足证 $(1+1/t)^{13t-1}>t$。因 $(1+1/t)^{t/2}\ge3/2$，$13t-1>12t$，而 $9^{12}=282429536481>274877906944=t\,4^{12}$，所需严格不等式成立。另见 [精确整数检查](../verification/sphere_example.py)。这道复核题的意义在于，读者可以不接受近似小数，仍能给出区分表中各列的操作性反例。

