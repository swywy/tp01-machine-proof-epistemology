---
id: TP01-T31
type: theorem-with-proof
subject: "在第 26 题原对象上证明自然密度存在，分离零位移"
depends_on: [TP01-T9, TP01-T11]
status: "Lean 4.27.0，重新编译 APN 源码后导入原序列"
keywords: [题面匹配, 上密度, 下密度, 自然密度, 证据强度, 位移]
---

# 末条定理没有写，文件内部是否足以证明

在[第 26 题](../cases/26.md)里，原作者给的对象是 `Erdos26.seqA`。我们能否在它上面谈**通常意义的自然密度**？下列结果给出肯定回答。还可构造只相差一项的两列，揭示题目若把零位移也包括在内，重用**答案**和重用**对象**的条件不同。

## 1　声明与记号

对正整数严格递增序列 A，令 $M_k(A)=\{t(A_i+k):i,t\in\mathbb N\}$，k 是非负整数。定义 $\rho_S(n)=|S\cap[0,n)|/n$，$n>0$。若它收敛，记 $d(S)$ 为通常自然密度。称倒数和发散的这类序列合法。以下用 U 指附件对象。原定义及行号见[五月代码](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_26.variants.tenenbaum.lean#L199-L211)。

> **T31a。** 对每个 $k\ge0$，$d(M_k(U))$ 存在且不超过 $19/90$。对 $k=0$ 可用 $1/9$。对每个前 i 块已覆盖的位移 $k\le K_i$，只用这 i 块计算一个有理数 $D_{k,i}$，可得
> $$
> D_{k,i}\le d(M_k(U))\le D_{k,i}+\frac{1}{9\cdot10^i}.
> $$

“只用这 i 块”需要知道各块的具体值。源文件在第 295–303 行用 `Classical.choose` 形成非计算性定义。这个误差界没有给出自动算出实际块成员的程序。若提供了块成员，一种直接方法要枚举一个非常大的周期，未声称计算高效。

## 2　从有限计数得到收敛

原件第 199 行定义每步的条件 `ValidStep`。第 j 块 $A_j$ 从 $j=1$ 计，至此前共有 $S_j$ 项，约束 $K_j\ge10^{j+1} S_j$、$K_{j-1}<K_j$，取 $K_0=S_0=0$。对 $k\le K_{j-1}$，存在素数 $p>10^j$ 整除本块所有 $x+k$。此素数可以依 k 和 j 改变。第 305 行 `step_valid` 正是把约束用于指定对象的入口。

以 $T_{k,i}$ 表示前 i 块平移后产生的全部倍数，取周期
$$
P_{k,i}=\prod_{j=1}^i\prod_{x\in A_j}(x+k),\qquad
D_{k,i}=\rho_{T_{k,i}}(P_{k,i}).
$$
所有 $x>10$，由 $k=0$ 的整除条件和原件正性即知。由 $d\mid P$ 时 $d\mid n\iff d\mid n+P$，前段倍数集有周期 P。用完整周期分割 $[0,n)$，计数与 $nD_{k,i}$ 的误差至多 P。见 [PeriodRate](../replay/shifts/PeriodRate.lean)、[ShiftedBlocks](../replay/shifts/ShiftedBlocks.lean)。

当 $k\le K_i$，任意晚块 $j>i$ 的倍数在 $[1,n]$ 里至多有 $n/10^j$ 项。这里直接用原件第 640 行 `card_future_blocks_bound`。原件第 726 行 `filter_Union_ge_le_sum` 给出按 n 截断无限并所需的有限上界。求和得到
$$
0\le |M_k(U)\cap[0,n)|-|T_{k,i}\cap[0,n)|\le
n/(9\cdot10^i)+1.
$$
右端的 1 吸收端点变化。因前段周期比值收敛，整个集合的下极限至少为 $D_{k,i}$，上极限至多为 $D_{k,i}+1/(9\cdot10^i)$。原件给 $K_i$ 严格递增，故 $K_i\ge i$。对每个固定 k 取任意大的 i 即可收敛。一般形式见 [ByPeriods](../replay/shifts/ByPeriods.lean)、[PrefixError](../replay/shifts/PrefixError.lean)。[ShiftRate](../replay/shifts/ShiftRate.lean) 的 `interval`、`natural`、`extremes` 将其落实为收据里同一组对象的有限误差、`HasDensity` 和两种密度相等。

## 3　把统一上界缩小

$k>0$ 时取 $K_j<k\le K_{j+1}$。

| 区段 | $[1,n]$ 内的倍数个数上界 | 理由 |
|---|---:|---|
| 1 至 j | $n S_j/k$ | 一项贡献不超过 $n/(x+k)$，再用 $x+k\ge k$ |
| $j+1$ | $n/5$ | 本块原倒数和至多 $1/5$ |
| $j+2$ 起 | $n/(9\cdot10^{j+1})$ | 上节余项估计，尚未换端点 |

若 $j=0$，首项为 0，末项为 $n/90$。若 $j\ge1$，首项至多 $n/10^{j+1}$，与末项之和至多 $n/(9\cdot10^j)\le n/90$。因此全部至多 $19n/90$。$k=0$ 时所有块都用余项法，直接得 $n/9$。见 [SmallerCap](../replay/shifts/SmallerCap.lean) 的 `old`、`cost`、`split_mass`、`cap`、`strong`。同一解法先前只在总和处替换了原数值，给出 $14/45$。本次改变的是对较早区块使用的信息，保留了随 j 衰减的系数。两个收据都有效。未断言最优常数。

## 4　一项改动翻转零位移

对任意集合检验 F 和非负整数 j，
$$
\exists A\text{ 合法}\ \forall k\ge j\,F(M_k(A))
\quad\Longleftrightarrow\quad
\exists A\text{ 合法}\ \forall k\ge0\,F(M_k(A)).
$$
难的方向只需换序列为 $A'_i=A_i+j$，则 $M_k(A')=M_{k+j}(A)$。由 $1/A_i\le(j+1)/(A_i+j)$ 保持发散。见 [ShiftWhen](../replay/shifts/ShiftWhen.lean) 的 `retime`。这条推理允许换对象。

现令 V 在 U 的最前面加一项 1。对每个 $k\ge1$，
$$
M_k(V)=M_k(U)\cup(1+k)\mathbb N,\qquad
\overline d(M_k(V))\le19/90+1/2=32/45<3/4.
$$
对于零位移，$M_0(V)=\mathbb N$。两列合法，均满足“所有正位移上密度小于 $3/4$”。只有 U 仍满足“所有非负位移上密度小于 $3/4$”。两列每个位移的自然密度都存在。对 V 只需把前面的周期扩大 $(1+k)$ 倍，沿用同一余项法。这排除了“所见差别只是上、下极限分开”的解释。

[ShiftPair](../replay/shifts/ShiftPair.lean) 的 `claims` 证明两个存在命题等价，`one_only`、`positive_and_zero` 给成对实证，`hidden` 给出针对 Lean 存在证明值的不可提取性。V 是本研究的压力测试对象，未说它就是印刷证明选取的序列。关于印刷公式与附件原例的直接比较，须另查 [T32](32-literal.md)。

