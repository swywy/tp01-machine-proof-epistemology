---
id: TP01-T26
type: theorem-with-proof
subject: "第 12(i) 题命名集合的精确端点与稳健性"
depends_on: [TP01-T14, TP01-T17, TP01-T22, TP01-T23]
status: "Lean 4.27，原文件全量导入后追加证明"
keywords: [公开见证, 数学复用, 实数下极限, 端点, 计数误差, 证明依赖]
---

# 在原例上算出下极限，并决定端点

[APN 文件记录](../cases/12.md)中的第 12(i) 题最终证明直接给出了一个名称 `Erdos12.MyGoodSet`。因此追问“同一个集合还会怎样”有一个指定对象。原声明要求实数下极限为正。文件第 1214–1224 行用最终下界 $1/3$ 和任意晚位置上的上界 2 完成证明。以下是在同一定义上追加的推导。它们利用公开证明的具体引理，未主张原作者已经宣布这些数值，也没有作发现优先权声明。

## 1　结果

记 $A$ 为上述集合，$a(N)=|A\cap[1,N]|$，$r(N)=a(N)/\sqrt N$。集合只含正整数，且满足 [T22](22-readings.md) 中更强的 $P^+$，即任取 $a,b,d\in A$ 且 $b,d>a$，即便 $b=d$ 也没有 $a\mid b+d$。同时

$$
\liminf r(N)=\tfrac12,\qquad
a(N)-\tfrac12\sqrt N\longrightarrow+\infty .
$$

所以最终满足 $r(N)\ge p$ 的实数 p 恰为 $p\le1/2$。最终满足 $a(N)\ge N^{1-c}$ 的 c 恰为 $c>1/2$。一个端点包含，一个端点排除。两套判断的常数和指数有不同含义。

任意有限增删后，两个判断和实数型下极限都保持。有限增删有可能破坏 $P^+$，不能把这条稳健性扩展到所有性质。以上结论见 [RepeatedA](../replay/specific/RepeatedA.lean) 的 `stronger`、[MarginA](../replay/specific/MarginA.lean) 的 `margin_grows` 与 [ExactA](../replay/specific/ExactA.lean) 的 `robust`、`full`。

## 2　同一原例能否承受更强读法

按原文件第 94–127 行，$q_0=5$，$q_{i+1}>q_i$ 为受限素数，$K_0=729$、$K_{i+1}=P_i=K_iq_i$，$M_i=P_i^8$。第 i 段在 $[M_i,2M_i]$ 内，还满足
$$
n<M_i+D_i P_i,\quad D_i=\lfloor P_{i+1}^4/2\rfloor,\qquad
n\equiv1\pmod {K_i},\quad n\equiv0\pmod {q_i}.
$$

原声明 `my_good_set_is_good` 已排除了不相等的两个加数。检查 $a<b$ 且 $a\mid 2b$。若分属先后两段 i 与 j，$q_i$ 整除 a 却不能整除 $2b$，因为 $b\equiv1\bmod q_i$ 且 $q_i\ge5$。若同段，$2b=ka$ 的 k 只能是 3 或 4，但 a、b 均模 3 余 1，迫使 k 模 3 余 2。故无此情形。这里复用了源文件的模运算与位置引理。这个加强在任意满足 P 的集合上不成立，T22 已给出反例。

## 3　精确增量与剩余项

由 $K_i$ 整除 $M_i$，起点本身不入集合。源文件 `f_val_in_good_set` 和 `f_val_inj` 给出每个 $0\le j<D_i$ 所对应的一个不同成员
$$
M_i+x_i+jP_i,\qquad 0<x_i<P_i.
$$
反向，将 $(M_i,M_{i+1})$ 内的成员按 $\lfloor(n-M_i)/P_i\rfloor$ 编号。编号小于 $D_i$，由源文件的 `g_val_inj` 为单射。于是有精确式与部分计数下界
$$
a(M_{i+1})=a(M_i)+D_i,\qquad
a(N)\ge a(M_i)+t
\quad(0\le t\le D_i,\ M_i+tP_i\le N).
$$
见 [CountA](../replay/specific/CountA.lean) 的 `step` 与 `step_lower`。

从每段至少一个成员得 $a(M_i)\ge i$。固定任意自然数 k，当 $i\ge k+3$ 时，将最后一段单列，得到
$$
2a(M_i)\ge P_i^4+2k+2.
$$
更早各段的成员足以抵消向下取整误差。取 $M_i\le N<M_{i+1}$，令 $t=\lfloor(N-M_i)/P_i\rfloor$。若 $t\le D_i$，用
$$
N<M_i+(t+1)P_i\le(P_i^4+t+1)^2
$$
及部分计数下界，得 $\sqrt N+2k\le 2a(N)$。若 $t>D_i$，这一段已取满，$a(N)\ge a(M_{i+1})$，把上面的估计用于 $i+1$ 即可。形式证明给出的统一起点是 $N\ge M_{k+7}$。这一步比仅证明极限下界更强。

## 4　为什么恰好是 1/2

应用原文件的 `count_upper_bound`，在 $M_{i+1}$ 处有
$$
r(M_{i+1})\le\tfrac12+\frac{2P_i^4}{P_{i+1}^4}
=\tfrac12+\frac{2}{q_{i+1}^4}.
$$
素数列严格递增，右侧趋于 $1/2$。即使一个集合 B 在所有足够大的位置上包含于 A，任意早期的额外成员只会引入常数误差，仍无严格大于 $1/2$ 的最终下界。若反向最终包含，前节任意大的剩余项保证 $1/2$ 本身仍是最终下界。两方向兼有则得到 `robust`。这也证明按 $n<N$ 而非 $n\le N$ 计数产生的至多一次损失不足以改变这个端点。最后一句是上述估计的纸面推论，程序另有 [T22](22-readings.md) 对计数约定的一般分析。

## 5　这对论证有什么约束

[T23](23-endpoint.md) 描述在特定有歧义的记录类中漏问一个 $p>1$ 所产生的缺口。本例的数值为 $1/2$，属于 [T17](17-recovery.md) 已证明可由全表恢复的区间。这里不应援引一般不可恢复性来怀疑它。确实看过原例、得到更细的计数引理，或拥有足够的全表，都会改变有权报告的内容。证据要求随对象和所问谓词变化，这个正例与不可恢复的负例同样重要。
