---
id: TP01-T21
type: theorem-with-proof
subject: "哪些幂次及起点记录足以保留最终正下界"
depends_on: [TP01-T15, TP01-T17, TP01-T18]
status: "Lean 4.27，含必要性、充分性与逐类分层"
keywords: [抽样, 可识别性, 归一化下界, 观测选择, 谱]
---

# 抽取哪些指数，能保留最终正下界

写 $r_A(n)=a(n)/\sqrt n$。$\Phi$ 问是否存在 $q>0$ 使 $r_A(n)\ge q$ 最终成立。$\Psi$ 则问实数型下极限是否为正。两者的区别见 [T14](14-transfer.md)。本节考察记录制作者可以主动选择的一件事，哪些指数要保留每一个可能起点的判断。

## 1　判据

令 $S\subseteq\mathbb R$，向接收人交付
$$
T_S(A)=(L_A(c)\ \text{对所有实数 c},\quad Q_A(c,N)\ \text{对 }c\in S,\ N\in\mathbb N).
$$
$Q_A(c,N)$ 表示对所有 $n\ge N$ 都满足 $n^{1-c}\le a(n)$，$L_A(c)$ 表示某个这样的起点存在。

称 S 满足覆盖条件，若存在 $K,r>0$，使得
$$
0<x\le r\ \Longrightarrow\ \exists c\in S,\quad x\le c-\tfrac12\le Kx.
$$
只关心从临界指数右边靠近时的相对间隔。取 $S=\{1/2+2^{-i}:i\ge0\}$ 可用 $K=2$。换成 $\{1/2+2^{-2^i}:i\ge0\}$ 则失败，尽管两列都趋于 $1/2$。见 [Spacing](../replay/sampling/Spacing.lean)。

> **定理 T21。** 若允许集 U 含有一个满足 P 和 $\Phi$ 的集合，在 U 的全部满足 P 的子集上，$T_S$ 能确定 $\Phi$，当且仅当 S 满足覆盖条件。覆盖时仅给指定的 Q 即已足够。不覆盖时，即使额外允许每个底层判断有限查看任意成员、任意指数的 L 和任意起点的 Q，最低稳定极限高度仍为 2。只允许有限查阅而不给整份 $T_S$ 时，三个查阅级别的最低高度均为 2。

第一项对 U 的要求用于必要性。若 U 根本不含符合 $\Phi$ 的对象，常值否定便足够，不能据此推出覆盖条件。见 [HardQ](../replay/sampling/HardQ.lean)、[Achievable](../replay/sampling/Achievable.lean) 和 [Sampling12](../replay/targets/Sampling12.leaninc)。

## 2　为什么必须看相对间隔

$n\ge1$ 时，幂次标准除以 $\sqrt n$ 等于
$$
\exp(-(c-\tfrac12)\log n).
$$
若 A 有最终正下界 q，取 $a=|\log q|+1$。对充分大的 n，在 $x=a/\log n$ 处应用覆盖条件。所得 c 有两项同时成立。

- 对 $m\ge n$，标准至多为 $e^{-a}\le q$，故 $Q_A(c,n)$ 成立。
- 在 n 本身，标准至少为 $e^{-Ka}$，是与 n 无关的正常数。

因此与 A 同享这些 Q 答案的 B 也有最终正下界。证明对相同记录的两个对象对称。见 [Coverage](../replay/sampling/Coverage.lean) 的 `transmit`。这里允许选用依 n 改变的 c，单独一个固定指数不提供这项保证。

## 3　缺口内的区分为什么会对整份记录隐形

以下给出必要性证明的关键估计。完整证明在 [sampling](../replay/sampling) 中。

**准备。** 从 $V\subseteq U$、$P(V)$、$\Phi(V)$ 出发，任意固定要保留的前缀长度 m。取 $0<a\le1/4$ 以及足够大的 $K_0$，使此后 $v_N=|V\cap[1,N]|\ge2a\sqrt N$ 且 $a\sqrt N\ge m+1$。对最终不超过 $a\sqrt N$ 的非降配额，用 T14 的未来最小余量筛选。取 $K_0$ 足够大后，位置 $N\ge K_0$ 的未来最小值在 $[N,N^3]$ 内达到。理由是 $N^3$ 之后的余量至少为 $aN^{3/2}$，已超过 N 处可能的余量。筛选的计数也在这个区间内某处触及配额。这一估计处理了筛选可能因未来调整而提前改变过去成员的问题。见 [Horizon](../replay/sampling/Horizon.lean)。

**选择时段。** 设 $d_i=1/(i+2)$，$\beta_i=a d_i$。覆盖失败时可以依次选任意晚的整数 $x_i$，各段 $[x_i,x_i^{18}]$ 互不重叠。对于每个所抽指数 c 和每段 i，标准要么在 $[x_i,x_i^{54}]$ 始终至少为 $1/2$，要么在所有 $n\ge x_i$ 时至多为 $\beta_i/2$。取法是令 $\lambda=\log2/108$，在右偏移的集合中选一个空区间 $[h,Mh]$，其中 $M=(|\log(\beta_i/2)|+1)/\lambda$，h 可以任意小。取 $x_i=\lceil e^{\lambda/h}\rceil$，有 $\lambda\le h\log x_i\le2\lambda$。小于 h 的偏移对 $n\le x_i^{54}$ 满足上面的高标准，大于 Mh 的偏移在 $n\ge x_i$ 满足低标准。并要求从 $x_i$ 起，$\beta_i\sqrt n\ge2$ 和 $n^{-d_i}\le\beta_i/2$。见 [Gaps](../replay/sampling/Gaps.lean) 和 [Schedules](../replay/sampling/Schedules.lean)。

**在段内编码信号。** 基础配额 $t(n)=\max(m,\lfloor a\sqrt n\rfloor)$。对每个开启的 i，在 $n\le x_i^{18}$ 的位置，加入另一项可选配额
$$
\max(t(x_i^3),\lfloor\beta_i\sqrt n\rfloor).
$$
取全部可选值的最小值。每一项不减，过期时被移除也不会令最小值降低。配额至少为 m，所以最早的已录成员保留。相对基准筛选，计数若有变化，必须发生在某个开启的 $[x_i,x_i^{18}]$ 内。因为在 $x_i^3$ 前新项没有压低配额，而未来最小值的搜索长度受控。对应段内实际比值至少为 $\beta_i/2$，并在 $[x_i^6,x_i^{18}]$ 的一个接触位置不超过 $\beta_i$。详见 [Quotas](../replay/sampling/Quotas.lean)、[Impact](../replay/sampling/Impact.lean) 与 [ReadingsQ](../replay/sampling/ReadingsQ.lean)。

**所有抽取的 Q 仍相同。** 若该项要求低，段内各对象都能达到标准。若要求高，则在改变发生后 $[x_i^{18},x_i^{54}]$ 内还有一次配额接触，比值至多为 $a\le1/4$。所以一个早到足以看到本段差异的起点，其尾部全称比较会在所有对象上失败。若起点已过本段，差异不再相关。这样对每个起点逐一比较，整份记录不随信号而变。

**所有 L 也相同。** 接触位置使 $L_A(1/2)$ 失败。若 $c>1/2$，取 $d_i\le c-1/2$，在所有充分晚的段内，哪怕信号开启，低标准的预留余量仍保证达标。段外亦然。这个统一的晚期界只依赖 c 和预设时段，不依赖信号。因此每个额外的固定 Q 只需核查有限的早期部分，成员也只依赖有限信号。见 [TracesQ](../replay/sampling/TracesQ.lean) 和 [LocalQ](../replay/sampling/LocalQ.lean)。

若只有有限个信号开启，$\Phi$ 成立。若有无穷个，$\beta_i\to0$，相应接触位置排除任何最终正下界。代入 T15 的提议淘汰信号，便能模拟任意 $\exists i\,\forall j$ 型局部判断。一层不够。两层上界把正有理下界和起点配为一个自然数，再检验全部后续位置。

## 4　若只固定 L 和一段成员事实

固定允许集 U、全部 L 以及 m 个成员答复。称这一范围有分歧，是指其中 $\Psi$ 同时有真例和假例。再把 $T_S$ 全给接收者，保留上节的有限查阅权限。由 [ThreeCases](../replay/sampling/ThreeCases.lean) 的 `trichotomy` 得

| 固定范围 | $\Psi$ 的最低高度 | 解释 |
|---|---:|---|
| 无分歧 | 0 | 范围内常值，空类须另验非空 |
| 有分歧且 $L(1/2)$ 真 | 3 | 其中包含 T18 的同表反例，连全部 Q 也无济于事 |
| 有分歧且 $L(1/2)$ 假，S 覆盖 | 0 | 此时不能趋于正无穷，$\Psi$ 等价于 $\Phi$ |
| 有分歧且 $L(1/2)$ 假，S 不覆盖 | 2 | 上节的构造保留整份 L 和指定前缀 |

两个有分歧的情形分别迫使 L 的真值区间为 $[1/2,\infty)$ 和 $(1/2,\infty)$。前者不能有更小指数，否则正例也会逃逸。后者由正例有正常数下界得出。这个分层不等于对任何特定档案已判定其所属类别。

**认识论意义。** 在第一项任务中，两列无限记录可以数量一样、极限点相同，却只有一列支持所承诺的重用。对第二项任务，取样再密也可能无效。因此“增加记录”不是一个可以脱离所答问题评估的措施。
