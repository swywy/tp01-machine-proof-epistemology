---
id: TP01-C741-B
type: evidence-audit-and-theorem
subject: "原文、公式、作证的对象与分支说明分别对上了吗"
evidence: [原文页图, PDF嵌入链接, 版本化证明文件, 本轮整数推导]
status: "两份已知构造归原作者。分界条件和负面对照为本轮推导。整数部分由 Lean 复核"
related: [TP01-C741, TP01-C741-X, TP01-T1]
---

# 能支持结论的证据，未必能说明原证明怎样运作

## 1　同一题面里的第二问

[Erdős 1994，第 263 页 §1.5](https://pea.lib.pte.hu/server/api/core/bitstreams/1976b9df-4842-4a0e-b726-fb8c3ebc599d/content#page=117)在正密度问题后还问，是否有二阶加法基，使任意二分中两色自和无法同时有界间隙。用 $H(Y)$ 表示 $∃p∀n,\ Y∩[n,n+p]≠∅$。第一问以“是否总能分”发问，第二问以“是否有不能这样分的集合”发问，外层方向相反。

本文严格区分以下证据所能担保的内容。

| 来源 | 可直接读出的事实 | 对重建文字论证的作用 |
|---|---|---|
| [Tsoukalas 等，arXiv v2，第 37–38 页](https://arxiv.org/pdf/2605.22763v2#page=37) | 以 $100^k$ 为尺度，区间内只保留一个特殊数，分两种方法表示 n | 指明主要构造，对分界只给非正式说明 |
| 第 38 页嵌入链接在 [APN 固定提交的对应目标](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_12.parts.ii.lean#L762-L771) | 题号为 12(ii)，量化的是一个实数指数与集合计数 | 无法据此复原 741(ii) |
| [APN 同提交名为 741(ii) 的文件](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_741.parts.ii.lean#L625-L645) | 结论对应加法基与有界间隙，使用选择得到的 cassels_set | 其[有限状态延伸](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_741.parts.ii.lean#L211-L235)可以证明存在命题。不能仅凭名字读出 $100^k$ 构造的分界 |
| [mo271 提交的第 1465–1526 行](https://github.com/mo271/formal-conjectures/blob/486bc8afae062b6711cd16d3466d651ee2880a52/FormalConjectures/ErdosProblems/741.lean#L1465-L1526)与[第 1588–1612 行](https://github.com/mo271/formal-conjectures/blob/486bc8afae062b6711cd16d3466d651ee2880a52/FormalConjectures/ErdosProblems/741.lean#L1588-L1612) | 明列尺度、区间、特殊数、分界，并控制上一段右端 | 可以重建这一分支计算。文件出现某个选择，仍未证明论文作者写作时采用了它 |

错链已有 [Erdős Problems AI 的逐项记录](https://erdosproblems.ai/wiki/library/additive_combinatorics/tsoukalas_2026_advancing_mathematics_research_ai_driven_formal_proof_search/erdos_741_ii)。本轮按 v2 的 PDF 注释对象独立提取链接，将可变的 main 路径分别映射到指定提交。这里不由错链推出数学结论错误、作者行为不当或期刊版也有同样问题。

## 2　把“上半段”当作精确中点，会发生什么？

**材料中的构造。** 从 $k=1$ 起令 $P=100^k$，删去闭整数区间
$$
 [a_k,b_k]=[11P/2,11P+k]
$$
内除 $x_k=10P$ 外的全部元素。称余下集合为 Z。区间外用 $0+n$，区间内考虑

- H 法，用 $\lfloor n/2\rfloor+\lceil n/2\rceil$。
- X 法，用 $x_k+(n-x_k)$。

**本轮反驳。** 第一个区间是 $[550,1101]$，900 在中点以上。若从中点起改用 X 法，900 需要写成 1000 加一个负数。H 法给出 $450+450$，两项都在 Z 内。[ZoneRatio.lean 的 centered_counterexample](../verification/ZoneRatio.lean)核查了这四项事实。这里检验的是“按中点分”的一种精确化。自然语言中的“两段”也可以只表示先后，没有证据认定作者意在规定中点。

还要防止另一种失误。余项小于当前区间的左端，仍可能落在更早的删除区间里。例如 $k=2$ 时，$n=101101$ 的 X 法留下 1101，恰好是第一个区间被删的右端。

## 3　所有单调分界的精确范围

设 $p_1=0$，且 $k≥2$ 时 $p_k=b_{k-1}+1$。定义 $l_k=x_k+p_k-1$ 与 $h_k=2a_k-1$。令 G 为任意向下封闭的整数条件，意思是 G 对 y 成立且 $n≤y$ 则对 n 成立。G 成立时走 H 法，其余走 X 法。

> **分界定理。** 在整段 $[a_k,b_k]$ 上两种分支均按规则给出合法表示，当且仅当 $G(l_k)$ 成立且 $G(h_k)$ 不成立。特别地，取 $G(n)$ 为 $n<C_k$，精确条件为
> $$
> x_k+p_k≤C_k≤2a_k-1 .
> $$

**必要性。** 第一阶段在 $l_1=999$ 使用 X 法会用到负数。以后每个 $l_k$ 留下 $b_{k-1}$，它不在 Z 内。另一方面，在 $h_k$ 使用 H 法，较大的一半就是 $a_k$，也不在 Z 内。两个检验点都确实在当前区间内。

**充分性。** 单调性保证送往 H 法的数都小于 $h_k$，送往 X 法的数都大于 $l_k$。前者的两个加数、后者减去 $x_k$ 的余项，都在 $[p_k,a_k)$。这个区间完全避开早先和当前的删除区间。特殊数 $x_k$ 本身在 Z 内。详见 [Zone.lean](../verification/Zone.lean) 的 exact_rule、exact_cut、recorded_cut、midpoint_fails 和 basis。

**统一比例。** 若采用 $n<\alpha P$ 时走 H 法，取有理数 $\alpha=q/(100p)$，$p,q$ 非负整数且 $p>0$，上述各阶段同时成立恰好要求
$$
\boxed{\quad 10.1101<\alpha≤10.99 \quad}.
$$
最低的可行边界由第 2 阶段的失败点 $101101/10000$ 决定，不包含该值。第 1 阶段 $1099/100$ 给出可包含的最高边界。对 $k≥2$，$l_k/P=10.11+(k-1)/100^k$，后项从 $k=2$ 起递减。$h_k/P=11-1/100^k$ 递增。单独核对第一阶段的下界即可。Lean 在 [ZoneRatio.lean](../verification/ZoneRatio.lean) 把它写作 $101101p<100q$ 且 $q≤1099p$，无浮点近似。mo271 的 10.5 确实可行，10.6 也可行。

**余下的间隙论证。** 在 $[11P,11P+k]$ 中任一和的较大加数必属于被挖空的区间，所以只能是 $x_k$。若两色自和都有间隙上界，取 k 同时超过两个上界，两色都会被迫含 $x_k$，与不交矛盾。这个论证甚至适用于任意两个不交子集。

## 4　另一种从原题到题库的迁移

[Alexeev、Putterman、Sawhney、Sellke 和 Valiant 的预印本 v2，第 4–5 页](https://arxiv.org/pdf/2603.29961v2#page=4)中，第 3.1 定理的集合为
$$
B=[2,3]∪\bigcup_{j≥0}
\left(\{4Q\}∪[5Q,6Q-1]∪[10Q-1,15Q]\right),\quad Q=5^j .
$$
第 3.2 引理保证 $B+B$ 覆盖 4 起的所有整数。若题库要求 $A∪\{0\}$ 的二重和覆盖所有自然数，照搬 $A=B$ 仍漏 1。这里需要说明采用了哪一种加法基定义。下文给出传递存在命题的桥梁。对于模型的生成贡献，只能按[原作者的报告](https://arxiv.org/abs/2603.29961v2)归属，未核查私有运行记录。

**有限增补引理。** 设 X 与 T 是自然数集，X 中超过 N 的元素都在 T 内。若 $X+X$ 的间隙有上界，则 $T+T$ 的间隙也有上界。

证明。设 $H(X+X)$ 的见证为 p。先从 $2N+1$ 以后的一个和取出一个大于 N 的加数 e，故 $e∈T$。给定 n，从 $[n+2N+1,n+2N+1+p]$ 取一个 $X+X$ 中的和。至少一项大于 N。若另一项也大于 N，原和可用。否则把小项换成 e。所得和仍至少为 n，且至多为 $n+2N+1+p+e$。证毕。

把 $[0,4]$ 添到 B，得到 $B^+$。所有自然数现可表示。若 $B^+$ 有两个不交子集自和都具有有界间隙，各自与 B 相交后，由引理仍如此，原障碍便被推翻。原文以分割表述，两个不交子集若未穷尽 B，剩余元素可任意分配，已有的有界间隙不会丢失。故“充分大”“先并入 0”“完全覆盖”这三个版本的**存在性**判断可以互传。严格的集合相等与原文件是否使用该见证并不随之得到。

[FiniteTransfer.lean](../verification/FiniteTransfer.lean) 的 eventual_iff、zero_iff、two_examples 分别检查这三点。[Bases.lean](../verification/Bases.lean) 另按原文区间重写 B 的覆盖及间隙证明，单独检查 excludes_one。

## 5　为什么已有的两份具体见证都不够？

若 X 本身下密度严格正，按 X 元素在递增序列中的秩交替染色。任一前缀内，两色数目相差至多 1。保留 $x+x$ 即知两色的自和都具有正下密度。这一推导依赖允许重复加数。

若某集合包含每段 $[ag^j,(a+1)g^j)$，$g≥2$ 为整数，则对所有足够大的 n，选 $(a+1)g^j≤n<(a+1)g^{j+1}$，可得 $c(n)≥g^j>n/((a+1)g)$。Z 包含这些段，取 $a=1,g=100$。B 和 $B^+$ 也包含这些段，取 $a=g=5$。[Rank.lean](../verification/Rank.lean) 与 [Bases.lean](../verification/Bases.lean) 逐步核验了这一负面对照。

| 固定对象 | 自和覆盖全部自然数 | 排除两色自和同时有界间隙 | 排除两色自和同时有正下密度 |
|---|---|---|---|
| Z | 是 | 是 | 否 |
| $B^+$ | 是 | 是 | 否 |
| [本轮 X 的 A](741-exact.md) | 是 | 是 | 是 |

第一列与第二列相同，第三列有异。对 APN 文件中由选择取得的 cassels_set，本文没有从它的目标类型猜测其下密度。

## 6　认识论结论

这里存在四种可分别追问的服务。读者要一个可依赖的答复、一个可用的见证、对某个既有证明的重建，或对作者实际发现过程的描述。即使答案一致，后面三种要求的证据可以逐项分离。取 10.6 的重建可以验证一条有效推理，却不能据此把 10.6 写成 mo271 文件的分支。见证 $B^+$ 可以原样满足强覆盖规范，但把原文中的 B 说成已经含有 1 会误导复核者。对这些区别，逐项核查比只问“模型可解释吗”提供了更明确的反驳条件。
