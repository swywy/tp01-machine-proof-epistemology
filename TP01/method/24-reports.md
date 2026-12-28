---
id: TP01-T24
type: theorem-with-proof
subject: "逐项可答与一次交接的差别"
depends_on: [TP01-T17, TP01-T18, TP01-T23]
status: "Lean 4.27，主定理 size、uniform_iff、no_directory、closure_gap"
keywords: [局部可解码性, 信息最小性, 支配数, 逐点稳定, 知识传递]
---

# 交接后才选问题，是否仍有一份最少的说明

在 [T23](23-endpoint.md) 的有歧义对象类 $\mathcal C$ 内，交接者先给资料 G，接收者再问任意一个实数 p 的问题 $H_A(p)$。T、已知前缀、P 与允许集 U 均已固定。H 问的是计数除以 $\sqrt n$ 以后，是否从某处起一直不小于 p。这里研究**最坏情况下的保证**，没有给各问题分配先验概率。

## 1　三个量词次序

资料 G 是从 $\mathcal C$ 到任意标签空间的函数。给定标签时能精确区分所有标签值。约定 $A\sim_m B$ 表示 $0,\ldots,m-1$ 的成员答案相同，$A\equiv^G_m B$ 表示再加上 $G(A)=G(B)$。任意有限次核对的成员位置都包含在某个有限前缀内，故允许前缀不限制此处的能力。

| 承诺 | 准确条件 |
|---|---|
| 逐项可答 | $\forall p\,\forall A\,\exists m\,\forall B,\ A\equiv^G_m B\Rightarrow(H_A(p)\leftrightarrow H_B(p))$ |
| 每问有固定补查范围 | $\forall p\,\exists m\,\forall A,B,\ A\equiv^G_m B\Rightarrow(H_A(p)\leftrightarrow H_B(p))$ |
| 同次补查可交付全体 | $\forall A\,\exists m\,\forall B,\ A\equiv^G_m B\Rightarrow\forall p\,(H_A(p)\leftrightarrow H_B(p))$ |

后两者各自推出第一项。不要仅靠交换量词推出其他蕴含。写 $G\rightsquigarrow J$，表示 $\forall A\,\exists m\,\forall B,\ A\equiv^G_m B\Rightarrow J(A)=J(B)$。这是相对于有限成员查阅的局部解码关系。沿两次解码取两个前缀长度的最大值，得到传递性。

证据足够的判准是输入在自己的局部范围内被唯一确定到所需结论。没有要求收件人能有效找出 m。读者若要求有限算法，下面的否定结果仍限制此类算法，肯定结果的实现性则须另证。

## 2　何时有最少摘要

记 $\sigma(A)=(E(A),v(A),H_A(v(A)))$。由 T23，第三项恰好等价于 $G\rightsquigarrow\sigma$。且 $\sigma$ 自身满足第三项。故按这个可解码关系，$\sigma$ 代表一份最少的信息。这个最少性允许可互解的不同表示。见 [LocalReport](../replay/edge/LocalReport.lean) 的 `uniform_iff`。

**若只需逐项可答，所用标签的实际值域仍恰有连续统那么多元素。** 但这么多标签本身并不充分。例如给出 E、v 和全部有理下界的答案，在这类对象上已经达到连续统规模。它不能保证任一遗漏的无理临界下界。另有 $\sigma$ 这样的充分标签，值域同样大。

### 证明及稍强的版本

允许预设可数个任意内容的证书 $J_0,J_1,\ldots$，每个都是关于实际对象的真假谓词。证书库必须在选 p 以前固定。对每个 $p>1$ 甚至可以只要求为一种答复提供证书，正或反由 $z(p)$ 指定。只要对象在该阈值的答复等于 $z(p)$，就要有一份它满足的证书，使每个同标签且满足该证书的对象也给出 $z(p)$。证书可按 p 和对象另选。

对每个 $p>1$，T23 提供 $A_p$，它的 v 正好是 p，E 为假，端点答复是 $z(p)$。记所取证书号为 $i_p$。则
$$
p\longmapsto (G(A_p),i_p,z(p))
$$
单射。若 $p<q$ 而三项全同，$A_q$ 在 p 必须答真，$A_p$ 在 q 必须答假。共同证书却迫使这两个答复同为那个指定的符号，矛盾。可数证书号乘以两个符号不可能将严格小于连续统的标签值域扩大到连续统。另一方面，$\mathcal C$ 是自然数子集组成的类，至多有连续统个对象。

有限成员记录可以写成“长度 m 和前 m 个位置中的正答位置表”，可能性可数，故逐项可答满足上述证书要求。见 [Certificates](../replay/edge/Certificates.lean) 的 `encode`、`cardinal` 与 [LocalReport](../replay/edge/LocalReport.lean) 的 `cert_each`、`size`。

**限制。** 这说明有限字符串在这种无界、精确、覆盖所有实数输入的模型中不够。若允许以 p 为参数在交接之后动态增设谓词，例如把 $H_A(p)$ 自身作为可调用服务，证书库的前提已经变了。若只研究有限描述的对象，单射建立所需的整族对象不一定存在。关于有限代码另见 [T20](20-effective.md)。这里也没有关于 Shannon 熵、Kolmogorov 复杂度或存储字节数的结论。

## 3　逐项可答时，没有最少摘要

> **定理 T24。** 任给一列逐项可答的候选资料 $G_0,G_1,\ldots$，都存在另一份资料 J，对每个问题甚至有一个**不随对象变化**的有限补查范围，却满足对每个 i 都有 $J\not\rightsquigarrow G_i$。所以第一种和第二种承诺下均没有一份最少资料，也不能用一张可数候选表保证每份合格资料总能局部还原其中一项。

此处“没有最少”说的是没有一份能从每份合格资料恢复的合格资料。它不排除存在某些无法再减弱的极小元素。也没有否定面向有限题目的固定表格可能很好用。

### 证明第一步　把不同的计数增长安排到同一记录内

取 T18 中的闭临界且满足 E 的 A。任取增长要求 $s:\mathbb N\to\mathbb N$。由 T17 对每个 k 可另取 $B_k\in\mathcal C$，使
$$
A\sim_{k+s(k)} B_k,\qquad v(B_k)=k+1 .
$$
因而 $E(B_k)$ 为假。每个固定 p 的答案在充分大的 k 上与 A 一样都为真。但 $B_k$ 对 $p=k+2$ 答假，A 答真。见 [Sequence](../replay/edge/Sequence.lean)。

### 证明第二步　合并一条收敛列

资料 $J_s$ 对 $A,B_0,B_1,\ldots$ 一律给同一个特殊标签。对其他对象给带另一个标识的 $\sigma$。固定 p，在特殊标签内反答的至多有限多个，且都为 $B_k$。每一个 $B_k$ 在这条列和极限 A 之内都可由有限前缀单独识别。先取前缀将它与 A 区分，这一步也排除了全部充分晚的项。再逐一将它与剩下有限项中不同的对象区分。将对所有反答者用到的有限前缀取最大长度，即得这个 p 的统一补查范围。其他标签直接读 $\sigma$。因此 $J_s$ 满足第二项。

但它在 A 处不能一次恢复 $\sigma$，因为任何前缀后仍有很晚的 $B_k$ 与 A 同标签、同前缀、不同 E。详见 [QueryReport](../replay/edge/QueryReport.lean) 的 `works`、`cannot_decode`。

### 证明第三步　同时对付任意可数清单

在 A 处，候选 $G_i$ 对问题 $k+2$ 只需要某个前缀长度 $r_i(k)$。如果 $J_s\rightsquigarrow G_i$，在 A 处存在一个足以解码的固定长度 M。对 $k\ge M$，必有 $G_i(A)=G_i(B_k)$。但两个对象对 $k+2$ 的答案相反，故
$$
r_i(k)>k+s(k)\ge s(k).
$$
这样，任何能够覆盖所有 $J_s$ 的候选族，其长度函数必构成一个按最终支配关系的支配族。若候选可数，将 k 拆为一对自然数 $(i,j)$，取 $s(k)=r_i(k)$。每行 i 都会在无界多个 k 上取等号，矛盾。参见 [Directory](../replay/edge/Directory.lean) 的 `rate_lower`、`rate_exists`、`no_directory` 和 `no_least`。

更一般地，任何这种候选族的指标集至少与经典支配数 $\mathfrak d$ 一样大。这里把 $\mathfrak d$ 定义成 $\mathbb N^\mathbb N$ 对最终不超过关系的最小支配族大小。逐项加一使“最终大于等于”和“最终严格大于”两种定义的最小大小相同。Lean 证明到支配族的存在和可数对角反证。这句基数表述是由定义读出的推论，未证明下界可达，也没使用连续统假设。

## 4　每个问题随时可答，还缺哪一步

本类内 $L(1/2)$ 成立，因此 $\Psi\iff\neg E$。又有
$$
\Psi(A)\iff \exists k\in\mathbb N,\ \neg H_A(k).
$$
右式中的 $\neg H_A(k)$ 随 k 单调。逐项可答的交接者可以分别回答这些问题。按 k 增大读出否定答案的真假，逐点稳定极限就是 $\Psi$。若已经能局部解出 E，高度是 0。否则恰为 1。上述 $J_s$ 确实需要 1 层。见 [Closure](../replay/edge/Closure.lean) 的 `dichotomy`、`closure_gap`。

这并未发现经典逻辑的全称实例化或演绎闭包有错。反例中的接收者拥有一种对每个已选问题各自补查的能力。从“每一次都能取得其答案”跨到“现在已经持有全部答案的合取或其否定”，增加了一个无限汇总步骤。对论证可靠性的审查应检查这一转换由谁完成、读者是否获准直接引用所得汇总命题。

## 5　公开实例与归属

[Edge12](../replay/targets/Edge12.leaninc) 的 `TP01.Replay.after12` 把 T23 和 T24 接到 [#12](../cases/12.md) 的公开算术引理和本项目的统一尺度。它给出同一 U、同一 A、每个前缀长度都适用的实例。数学上给出了另一族相容对象，未声称公开文件作者的原对象就是任意一个 $B_k$，也没把 T23、T24 归给原作者。复核入口是 [edge_check.py](../replay/edge_check.py)，机器收据见 [edge.json](../evidence/edge.json)。
