---
id: TP01-T22
type: theorem-with-proof
subject: "大项能否相同，计数端点能否替换"
depends_on: [TP01-T14, TP01-T15, TP01-T17]
status: "Lean 4.27，公开接合 TP01.Replay.allowed12 与 conventions12"
keywords: [原题读法, 严格不等式, 同一对象, 技术中介, 计数]
---

# 两个看似相近的约定，替换后果不同

在 #12 的历史材料里要分清两处选择。第一处是能不能用两个相等的大项。第二处是计数上端取严格不等还是包含端点。以下分别检验它们对某特定用途的影响。

## 1　决不把原题的两种量词混成一句

对正整数的无限集，写
$$
P:\ a<b,\ a<d,\ a\mid b+d\ \Longrightarrow b=d,\qquad
P^+:\ a<b,\ a<d\ \Longrightarrow a\nmid b+d
$$
且变量均在集合内。$P^+$ 额外禁止 $a<b,\ a\mid 2b$。1975 年材料中的 $i<j<k$ 对严格递增序列排除了两个相等的大项，支持 P。在未写明互异的转述中，允许两个大项相同是一个值得检验的更严格约束。没有据此把 $P^+$ 归为原作者的唯一意思。历史出处和 1970 年文本见 [个案核对](../cases/12.md)。

令 $f_A(X)=|\{a\in A:1\le a<X\}|$。两种可能的幂次猜想分别是
$$
\exists c>0\,\forall A\,\exists^\infty X,\quad f_A(X)<X^{1-c},
\qquad
\forall A\,\exists c>0\,\exists^\infty X,\quad f_A(X)<X^{1-c}.
$$
此处对 A 限定合法输入。在实数 X 上 $\exists^\infty X$ 的准确含义是**任意远仍出现**。不能用有界区间内有无穷多个实数来满足它。

**对两个整除读法，上面两句都为假。** 直接证据是同一个正整数集合满足 $P^+$ 和 $\Omega$，从而也满足 P，且对每个 $c>0$ 最终有 $f_A(X)\ge X^{1-c}$。这还没有说明旧集合本身满足更严格条件。

## 2　哪一种端点替换有证明

对任意集合，以下两个**全体正指数**的条件等价。
$$
\begin{split}
&\forall c>0,\ \forall^\infty n\in\mathbb N,\quad n^{1-c}\le |A\cap[1,n]|,\\
&\forall c>0,\ \forall^\infty X\in\mathbb R,\quad X^{1-c}\le f_A(X).
\end{split}
$$
由下到上可取大整数 X。由上到下，给定 c 后令 $d=\min(c,1)$，用更紧的 $d/2$ 下界，再用 $\lceil X\rceil-1$ 与 X 的差不超过 1。被留出的正幂余量可吸收换端点的损失。见 [Endpoints](../replay/readings/Endpoints.lean) 的 `equivalent`。这一步确实利用了另一个指数。对某个固定 c 的逐点声明或某个固定起点的尾部判断，不能从本等价直接推出可替换性。

## 3　一族有实际成员的构造

令 $p_j$ 是不超过 $2^{j+2}$ 的最大素数，所以 $j\ge1$ 时 $p_j>4$。对每个 $i\ge0$，写 $k=2i+4$、$M_i=2^{k^3}$。

1. 在 $[10M_i,14M_i]$ 取一个完整余类段 $D_i$，模 $p_{2i+1}$ 余 0，模之前各 $p_j$ 余 1，模长为截至 $2i+1$ 的素数乘积。
2. 在 $[20M_i,22M_i]$ 取 $x_i$，模 $p_{2i+2}$ 余 0，模较早各素数余 1。令 $\ell_i$ 为截至 $2i+2$ 的素数乘积。中国剩余定理和 $\ell_i\le M_i$ 保证可选。
3. 给任意二值列 h，取 $y_i=x_i+\ell_i$ 若 $h_i=0$，取 $y_i=2x_i$ 若 $h_i=1$。把全部 $D_i$、$x_i$ 和 $y_i$ 合并，记为 $A_h$。具体 Lean 对象为 `TP01.Reading.Layout.assembly`。实例存在由 `TP01.Replay.realize12` 证明。

**增长。** $|D_i|\ge2^{k^3-k^2}$，其平方至少为 $44M_i$。对任意固定 $0<c\le1$，$kc\ge32$ 时有
$$
((k+2)^3+4)(1-c)\le k^3-k^2.
$$
所以在本密段结束和下一密段结束之间，已完成的 $D_i$ 足以支持整段所需的幂次。较大的 c 更容易。详见 [Steps](../replay/readings/Steps.lean) 和 [Realize](../replay/readings/Realize.lean)。

**整除。** 若最小项所在的段与后项不同，对应素数整除最小项。在同一段的后项余 0，来自更晚段的项余 1 或 2。因此一旦有更晚段的项，两大项之和的余数在 1 到 4 之间，不能被该素数整除。若全在密段内，和与最小项的比值严格在 2 和 3 之间。若在同一对孤立项内，两大项只能同为 $y_i$。此时 $x_i\mid2y_i$ 恰好发生在 $h_i=1$。由此
$$
P(A_h)\ \text{恒成立},\qquad P^+(A_h)\iff\forall i,\ h_i=0 .
$$
而且 $2x_i$ 的成员身份可读出 $h_i$。不同二值列给出不同集合。见 [Congruences](../replay/readings/Congruences.lean)、[Repeat](../replay/readings/Repeat.lean) 与 [ReadingClass](../replay/readings/ReadingClass.lean)。

## 4　为什么全体幂次与尾部读数仍认不出严格性

每个对象都有 $\Omega$ 和 $\Phi$，都有 E，实数型下极限均为 0。更强的是，全部对象有相同的完整表 T。连所有实数起点 s、实数 c 和所有满足下式的取整规则 $\rho$ 的判断都相同。
$$
\rho(X)\le X\le\rho(X)+1\quad(X\ge0),\qquad
\forall X\ge0,\ X\ge s\Rightarrow X^{1-c}\le a_h(\rho(X)).
$$
这里 $\rho:\mathbb R\to\mathbb N$，既允许向下取整，也允许 $\lceil X\rceil-1$ 截在 0，后者对应严格上端点。没有要求 $\rho$ 连续或单调。

**证明。** 若两种输入在 $n=\rho(X)$ 有不同计数，必有 $x_i\le n<44M_i$。设较小的计数为 a，之前的密段使 $a^2\ge n+1\ge X$。下一密段远在 $4(n+1)$ 之后，到那里两个计数均不超过 $a+1$。若在 X 处较小的计数不达标，必有 $1-c>1/2$。否则 $X^{1-c}\le\sqrt X\le a$。于是
$$
(4X)^{1-c}\ge2X^{1-c}>2a\ge a+1.
$$
故在 $4X$ 处较大输入也无法继续达标。任何包含 X 的整条尾部也包含 $4X$，不可能一方满足全称判断而另一方失败。交换两方得出同答。参见 [Plateau](../replay/readings/Plateau.lean)、[Hidden](../replay/readings/Hidden.lean) 和 [Rounding](../replay/readings/Rounding.lean)。

**请区分记录粒度。** 两个对象逐点的计数本来就不同。上段定理要求记录的是整个尾部能否一直达标。若公开的是原始计数，逐项作差就能还原全部正整数的成员身份。

## 5　两种不同的可交付结论

**问给定对象能否照用。** 取 $h\equiv0$，令 $A_0$ 为上述严格合法集合。任意指定已知前缀长度 n，都能在其后打开一个信号，得到同表、同实数取整尾部记录、同前缀的反例。因此仅靠这些材料和有限成员查阅无法在该类中保证判定 $P^+$。一层稳定极限足够，因为在已知 P 的前提下，只要依次排查 $a<b\le m$ 且 $a\mid2b$ 的实例，发现一个就永远否决。见 [OneTest](../replay/readings/OneTest.lean) 与 `Layout.class_cost`。

**问存在性结论能否传给更严格读法。** $A_0$ 已同时处理两种幂次量词次序。再给任意 $d>0$，用 T14 的筛选法可选真子集 B，保持 $P^+$ 和正整数条件，使 $v(B)=d$。B 不能等于 $A_0$，后者 v 是 0。见 [Consequences](../replay/readings/Consequences.lean) 和 [Reading12](../replay/targets/Reading12.leaninc) 的 `allowed12`、`conventions12`。因此即使不同约定下可以给出同一个存在性答复，尚须检查打算复用的是哪一个集合、哪一个性质。
