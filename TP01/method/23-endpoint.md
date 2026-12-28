---
id: TP01-T23
type: theorem-with-proof
subject: "精确值与临界下界的分离"
depends_on: [TP01-T14, TP01-T15, TP01-T17, TP01-T18]
status: "Lean 4.27，主定理 TP01.Size.Edge.cost"
keywords: [端点, 幂次比较, 稳定极限, 证明复用, 下极限]
---

# 给出精确下极限以后，恰好等于它的下界是否成立

以下继续研究 [T18](18-cells.md) 那些**已经固定了全部幂次比较**的对象类。给定正项计数 $a(n)=|A\cap[1,n]|$、$r_A(n)=a(n)/\sqrt n$。令
$$
H_A(p)\iff \exists N\,\forall n\ge N,\ r_A(n)\ge p,\qquad
v(A)=\liminf_{\mathbb R}r_A(n).
$$
$E(A)$ 代表 $r_A(n)\to+\infty$。这里的 $H_A(v(A))$ 指从某处起始终达到该**弱下界**，并不要求等号出现一次。例子 $1-1/n$ 与 $1+1/n$ 说明一般实序列的极限不能回答这个问题。它们没有满足本案的整数计数、整除、共同前缀和整张幂次表等约束。下文证明这些约束仍不能消除歧义。

## 1　全部下界的合理摘要

令 $\sigma(A)=(E(A),v(A),H_A(v(A)))$。对任意集合，
$$
H_A(p)\iff E(A)\ \lor\ p<v(A)\ \lor\ [p=v(A)\land H_A(v(A))].
$$
理由是当 $E$ 为假时，含 0 的下界集有界，其上确界为 v。任何严格较小的数都在集合中。上确界自身是否在集合中需要单独判断。若 $E$ 为真，所有下界都成立，实数型 v 按所用库的约定为 0。反过来，给出所有 $H_A$ 真值即可确定 E、v 和端点的真值。因此两对象的 $\sigma$ 相同，恰当且仅当它们对每个 H 的答案都相同。见 [Cuts](../replay/edge/Cuts.lean) 的 `criterion`、`sufficient`、`necessary`。

此等价并不声称三项相互独立。例如在下述有歧义类内部，$v=0$ 当且仅当 E 成立。也未断言一张有限纸页能装下任意精确实数。

## 2　即使只漏一项

固定有歧义的 $\mathcal C=\mathcal C(U,T,F,n)$，任取 $S\subseteq\mathbb R$。底层判断知道 E、v、所有 $q\in S$ 的 $H_A(q)$，另可在每个对象上读有限多个成员。允许免费使用这些已知资料的任意函数。

> **定理 T23。** 所问 $H_A(p)$ 在 $\mathcal C$ 上的最低二值稳定极限高度为
> $$
> 0\quad(p\le 1\ \text{或}\ p\in S),\qquad
> 2\quad(p>1\ \text{且}\ p\notin S).
> $$
> 对每一个 $p>1$，类内有一对对象都满足 $\neg E$、$v=p$，在所有 $q\ne p$ 上答案相同，却在 p 处相反。甚至可以在这个固定数值、固定其他答案的范围内连续模拟任意 $\exists i\,\forall j$ 型的局部测试。

核验主体为 [EndpointCost](../replay/edge/EndpointCost.lean) 的 `pair`、`cost` 和 [EndpointFamily](../replay/edge/EndpointFamily.lean) 的 `carry`。若 S 取全部有理数，则任一预先指定的无理 $p>1$ 仍可作为这个缺口。数量稠密和端点可读是两种性质。

**容易的一侧。** 本类有 $L(1/2)$，故 $p\le1$ 一律成立。已给 p 的回答可直接使用。其余情形至多两层，固定 N 后，依次检查 $N,\ldots,N+j$，对 j 取稳定极限。再检查前若干个候选 N 中是否存在一个成功者，给第二层。底层所需成员到比较位置为止。

## 3　怎样只改变端点

取 T18 给出的同类见证 $A$，满足 E 且 $L_A(c)\iff c\ge1/2$。令 $p>1$。按 [T17](17-recovery.md) 构造 $C\subseteq A$，保留至 R 的原前缀，其后用 $\lfloor p\sqrt m\rfloor+1$ 的配额筛选。R 取得足够大，至少为 n 和 2。记 $x_m=c(m)$ 为 C 的计数，$y_m=a(m)-x_m$。这里的小写 c 只在本节表示计数。令 $D=R+2$。

- 对 $m\ge R$ 有 $x_m\ge p\sqrt m$。又有任意晚的接触位置 j 满足 $x_j<p\sqrt j+D$。这是初始回填至多 R 个成员和筛选配额的误差界。
- $x_m$ 与 $y_m$ 都不减且趋于无穷。后一条由反证得到。若 A 比 C 的计数只多有界项，则 $r_A\to+\infty$ 迫使 $r_C\to+\infty$，与接触位置矛盾。
- 取 $K\ge R$，使 $m\ge K$ 时 $(p-1)\sqrt m\ge D$。对每个 i 取接触位置 $j_i>K+i$，并满足 $x_{j_i}\ge x_{K+i}+D$。这些位置预先选好，无需依赖以后给定的信号。详见 [Contact](../replay/edge/Contact.lean) 和 [Window](../replay/edge/Window.lean)。

给定任意二值信号 $b_i$。记 $[t]_+=\max(t,0)$。若 $b_i=1$，在位置 m 规定临时亏量
$$
d_i(m)=\big[D-[x_{j_i}-x_m]_+-[y_m-y_{j_i}]_+\big]_+ .
$$
若 $b_i=0$，置 $d_i(m)=0$。令 $d(m)=\max_i d_i(m)$。因有整数界，最大值达到。给定 m，所有 $K+i\ge m$ 的项都是 0，只需有限信号即可确定。每条开启的曲线在 $j_i$ 达到 D，随后随可用余量增大而消失。取最大值使多条同时开启时也不超过 D。

**为何这组数是实际集合的计数。** 令 $\Delta$ 为从 m 到 $m+1$ 的差。每一条曲线都满足
$$
-\Delta y \le \Delta d_i \le \Delta x .
$$
对上界取下一点的最大者，对下界取当前点的最大者，得相同不等式适用于 d。于是
$$
0\le\Delta(x-d)\le\Delta x+\Delta y=\Delta a .
$$
初值为 0。$x-d$ 的每次增长只能是 1，且只能发生于 A 的成员。把增长的位置收入 B，并让 0 的成员状态同 C，得到 $B\subseteq A$。D 的大小和 K 的选择保证从 R 起 $r_B\ge1$。至 R 的成员保持，B 无限，由遗传性保留 P。按 T17 的同表论证 $B\in\mathcal C$。见 [Deficit](../replay/edge/Deficit.lean)、[Shift](../replay/edge/Shift.lean) 与 `Window.same_record`。

**端点。** B 与 C 的前缀计数差至多 D，故 v 仍为 p。若开启的信号只有有限多个，d 最终消失，$H_B(p)$ 成立。若有无穷多个，每个开启的 $j_i$ 均有
$$
|B\cap[1,j_i]|=x_{j_i}-D<p\sqrt{j_i},
$$
而 $j_i>K+i$，遂有 $\neg H_B(p)$。这证明了 [Attainment](../replay/edge/Attainment.lean) 的 `fixed` 和 `endpoint`。两种情形都没有让 E 成立。C 和 B 均由 A 取得，B 不必是 C 的子集。只删除不补回会改变下一步的判断。

## 4　为何一层不够

如 [T15](15-limits.md)，对局部可判的 $Q_{ij}$，一次次考查前几个候选提议是否都已被证伪。每个有限开头首次全部被证伪时发一个信号。信号最终沉寂，当且仅当 $\exists i\,\forall j\, Q_{ij}$。若有一个有效提议，只有它以前的有限多个开头能触发。若没有，每个开头都会触发，且第 i 个开头不能在第 i 步以前触发。

上一节把任何一个输出成员变成有限信号的函数，其他已知字段又全部固定。若一层足够，沿该构造回代便能一层解决所有这样的二重量词问题，也能解决其否定。代入 [Diagonal](../replay/inquiry/Diagonal.lean) 的 `D2` 得到矛盾。这里的“连续”指每个离散答案在每个输入处由有限前缀固定，没有声称给定非计算实数 p 仍有可执行的生成程序。

## 5　与交接问题的关系

某份证明即使给出足以做极限运算的数值，接收者若想把它直接用作某条**最终逐点**下界，仍需端点所属的额外理由。在这里，审阅其余所有阈值甚至精确知道这个数都不能代替该理由。这比“近似误差可能改变答案”更具体，所有共同数值都精确无误。下一节 [T24](24-reports.md) 研究收件人在交接后才选问题时，哪些摘要真正够用。
