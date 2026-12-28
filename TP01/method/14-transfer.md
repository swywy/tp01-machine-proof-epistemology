---
id: TP01-T14
type: theorem-with-proof
subject: "换见证、换指数与存在结论的传递"
status: "通用部分以 Lean 4.27 检查。公开材料接合点见 cases/12.md"
depends_on: [TP01-T9, TP01-T11]
keywords: [量词次序, 见证传递, 实数下极限, 自动形式化, 形式语义]
---

# 为什么能接着证明，却不能照用原来的集合

## 1　统一记号

下文 T14–T22 研究同一组公开材料。[出处与审查范围](../cases/12.md)另列。$A\subseteq\mathbb N$，$a(n)=|A\cap[1,n]|$。$P(A)$ 表示 A 无限，且若 $u,v,w\in A$、$u<v,w$ 并有 $u\mid v+w$，则 $v=w$。正整数要求可另行加上，删除零不改变任何计数。$P$ 对无限子集封闭。

| 名称 | 要求 | Lean |
|---|---|---|
| $Q_A(c,N)$ | $\forall n\ge N,\ n^{1-c}\le a(n)$ | `tail` |
| $L_A(c)$ | $\exists N\,Q_A(c,N)$ | `largeFor` |
| $\Omega(A)$ | $\forall c>0\,L_A(c)$ | `allExponents` |
| $\Phi(A)$ | 存在 $p>0$，最终 $a(n)/\sqrt n\ge p$ | `ample A root` |
| $\Psi(A)$ | 实数类型的 $\liminf a(n)/\sqrt n>0$ | `finitePos A root` |
| $E(A)$ | $a(n)/\sqrt n$ 趋于 $+\infty$ | `escapes` |

$n,N$ 在形式定义中允许为零。除法和实幂使用本次 mathlib 的全定义约定，$0/0=0$，$0^0=1$。最终性质对有限起点不敏感，逐项比较表不能擅自略去它们。指数为实数。T14–T22 中的 $\Omega$ 表示统一幂次要求，与 T9 中表示情形集的局部字母无关。

## 2　一个容易漏掉的类型选择

在扩充实数中，序列趋于正无穷时下极限是正无穷。这里所核对的公开声明用的是实数。对实数序列 $u$，令 $D=\{p:\text{最终 }p\le u_n\}$。库中的实数下极限是 $D$ 的实数上确界。若 $D$ 无上界，实数型的 `sSup` 取默认值零。从定义可得

$$
0<\liminf_{\mathbb R}u
\iff (\exists p>0\ \text{最终 }p\le u_n)
\land(\exists C\ \text{任意晚仍有 }u_n\le C).
$$

正的上确界要求 $D$ 含有正数，且有上界。若上界为 $C$，序列不能最终高于 $C+1$。逆向，任意晚出现的界使所有最终下界都不超过它。于是 $\Psi=\Phi\land\neg E$。参见 [RealPos](../replay/profiles/RealPos.lean) 的 `positive_real_iff` 与 `fixed_iff`。这是类型约定的后果。无穷增长在常见的分析表述中仍能支持正下界。

单取 $L_A(1/4)$ 已有 $a(n)/\sqrt n\ge n^{1/4}$ 最终成立。所以任何这类 A 都使 $\Phi$ 真、$\Psi$ 假。接下来的问题是能否在 A 中找到另一个仍合法的对象。

## 3　按指定下界筛选

给任意非降自然数目标 $t(n)$，记 $h(n)=(a(n)-t(n))_+$ 和 $d(n)=\min_{j\ge n}h(j)$。从 A 中保留所有 $d(k-1)=d(k)$ 的正成员 k。零若存在也保留。所得 B 的计数为

$$
b(n)=a(n)-d(n)\ge \min(a(n),t(n)).
$$

**证明。** $d$ 非降。若去掉当前项导致未来最小值上升，当前项必为最小值。由于 $t$ 非降，此时 $h(n+1)-h(n)$ 至多是 A 在 $n+1$ 的成员位。所以 $d$ 的每次增长正好是一，且只发生在一个被删除的成员上。这证明等式。每个起点 n 后都有某个 j 取得 $d(n)$，此时 $d(j)=h(j)$，上式成为等号。若 $C\subseteq A$ 也处处满足相同配额，则 $a(n)-c(n)$ 非降，且从 n 起的每一项都不超过对应的 h，故该差在 n 处至多为 $d(n)$。由此 B 同时实现所有前缀的最小计数。

权重 $w$ 非降并趋于正无穷，且 $a(n)\ge p w(n)$ 最终成立，其中 $p>0$。取 $t(n)=\lfloor p w(n)\rfloor$。每处至少达到所需的整数下界，任意晚还能取等，故 $\liminf_\mathbb R b(n)/w(n)=p$。B 无限。反之一个有这种正下极限的子集给 A 一个最终正下界。详见 [Thinning](../replay/profiles/Thinning.lean)、[CountLimit](../replay/profiles/CountLimit.lean)。该筛选先看未来最小值，不能把它直接当作在线算法。[T20](20-effective.md) 给出可计算的特例。

**第一个结论。** 在存在层面，$\exists A(P(A)\land\Phi(A))$ 与 $\exists A(P(A)\land\Psi(A))$ 等价。若已有 $L_A(1/4)$，还可为每个指定正数选择一个真子集，令正下极限恰为这个数。可复用的是变换所需的来源和论证。原来的 A 必然没有这种实数下极限。见 [Power12](../replay/profiles/Power12.lean) 的 `transform`。

## 4　为什么“每个指数都做过”仍留有空缺

固定 $0<q<1$，在满足比 q 更小的某个指数要求的源中，以 $w(n)=n^{1-q}$ 分别筛到比值下极限 2 与 $1/2$。第一集合的 $L(c)$ 恰在 $c\ge q$ 成立，第二集合恰在 $c>q$ 成立。因为 $c>q$ 时正下界经 $n^{c-q}$ 放大，$c<q$ 的成功反会迫使 q 处比值逃向无穷。此结论同时处理了端点的开闭。

假设已有一个满足 $\Omega$ 的合法源 U。对每个 $c>0$ 交出 $q=\min(c,1/2)$ 的第一集合 $F_c$。每份都合格，任一非空有限组合 $\bigcup_{c\in S}F_c$ 的门槛仍是 $\min_{c\in S}q$，没有任何子集满足 $\Omega$。证明使用计数的单调性，其总计数不超过最优门槛的那一份的 $|S|$ 倍。常数倍无法改变严格幂差。这里无需假设筛出的集合本身按包含排序。相反，协调选择的 $\bigcup_{j\ge0}F_{1/(j+1)}=U$，因为每个有限前缀最终都原样保留。

更细致地，给定有限个指数和任意有限的成员前缀，可选足够小的 q 使 $F_q$ 保持所有这些 $L$ 的真假、每个被问到的正指数的实数下极限和这一前缀。它仍然不满足 $\Omega$。零和负指数在 P 下均不通过，前三个正整数不能全在 A 中。参见 [Panel12](../replay/profiles/Panel12.lean)、[Union12](../replay/profiles/Union12.lean) 及 [Probes12](../replay/profiles/Probes12.lean)。这一检验尚未允许任意起点的额外测试。见 [T15](15-limits.md)。

## 5　真实材料的额外依据

若只持有公开第 12(ii) 题的末定理，经典否定量词变换给出 $\forall c>0\,\exists A(P(A)\land L_A(c))$。这一点已足够走完第 3 节。从这段量词本身，不能读出 $\exists A(P(A)\land\Omega(A))$ 的共同见证。

若能使用文件内的同余与计数引理，令 $M_i=2^{(i+2)^3}$，将第 i 段放在 $[10M_i,14M_i]$，模长至多 $2^{(i+2)^2}$。取本段模数上余零、此前模数上余一的类。各段严格分离。同段若小数为 u，另两数更大，则和严格介于 $2u$ 与 $3u$ 之间。后段若参与，和对本段模数余一或二，而 u 余零。每段至少贡献 $2^{k^3-k^2}$ 项，$k=i+2$。对 $0<c\le1$，当 $kc\ge12$，

$$
((k+1)^3+4)(1-c)\le k^3-k^2.
$$

因此前段已供应到下一段上端的需求。$c>1$ 由 $c=1$ 得到。这个尺度与 c 无关。见 [Cubic12](../replay/profiles/Cubic12.lean)、[Uniform12](../replay/profiles/Uniform12.lean) 及 [U12 接合文件](../replay/targets/U12.leaninc)。这一步更改了构造。原有两条固定参数路线能走多远，见 [T19](19-choices.md)。另有更强数量级的公开讨论记录，本文不主张首先证明存在结论。
