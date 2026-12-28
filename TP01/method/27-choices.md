---
id: TP01-T27
type: theorem-with-proof
subject: "同一公开引理和半径公式容许相反的复用结论"
depends_on: [TP01-T11, TP01-T14, TP01-T19, TP01-T22]
status: "Lean 4.27，含两条实际参数路径和判据"
keywords: [存在证明, 选择, 证明无关性, 接口, 渐近密度, 技术中介]
---

# 半径完全相同，换一个合规的素数选择就够了

第 12(ii) 题有三层不同的材料可供读者检查。最终定理对每个给定的 $c>0$ 允许另选反例。中间引理 `sarkozy_primes` 给出素数列要满足的约束。引理的证明体又实际使用了一种选取方法。下面固定前两层和半径公式，检验第三层还改变什么。

## 1　固定哪些信息

以下定义逐项对应[原文件](../cases/12.md)第 243–245、329–341、359–363、421–424、637–648、762–777 行。任选 $c>0$，
$$
c'=\min(c,1/2),\quad a=\lceil3/c'\rceil+1,\quad E_n=a(n+2a)^2,\quad R_n=2^{E_n}.
$$
素数列 p 的**公开约束**为各项大于 2、两两不同、各自为素数且 $p_i\le 2^{i+2}$。令
$$
L_n=\prod_{i=0}^n p_i,\qquad
B_n=\{x\in[10R_n,14R_n]\cap\mathbb N:
        x\equiv C_n\pmod {L_n}\},\qquad A_p=\bigcup_n B_n .
$$
$C_n$ 是模 $p_n$ 余 0、模每个先前 $p_i$ 余 1 的最小非负整数。这个代表元由本研究固定为可复查的选择。因各模数互素，换同余代表不会改变 $B_n$。最后一句在此作纸面说明，程序只须取一个符合条件的 C。

写 $\Omega(A)$ 表示**同一个** A 对每个 $d>0$ 都有 $|A\cap[1,N]|\ge N^{1-d}$ 最终成立。这里的 N 界允许依 d 改变。

> **定理 T27a。** 每个符合公开约束的 p 都使上述半径通过原文件的 `ValidMSeq c′ p`，各块通过 `IsGoodSarkozySeq`。每个 $A_p$ 都满足 $P^+$、全体元素为正，且对给定的 c 成功。另一方面，
> $$
> \Omega(A_p)
> \ \Longleftrightarrow\
> \forall d>0\quad L_n\le R_n^d\ \text{最终成立}
> \ \Longleftrightarrow\
> \forall k\in\mathbb N\quad
> \operatorname{dens}\{i:p_i^k>2^{i+2}\}=0 .
> $$

此处密度零明确定为对每个自然数 m，$m\,|S\cap[0,n)|\le n$ 最终成立。阈值中把指数写成 $i+2$ 使整数证明直接使用公开的上界。它给出的条件等价于每个固定正指数增长率所对应的大项集合都占比趋零。对只需判断 $\Omega$ 的读者，这也是一项可以替代全体逐段计数的证据要求。

## 2　两种都合规的选择

| 选择 | 可在原文件证明中找到哪一步 | 复用结论 |
|---|---|---|
| 在 $(2^{i+1},2^{i+2}]$ 内选素数。为指定一个对象，取上界以内最大的素数 | 原文件证明体调用 Bertrand 型引理，给出双边范围。最大素数是本文的确定化 | 按 [T19](19-choices.md)，成功参数恰为 $d>1/(2a)$。不能统一复用 |
| 依次取第 i 个奇素数，编号从 0 开始 | 满足引理承诺的全部条件，替换其证明体所用的选择 | $\Omega$ 成立。任意固定 $a\ge2$ 的同形构造已足够 |

两条路径的参数 c、c′、a、各 $R_n$ 和余数规则完全相同。素数项改变后模数、余数和最后的集合随之改变。**第 12(ii) 题的存在结论并未给出唯一的原集合。** 从证明体的双边范围描述得到的是第一行的一族对象。第二行是本研究在同一引理约束下重新选择的对象，不能据此把统一结论归到第一行。两行在 $\sqrt N$ 归一化以后都趋于正无穷，实数型下极限按这里的库约定均为 0。这也给出了[第 12(i) 题原例](26-named.md)与它们的区分。

**为什么第二行确实够慢。** 写 $q_i$ 为第 i 个奇素数。从 2 起反复用 Bertrand 型界得到 $q_i\le2^{i+2}$。更精细地，$q_i\le 2(i+2)^4$。置 $x=i+2,\ n=x^4$。若至 $2n$ 的素数至多有 $i+1$ 个，则由二项式系数中每个素因子的整个幂至多为 $2n$，
$$
4^n<n{2n\choose n}\le(2n)^{i+2}
\le 2^{(4x+1)x}\le 2^{2n}.
$$
矛盾。故 $q_i$ 在上界以内。于是 $\log L_n=O(n\log(n+2))$。形式核验用整数幂估计，见 [Ordinals](../replay/specific/Ordinals.lean) 的 `polynomial` 和 [Subpower](../replay/specific/Subpower.lean) 的 `slow_cheap`。

## 3　判据的证明

**先查共同承诺。** 对所有 p，$p_i\le2^{i+2}$ 足以给出 $L_n\le2^{(n+2)^2}\le R_n$。$R_0\ge100$，相邻区间严格分离。原文件 `exponent_bound` 使用 $ac'\ge3$。代入 $m=n+2a$ 有
$$
(E_{n+1}+4)(1-c')\le E_n-m^2.
$$
因此
$$
(14R_{n+1})^{1-c'}\le R_n/L_n\le4R_n/L_n-1.
$$
这逐项给出 `ValidMSeq`。再用原文件 `B_seq_ncard`、`B_n_props` 和 `sarkozy_seq_of_aux`。对于重复加数，若 a、b 同段，则 $a<b$ 导致 $2a<2b<3a$。若不同段，前段的素数整除 a，却不能整除 $2b$。见 [RepeatedB](../replay/specific/RepeatedB.lean) 的 `no_repeat`、`public_seq`、`dyadic_case` 和 `odd_case`，以及 [ValidB](../replay/specific/ValidB.lean) 的 `valid`、`stage_valid`。引理 `cubic_strong` 另证 [T14](14-transfer.md) 的三次尺度集合也满足更强整除条件。

**再查模数。** 设 $r_n=R_n/L_n$。由上界，$r_{n+1}\ge2r_n$ 且 $r_n\ge1$。按一段最多一个余类的计数，单段不超过 $15r_n$，至第 n 段累积不超过 $30r_n$。所以
$$
|A_p\cap[1,R_n]|\le 30r_n,\qquad
N\ge14R_n\Rightarrow |A_p\cap[1,N]|\ge r_n .
$$
只要 $\Omega$ 成立，任给 $d>0$ 用 $d/2$ 得 $L_n\le30R_n^{d/2}\le R_n^d$ 最终成立。反向给定目标 $d>0$，取 $u=\min(d,1)/2$。二次指数的相邻比趋于 1，故 $14R_{n+1}\le R_n^{1+u}$ 最终成立。当 $14R_n\le N<14R_{n+1}$ 时，
$$
N^{1-d}\le R_n^{(1+u)(1-2u)}\le R_n^{1-u}\le r_n .
$$
见 [Interface](../replay/specific/Interface.lean) 和 [Price](../replay/specific/Price.lean) 的 `criterion`。

**最后查大项的位置。** 记 $b_k(n)=|\{i<n:p_i^k>2^{i+2}\}|$、$M(n)=\prod_{i<n}p_i$。不要求 p 递增。每增加第 j 个大项，它的位置至少为 $j-1$。由此以及单个素数的公开上界，
$$
2^{b_k(n)^2}\le M(n)^{2k},\qquad
M(n)^k\le 2^{n(n+1)+k b_k(n)(n+1)} .
$$
若每个固定幂的 $L_n$ 最终不超过 $R_n$，用左式及 $E_n\le4a(n+1)^2$（大 n）可使 $b_k(n)/n$ 小于任意给定常数。反过来，$k b_k(n)\le n$ 最终成立，用右式即得 $M(n)^k\le2^{2n(n+1)}\le R_{n-1}$。每个固定整数幂的比较与全部正实数 d 的表述等价。见 [Roots](../replay/specific/Roots.lean) 的 `integral`、[Heavy](../replay/specific/Heavy.lean) 的 `by_frequency`。

## 4　一个关于证明值的反证

两行都可以作为 `∃ p, primeSpec p` 的引入项。假定有一个普通 Lean 函数 F，仅取这个命题的证明值，便能对任一引入项准确给出所用 p 的集合能否统一复用。同命题证明定义相等，故两次应用 F 定义相等。第 2 节给出相反要求，矛盾。这个真实引理上的结论是 [ValidB](../replay/specific/ValidB.lean) 的 `two` 和 `no_decoder`。它把 [T11](11-lean.md) 的一般区别推进到处在一条长证明中途的公开引理。

读证明脚本、查选取函数的源代码、交付一个包含 p 的子类型值，或直接交付 $\Omega(A_p)$ 的证明，都提供了不同的输入。尤其是公开脚本已经暴露出双边选择。下一节将逐项读 p 与直接得到全局选取规则分开。
