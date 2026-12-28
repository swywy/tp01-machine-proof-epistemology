---
id: TP01-T19
type: source-audit-and-theorem
subject: "原有两个构造能否直接给出统一见证"
depends_on: [TP01-T14]
status: "Lean 4.27，另有论文和代码定位复核"
keywords: [形式化, 存在量词, 证明重构, 固定参数, 数字构造, 中国剩余定理]
---

# 追问原来的集合，不能只看量词

本节研究一个可能推翻早先诊断的异议。即便正式定理只要求每个指数各有一个集合，证明内部是否其实已经给出了一个通用于所有指数的集合？

在 #12(ii) 的[论文 v2 第 32–34 页](https://arxiv.org/pdf/2605.22763v2#page=32)，定理把同一个集合 A 放在所有正 $\varepsilon$ 之前。紧接着的推论否定存在对所有 A 通用的幂次节省。证明先固定 $c\in(0,1)$，再选字母表参数 m。[v1 第 31–33 页](https://arxiv.org/pdf/2605.22763v1#page=31)也有这一排列。公开 [Lean 文件](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_12.parts.ii.lean#L762-L779)的目标与**推论**相应，构造采用另一种尺度。论文 v2 第 34 页说明第二问曾有多个证明并选了其中一个作文字介绍。这个说明提醒我们不能先认定附件与文字逐步对应。仅凭二者有异不能推断作者没有掌握另一种证明。

下文以 [T14](14-transfer.md) 记 $L_d(A)$ 为 $\forall^\infty N,\ a(N)\ge N^{1-d}$，$\Omega(A)$ 为 $\forall d>0,L_d(A)$。$a(N)$ 是 A 在 $[1,N]$ 内的计数。两种实际构造分开验证，证据的 12 个源文件定位和两版合计 16 个页面定位见 [choices-12.json](../evidence/choices-12.json)。

## 1　公开附件的固定尺度

第 762–779 行先将外层 $c>0$ 截为 $c'=\min(c,1/2)$。第 421–424 行的局部参数取
$$
a=\lceil3/c'\rceil+1,\quad
E_i=a(i+2a)^2,\quad R_i=2^{E_i}.
$$
注意后一个引理的形参也名为 c。研究日志中早期的 $a=\lceil 3/c\rceil+1$ 是该局部公式。若用外层变量，必须有上面的截取。

第 243 行的存在结论只写 $p_i>2$、互异、素性与 $p_i\le2^{i+2}$。第 244–245 行的实际 Bertrand 选择更强，$2^{i+1}<p_i\le2^{i+2}$。令 $P_i=\prod_{j=0}^i p_j$。第 284–291、637–647 和 689–704 行给出余类与区间，合起来是
$$
A=\bigcup_{i\ge0}\{x\in[10R_i,14R_i]:x\equiv C_i\pmod{P_i}\}.
$$
$C_i$ 模 $p_i$ 为 0，模先前各 $p_j$ 为 1。下面关于计数的证明甚至不需要这个余类取法，只需每段选一个余类和上述双边尺度。关于 P 的断言另用实际同余要求。

> **定理 T19a。** 对每种符合双边尺度的选择、每个余类列及 $a\ge2$，令 $\delta=1/(2a)$。则 $L_d(A)$ 成立恰当且仅当 $d>\delta$。允许任意正的乘法常数后结论不变。$d\le\delta$ 时没有正的最终常数下界，$d>\delta$ 时比值 $a(N)/N^{1-d}$ 趋于正无穷。不论 d 取何值，相应比值的实数型下极限都不大于零。

最后一句用到了实数型下极限对无上界的最终下界集取 0 的约定。若改为扩展实数，须分开写成为 0 或正无穷。参见 [SharpEdge](../replay/scales/SharpEdge.lean) 的 `exact_profile` 和 [Scale12](../replay/targets/Scale12.leaninc) 的 `measured12`、`all_fixed12`、`concrete_fixed12`。

**证明要点。** 置 $\ell_i=(i+1)(i+2)/2$、$u_i=(i+1)(i+4)/2$。由选取条件，
$$
2^{\ell_i}\le P_i\le2^{u_i}.
$$
各段容量至多为 $15R_i/P_i$。相邻 $R_i/P_i$ 至少倍增，到第 i 段为止的总量不超过 $30R_i/P_i$。在 $N=R_{i+1}$ 处，与临界目标比较有
$$
\log_2 a(N)<E_i-\ell_i+5,\qquad
\log_2 N^{1-\delta}=E_{i+1}(1-\delta)
$$
（若计数为零，直接用幂次界）。对任何固定正 M，$i\ge10+2M$ 时前一上界至多为后一项减 M。故临界比值沿一列趋于零，更小 d 也没有正的最终下界。严格小于临界时还可在整段 $R_i\le N<R_{i+1}$ 上证明最终失败。详见 [Capacity](../replay/scales/Capacity.lean)、[Pressure](../replay/scales/Pressure.lean)、[Envelope](../replay/scales/Envelope.lean)。

反向使用公开的 `B_seq_ncard`。每段至少有 $4R_i/P_i-1$ 个元素。$14R_i\le N<14R_{i+1}$ 时，可使用第 i 段全部成员。只需比较 $E_i-u_i$ 与 $(E_{i+1}+4)(1-d)$，左边多出的二次项系数为 $ad-1/2>0$，所以 $d\in(\delta,1)$ 时最终成立。再用更小的成功指数，便知每个 $d>\delta$ 上比值趋于无穷。

**外延结论。** 实际选出的尺度能服务所给 c，因为 $\delta<c$。一次固定后，它不能服务任意正 d。该结论限定于明列的双边素数尺度和半径公式。Lean 的存在命题没有唯一化见证，不能把上面的双边界说成单靠 `sarkozy_primes` 结论就能得到的事实。

## 2　论文中的固定字母表

固定 $m\ge2$、$b=2m+1$，令 $\theta=\log m/\log b<1$。论文构造的第 k 段从一组
$$
x=L_k\Big(mb^{D_k}+\sum_{i<D_k}v_i b^i\Big)+R_k,\quad 1\le v_i\le m
$$
中取数，$D_k=(k+10)^4-1$，$L_k=\prod_{i=0}^k p_i$。球面约束进一步削减允许的字。原文 $R_k<L_k$，同余条件指定它模本段因子为 0，模之前的因子为 1。为避免依赖未明写的非负代表元习惯，下面放宽为任意有符号整数平移，任取 $D_k$，只要求 $p_i\ge2$ 两两互素并满足这组同余。实际球面的任意子集都包括在内。

> **定理 T19b。** 上述任一 A 满足 $a(N)\le2bmN^\theta$（$N\ge1$），且 $a(N)=o(N^\theta)$。特别是 $d\le1-\theta$ 时，比值 $a(N)/N^{1-d}$ 趋于 0。

**低位估计。** 若 $N<L_k b^h$，低 h 位相同的两个字所形成的整数之差是 $L_k b^h$ 的倍数，在 $[1,N]$ 内只能相同。位数不足时可用同一个固定字母补齐。故该段贡献至多 $m^h$。这一步容许任意整数平移。

**为何能把所有段加起来。** 记 $P(i)=\prod_{j<i}p_j$。若正整数 x 属于第 k 段，它同余于 1 模 $P(k)$，且因 $p_k\mid x$ 而不等于 1。因此 $x>P(k)$。若 $N<P(i)b^h$，从第 i 段开始的全部贡献至多 $2b m^h$。对 h 归纳，先取至多 b 段，用低位估计。此后乘积至少多了因子 b，可以把 h 降为 $h-1$。所需不等式为 $b m^h+2b m^{h-1}\le2b m^h$。选 $b^r\le N<b^{r+1}$ 得第一估计。

**为什么还是小 o。** 对任意 s，先删去开头 $b^s$ 段，损失固定有限项。此后 $P(i)\ge b^s$，同一估计的常数可除以 $m^s$。先取 s 足够大，再取 N 足够大即可。参见 [Printed](../replay/scales/Printed.lean)、[Translations](../replay/scales/Translations.lean)、[DigitTotals](../replay/scales/DigitTotals.lean)、[Fading](../replay/scales/Fading.lean)。

**界的方向。** 这是对整类固定字母表构造的共同上界。并未假定每种平移都合法地给出 P，也没有为任意删减的球面证明下界。该上界已经排除一个固定 m 给出统一见证的可能。

## 3　合并有限个备选能否补救

两条路线中的每个固定构造都有一个正的幂次损失，即存在 $d>0$ 使 $a(N)<N^{1-d}$ 对充分大的 N 成立。任取有限多个这样的集合，取各 d 的最小值，再把它减半即可吸收并集时的固定乘数。任意子集也无法恢复 $\Omega$。[DigitProfile](../replay/scales/DigitProfile.lean) 的 `mixed` 允许两类构造混用，且这一反证不需要并集本身满足 P。

**这不否定印刷定理的真值。** 本项目在第 12 题上改用 $M_i=2^{(i+2)^3}$，保留合适的素数和同余结构，重新证明了统一增长。详见 [#12 个案](../cases/12.md)。因此可以同时成立三件事，论文想证明的存在命题为真，公开附件的目标足以答较弱推论，两条固定构造本身都不能充当这个更强存在命题的同一个见证。要为较强命题负责，得把新的尺度选择和证明明列。
