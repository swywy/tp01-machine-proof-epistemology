---
id: TP01-T20
type: theorem-with-proof
subject: "同一比较表内，给定有限程序是否就能判定"
depends_on: [TP01-T14, TP01-T18]
status: "Lean 4.27，含原始递归实例和双向不可枚举证明"
keywords: [有限描述, 停机问题, 可计算性, 证书, 原始递归]
---

# 交付集合的有限程序以后

[T18](18-cells.md) 把对象看成可逐项查询的无限集合。程序文本可能给出比有限成员答案更强的依据。这里专门考察给出输入代码的情形。先证明**任意有歧义记录**容许一种困难的有限选取规则，再把背景集合本身也做成原始递归的。

## 1　两端和一段有限程序

给定有歧义的对象类，按 T18 取 $B\subseteq A$。A 满足 E，B 的实数型下极限为 1。两者都符合原始记录。对任意 $B\subseteq X\subseteq A$，有下列事实。

- X 无限且满足 P。成员前缀在两个端点处一样，故在 X 上也一样。
- 所有起点与幂次比较对包含关系单调，端点同答，故 X 的完整表也一样。
- 若 X 从某处起与 B 相同，$\Psi$ 为真。若从某处起与 A 相同，$\Psi$ 为假。有限差只会让归一化计数相差至多 $O(1/\sqrt n)$，且 $\Phi$ 在同一表中固定。

见 [Frame](../replay/code/Frame.lean) 与 [Stable](../replay/code/Stable.lean)。现在给程序 e、方向位 b 和成员位置 k。令 $g(e,k)$ 代表 e 在输入 0 上依 Mathlib 的有界求值 `evaln` 已在预算 k 内返回。定义
$$
k\in X_{b,e}\iff k\in B\ \lor\ [g(e,k)=b\ \land\ k\in A].
$$
这里将真假视为两个位值。

| 方向位 | 一直未停机 | 停机后 |
|---|---|---|
| 真 | X 等于 B，$\Psi$ 为真 | X 最终与 A 相同，$\Psi$ 为假 |
| 假 | X 等于 A，$\Psi$ 为假 | X 最终与 B 相同，$\Psi$ 为真 |

每个 k 的选取都无需等待无界计算。$g(e,k)$ 的判断至多从假变真一次。于是猜测 $g(e,k)\ne b$ 对每个输入最终正确且至多改变一次。若能枚举所有且仅有正例，固定 b 为真会枚举全部不停机输入。若能枚举所有且仅有反例，固定 b 为假也会这样。两者均矛盾。详见 [Gate](../replay/code/Gate.lean)、[Judgement](../replay/code/Judgement.lean)、[Combined](../replay/code/Combined.lean) 的 `Frame.two_sides` 与 `Frame.correct_guess`。

在这一步，有限的是切换规则。给定任意相容类，还不知道 A 和 B 本身是否可有效查询。

## 2　把背景也做成有限程序

**起始集合。** 取 $p_i$ 为不超过 $2^{i+2}$ 的最大素数。由 Bertrand 定理，它大于 $2^{i+1}$。取 $M_i=2^{(i+2)^3}$，取所有在 $[10M_i,14M_i]$ 内、模 $p_i$ 为 0、模较早各素数均为 1 的正整数。各段的并记为 $U_0$。要查正整数 k 的成员，只需考虑 $i\le k$，故无需调用任意选定的中国剩余代表元。公开算术引理和 T14 的尺度比较给 $P(U_0)$、$\Omega(U_0)$。见 [BasePR](../replay/code/BasePR.lean)、[Canonical](../replay/code/Canonical.lean) 及 [Code12](../replay/targets/Code12.leaninc) 的 `concrete12`。

**逃逸且临界。** 令 $h(n)$ 为 $k\le n$ 且 $k^k\le n$ 的最大候选，无候选时取 0。它趋于无穷却小于每个固定正幂的最终尺度。对 $U_0$ 按 $h(n)\lfloor\sqrt n\rfloor$ 的配额作 T14 的最小筛选，称结果为 A。由于 $U_0$ 有充分多的成员，这个配额最终都能达到，所以 $r_A\to+\infty$。筛选在任意晚的位置恰好达到配额，故 $d<1/2$ 的 $L_d$ 都失败。得到闭临界表。对每个要求的前缀长度 m，按 T17 由 A 得到前缀相同且实数型下极限为 1 的 B。

**为什么未来最小值可有效找到。** 初次筛选 $U_0$ 与再次筛选 A 的两组配额，均能保证从某个固定 L 起，原计数减配额至少为 $\lfloor\sqrt n\rfloor$。因此位置 n 以后的最小剩余量一定能在 $\max(L,(n+1)^2)$ 之前取得。未来无穷搜索改成了有界搜索。L 是对这个背景选定的常数，未声称从任意黑箱描述都能统一找到 L。证明在 [FiniteSearch](../replay/code/FiniteSearch.lean)、[Slow](../replay/code/Slow.lean)、[Controlled](../replay/code/Controlled.lean) 与 [FiniteFrame](../replay/code/FiniteFrame.lean)。

从而第一次用于反证的 A、B 均可取原始递归。固定前缀长度后，$(b,e,k)$ 到成员答案联合原始递归。A 不随前缀长度变化。变化的是用于匹配记录的 B。

## 3　一份有限描述能否代表整张实指数表

对闭临界 A，取 R 足够大使 $r_A(n)\ge1$ 在 $n\ge R$ 恒成立。于是
$$
L_A(c)\iff c\ge1/2,\qquad
Q_A(c,N)\iff c\ge1/2\ \land\ \forall N\le j<R,\ j^{1-c}\le a(j).
$$
所以有限列 $a(0),\ldots,a(R-1)$ 和公式足以描述全部实数指数的答复。若 $c=s/(t+1)\ge0$ 是输入的有理数，在 $j>0$ 处只需判断
$$
j^{\max(t+1-s,0)}\le a(j)^{t+1}.
$$
$j=0$ 时单列所用系统的 $0^0=1$、非零实指数的零底幂为 0 的约定。负 c 的所有尾部比较均失败。详见 [RateCode](../replay/code/RateCode.lean) 与 [Compact](../replay/code/Compact.lean)。所谓“有限描述”不承诺对任意实数的任意名称有效判定它和 $1/2$ 的大小。

因此有一份固定的、可简短刻画的表 T，一个固定的原始递归 A。无论已披露 A 的多长前缀，仍可在该表和该前缀内实现第一节的双向反证。[公开接合](../replay/targets/Code12.leaninc) 中的总声明为 `TP01.Replay.actual_codes12`。这里有一次改判足够的**特定子族**，并未降低整个相容对象类的高度 3。给代码与只允许成员测试是两种访问方式。[T25](25-programs.md) 把阈值固定成整数 2 并进一步排除单层稳定猜测。

## 4　与已有研究的边界

[Hoyrup 2016](https://doi.org/10.4230/LIPIcs.ICALP.2016.108) 针对原始递归等次递归类，刻画在给出程序定义时哪些性质可判定或半判定。经典 Rice 定理不能直接把任意这类性质一概判为不可判定。[Carneiro 2019](https://doi.org/10.4230/LIPIcs.ITP.2019.12) 报告 Lean 中的部分递归函数、通用函数和停机问题形式化。这里直接采用 Mathlib 的代码求值及不停机集合不可枚举定理。上述工作的贡献只主张为一个带有数论和证据限制的特定判定问题给出了归约和实例。没有发现新的停机定理，也未把旧论文的代码版本与本次工具链等同。
