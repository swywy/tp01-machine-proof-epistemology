---
id: TP01-C741-R
type: theorem-with-proof
subject: "同一集合、可忽略的改动和真正需要更换的见证"
status: "本轮推论，在固定的 Lean 4.27.0 与 4.33.1 项目中复查。原构造与分割引理归于 Ilia Pauzner"
depends_on: [TP01-C741-L, TP01-C741-X]
keywords: [数学认识论, 加法基, 语义传递, 见证同一性, 有界扰动, 证明谱系]
---

# 复用同一个反例的界限

令 $A_0$ 为 [Pauzner 第 374 行明确给出的集合](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L360-L374)，令 X 为[本项目给出的完全二阶加法基](741-exact.md)。自然数从 0 起算，允许重复加数。写 $c(n)=|(A_0+A_0)\cap[0,n)|$。

**结论。** $A_0+A_0$ 的下密度为 $1/8$，上密度为 1。它有任意长的连续空档。设 B 是任意自然数集，只需满足
$$
\exists d\in\mathbb N\ \forall b\in B\ \exists a\in A_0\quad |b-a|\le d .
$$
那么 $B+B$ 也有任意长的连续空档。因此给 $A_0$ 任意补入有限个元素，或从有限个固定平移的并中任取一个子集，都不能得到完全二阶加法基，甚至不能使自和有界间隙。相比之下，$X+X=\mathbb N$，且任意不交 $T,O\subseteq X$ 有一色自和下密度为零。由此
$$
\forall d\in\mathbb N\ \exists x\in X\ \forall a\in A_0\quad |x-a|>d .
$$
所以两个构造之间的差异不能解释成只变了端点、起点、记号或有限个例外。

另在 4.33.1 两个原生项目环境分别核验 [具名联合声明](741-provenance.md)。同一版本内举出的对象关系直接写入了 `TP01.Pair741.named_separation`，不假定跨版本的非计算性枚举逐项相同。

## 1　这些结论各自来自哪里

| 问题 | 名称和证据 | 能据此断言的范围 |
|---|---|---|
| 公开来源实际指定哪个集合 | `Erdos741.CounterexampleA`，原文件第 374 行。第 734 行起证明其自和有正下密度 | 原文件使用的正下界为 $3/256$。一个下界不能当作精确值 |
| 移植有没有换集合 | [移植文件第 322 行](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/proofs/Erdos741.erdos_741.variants.lower.lean#L322)，命名空间 `Erdos741.LowerDensityCounterexample`。在同一 4.27 环境复制其到集合为止的 31 个定义，`TP01.Compared.equal_objects` 用 `rfl'` 通过，见[记录](../evidence/741-alignment427.json) | 这是将两个构造放在同一记号与库中后的集合相等。它没有把两项证明的全部导入、脚本运行史或作者贡献等同 |
| 原集合的密度是多少 | `TP01.Original.exact_lower`、`exact_upper`、`no_density`，见 [OriginalLimits](../replay/targets/OriginalLimits.leaninc) | 此为本轮新增推导，排除了该自和有自然密度的可能 |
| 原集合能否补成所要的基 | `omitted`、`unbounded_gaps`、`not_all`、`robust`、`no_bound`、`finite_extras`，见 [OriginalGap](../replay/targets/OriginalGap.leaninc) 与 [BoundedMove](../replay/targets/BoundedMove.leaninc) | 排除一侧有界距离内的任意替代。没有排除一切无限改动 |
| 新集合本身是什么 | `TP01.Interfaces.X` 缩写 `TP01.Exact.CounterexampleA`。生成后 `Design.lean` 第 244–246 行给出集合定义，条目在[生成器](../replay/exact/construct.py)中明确列明 | 与原文件同末级名称。完整命名空间和生成步骤不同 |
| 完全覆盖和分割障碍是否同属这个 X | [FCAPI 第 53–66 行](../replay/FCAPI.lean) 的 `X_selfsum`、`X_forces_zero`、`X_partition`。分别依 [AllX 第 75 行](../replay/exact/AllX.lean) 的 `whole` 与 [ExactX 第 49 行](../replay/exact/ExactX.lean) 的 `fixed_colour` | 直接以同一个 X 为参数。没有分别从两个不存在对象标识的存在定理拼接 |
| 两者有多远 | [OriginalFar](../replay/targets/OriginalFar.leaninc) 的 `TP01.Original.X_far`、`X_fresh`、`distinct_sets` | 同一 4.27 环境中同时引用两套定义和证明，另证 $X\setminus A_0$ 无限 |

`X` 的集合式为
$$
[0,16)\cup\bigcup_k\left(I_k\cup J_k\cup H_k\cup\bigcup_{r<R_k}W_{k,r}\right).
$$
这里 $m=7^{6(k+1)}$，$I_k=[M_k,L_k)$，$J_k$ 包含 $[M_k,N_0)$ 中全部 Q 的倍数，$H_k$ 是各 $(m+j)D+B^{\tau(j,u)}$，$W_{k,r}$ 由允许提前两个周期、加偏移后处于准许位置、未满高位时线性形式为零这三项条件定义。$P=mD$。全部量及起点递推见[构造第 2–4 节](741-exact.md)。此处的 k 从零开始。$A_0$ 的定义外形相似，但 $m=2(k+2),P=2mD$，J 只包含 L 的若干倍数，特殊数和 W 的位置、选取规则均有变动。只给最外层并集式不能确定见证。

## 2　不靠极限找出每一段漏数

以下所有记号照[原集合的重建](741-lower.md)，勿与 X 所用的周期混同。固定一阶段及一个配置区间 $[S,T)$，$T=4mS$，$P\mid S$。取
$$
z=2S+(m+2)D+u,\qquad 1\le u<m.
$$
因 $m\ge4$、$u<B\le Q<L<D$，有 $(m+2)D+u<P=2mD$。又 $40P\le S$，故 $2S<z<T$。

假如 $z=x+y$ 且 $x,y\in A_0$，至少一个加数属于当前 W，记为 y。其模 P 余数小于 $D/2$。另一个加数 x 有两类可能。

1. 当前 W、此前配置中的 W、所有小于 L 的项，以及所有特殊数，其模 P 余数都小于 $(m+1)D$。两项相加，模 P 余数小于 $(m+2)D$。这与 z 的余数冲突。
2. 剩下的是 J，即 Q 的倍数。加上它不改变线性形式模 m，故 $\phi(z)=\phi(y)=0$。但 Q 整除 $2S+(m+2)D$，$0<u<m<B$，故 $\phi(z)=u$。再次矛盾。

第 k 阶段漏去连续 $m-1$ 个数，由 $m=2(k+2)$ 得任意长空档。对任意 $B$ 满足上述单向距离条件，$B+B$ 中每一点离 $A_0+A_0$ 至多 $2d$。把一个长度 $h+4d$ 的空档在两端各去掉 $2d$ 项，就得到长度 h 的新空档。$0\in A_0$，所以有限新增项总能用一个统一的 d 包住。这个论证给出的是不可能性，并没有从“下密度不足 1”误推出“不能填补有界间隙”。

## 3　如何复查精确下密度

上一份[解析证明第 4–7 节](741-lower.md)还讨论分色下密度谱。这里补入专门对 $A_0$ 作机械复核的整数估计。两条上界推导略有不同。

**配置右端。** 暂删所选特殊数，余集 E 由原定理 `target_sumset_ncard_bound` 得 $m c_{E+E}(T)\le 2T$。其余和至少含一个删去的特殊数。另一个项若旧，和小于 $2S$。若新，和在模 P 意义下落入 q 个宽至多 $D/2+Q$ 的区间。每个选中组只需计一个区间，组内不同特殊数的偏移都小于 Q。由 $q=m/2,\ D=4mL,\ Q<L$，
$$
8m\lfloor T/P\rfloor q(D/2+Q)\le(m+1)T .
$$
加上 $8m\cdot2S=4T$ 及 $8m c_{E+E}(T)\le16T$，得到 $8m c(T)\le(m+21)T$。[OriginalUpper](../replay/targets/OriginalUpper.leaninc) 使用这个估计。

**每一完整周期。** 一个对齐的 Q 区间有 $h=(B-1)^{2m^2}\cdot8m^2$ 种满足数字限制和线性形式的取法。用 $B^d\le(B-1)^d+d B^{d-1}$，$d=2m^2$，得 $mQ\le m^2h+Q$。特殊数与新项相加后，从组的位置、模 m 的线性形式与剩余数位依次恢复输入，故不同输入给出不同和。每个完整 P 周期新增计数 $\Delta$ 满足 $mP\le8m\Delta+P$。详见 [OriginalMass](../replay/targets/OriginalMass.leaninc)、[OriginalLabels](../replay/targets/OriginalLabels.leaninc)、[OriginalPeriod](../replay/targets/OriginalPeriod.leaninc)。

**统一下界。** 在 $[M,L]$ 计入新到达的每个整数。在 $[L,N_0]$ 对齐的每一整段用 J 和 I 得 $n\le4c(n)$，零倍 L 由 $0\in A_0$ 处理。此后完整周期跨配置无损拼接。不完整周期的损失可由 $mP\le n$ 吸收，故 $mn\le8mc(n)+2n$。每个新阶段的初段由上一阶段的右端点估计接起。对每个 $K\in\mathbb N$，所有 $n\ge M_{K+1}$ 都有
$$
Kn\le8Kc(n)+2n .
$$
详见 [OriginalBridge](../replay/targets/OriginalBridge.leaninc) 与 [OriginalTails](../replay/targets/OriginalTails.leaninc)。

固定 K 后令 n 足够大，再令 K 增长，得到下密度至少 $1/8$。取每阶段第一个配置的右端点，由上界得到反向不等式。又因为 $[M,L)\subseteq A_0\subseteq A_0+A_0$ 且 $M/L\to0$，上密度为 1。核查入口为 [objects741.py](../replay/objects741.py)，[45 次新增查询收据](../evidence/741-objects.json)与[可读输出](../evidence/741-objects.txt)分列。解析证明中任意多色的可达向量不在这 45 次查询的结论内。

## 4　认识论后果与一项限制

对只要一个“否”字的读者，两条构造都能反驳正下密度版。对要沿用其见证去反驳正自然密度版的读者，$A_0$ 连母集前提也不满足，X 则可直接使用。对允许在有限范围内修补原见证的读者，前两节给出了仍不可行的数学证据。允许无界地改造构造时，X 说明可以另建合格见证。由此，“能不能用”必须具体到允许替换的对象关系。上面的距离限制是用于测试的数学情形，不能擅自提升为所有作者都许下的义务。
