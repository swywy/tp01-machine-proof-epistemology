---
id: TP01-T25
type: theorem-with-proof
subject: "固定整数端点与有限程序"
depends_on: [TP01-T15, TP01-T20, TP01-T23, TP01-T24]
status: "Lean 4.27，主声明 TP01.Size.EndCode.demand2、TP01.Replay.programs12"
keywords: [原始递归, 算术层级, 有限表示, 极限可计算性, 证明证书]
---

# 不靠不可描述的对象，阈值 2 仍会出问题

[T24](24-reports.md) 中关于标签值域的定理以任意实参数和不可数对象类为前提。批评者完全可以拒绝把它搬到有限程序上。这里采用另一种测试。每个输入是一个有限代码。成员函数能以原始递归过程统一判定。接收方知道该程序的说明、实际输入和精确的背景资料。所问弱下界只有一个，常数 **2**。

## 1　精确的结论

取 [T20](20-effective.md) 由固定素数和余类条件给出的原始递归集合 $U_0$，再取同节的临界集合 $A=\mathrm{high}(U_0)$。它满足 P、E 和 $L_A(c)\leftrightarrow c\ge1/2$。记自然数初段长度为 m。允许的输入族 $x\mapsto B_x$ 须符合以下条件。

1. $B_x\subseteq A$ 且满足 P。所有 $B_x$ 和 A 有同一个完整比较表 T，前 m 个成员判断与 A 相同。
2. 每个 $B_x$ 的 E 为假，实数下极限正好是 2。对每个实数 $q\ne2$，下界 $H_{B_x}(q)$ 成立当且仅当 $q<2$。
3. 谓词 $(x,k)\mapsto[k\in B_x]$ **联合原始递归**。这里使用 Mathlib 的 `Primcodable` 输入类型和 `PrimrecPred`。特别允许自然数和部分递归程序代码。

> **定理 T25。** 对每个固定 m，能写成 $f(x)\leftrightarrow H_{B_x}(2)$ 的判定问题，恰好是能写成 $\exists i\,\forall j\,Q(x,i,j)$ 且 Q 原始递归的判定问题。存在一个固定族，使肯定、否定输入集均不可递归枚举，且不存在一列统一可计算的二值猜测在每个输入上最终稳定到正确答案。两层逐点稳定判断则足够，最内层可由原始递归谓词给出。

[Represent](../replay/finite/Represent.lean) 中的 `exact_class` 给出双向刻画。实际对角例的加强版甚至允许一次猜测的正答关系是递归可枚举的。量词顺序是先固定背景和前缀长度，再得到统一处理全部输入的族。没有宣称从任意给定的合法程序都能自动识别背景、求出适当的初始常数或合成这套族。

## 2　上界只要整数算术

对 $n\ge1$，
$$
r_{B_x}(n)\ge2 \quad\Longleftrightarrow\quad 4n\le |B_x\cap[1,n]|^2 .
$$
原始递归求前 n 项的计数即可。把 n 写成 $i+1+j$，得到所需的 $\exists i\,\forall j$ 形式。对给定的 Q，先只考虑前 a 个 i 与前 b 个 j，询问是否有某个 $i<a$ 在所有 $j<b$ 上通过。固定 a 而 b 趋向无穷时，只有有限多个 i，每个失败者的反例终会被纳入。结果最终稳定。再让 a 趋向无穷就得到存在性答案。这是 [TwoGuesses](../replay/finite/TwoGuesses.lean) 的 `two`。对角线地令 $a=b$ 不具备这种保证。

## 3　把任意这样的问句放进同一组数论约束

[T23](23-endpoint.md) 初看有两处使用无限选择。把它们变成代码时，需要分别给出终止界。

**基础计数。** 取配额 $t(n)=\lfloor2\sqrt n\rfloor+1=\lfloor\sqrt{4n}\rfloor+1$。因 E，$a(n)-t(n)$ 从某处起至少为 $\lfloor\sqrt n\rfloor$。这保证从 n 开始的未来最小余量在
$$
n\le j<\max(L,(n+1)^2)
$$
内达到。这里 L 取充分大的固定值。理由是 n 处余量不超过 n，而上界以后的余量至少为 $n+1$。取自然数截断减法也适用。于是按 [T20](20-effective.md) 的有界查找，筛选、初始回填和参考集 C 的成员测试均原始递归。详见 [BudgetTwo](../replay/finite/BudgetTwo.lean)。

**接触点。** 令 $D=R+2$，K、R 同 T23。第 i 个接触点的起搜位置定为
$$
b_i=(K+i+R+3)^2.
$$
在 $b_i\le j\le \max(L,(b_i+1)^2)$ 内搜索一个 $c(j)\le t(j)+R$ 的 j。上一步的最小余量位置保证这样的 j 存在。又因 $c(j)\ge2\sqrt j$ 且 $c(K+i)\le K+i$，有 $c(j)\ge c(K+i)+D$。取符合条件的最大 j 即可。这里 $c(j)$ 记 C 的计数。见 [Schedule](../replay/finite/Schedule.lean)。

**临时亏量。** T23 的最大值在第 n 个位置只需检查 $i\le n$。位置、各个计数及正部均可以自然数运算得到。新集合的成员测试只用相邻两处的计数与亏量，0 的成员状态单列。见 [FiniteWindow](../replay/finite/FiniteWindow.lean) 与 [FiniteOutput](../replay/finite/FiniteOutput.lean)。

**输入信号。** 对每个 $j\le s$，若前 $j+1$ 个提议 $i\le j$ 都已在 $k\le s$ 中出现 $\neg Q(x,i,k)$，记这个开头在 s 阶段淘汰。某个这样的开头在 s 首次淘汰，就触发信号。每个判断只用有界量词。由 [FiniteSignal](../replay/finite/FiniteSignal.lean)，触发最终停止当且仅当 $\exists i\,\forall j\,Q(x,i,j)$。将其送入亏量构造，恰好改变临界端点的答案。至此证明反向包含。

## 4　不是每个有限代码都容许靠一次不断修正获得答案

令 e 既可作输入，又可作部分递归程序。把 $(e,t)$ 编成一个自然数。定义
$$
D(e)\iff\exists M\,\forall k\,\forall t<k\,
  [t<M\ \lor\ \mathrm{eval}_k(e,\langle e,t\rangle)\text{ 尚未返回结果}].
$$
有界模拟 $\mathrm{eval}_k$ 原始递归。最后一个有界全称量词收进 Q 后，D 属于上节确定的类。它的含义是从某个 t 起，e 在自己的第 t 个输入上都永不返回。任意一次真实返回都能被足够大的 k 看到，模拟返回过的结果会保持。

假设有猜测谓词 $G(e,t)$，其正答关系递归可枚举，且对每个 e 最终与 $D(e)$ 一致。取一个恰在 G 为真时返回的程序 d。于是
$$
D(d)\iff G(d,t)\text{ 最终为假}.
$$
若 $D(d)$ 为真，G 最终又要为真，矛盾。若 $D(d)$ 为假，G 最终为假，反而得到 $D(d)$。因此这种猜测不存在。每个递归可枚举谓词及其补集都可用有界模拟给出最终正确的可计算猜测，所以 D 和其补集均不可递归枚举。见 [DiagEnd](../replay/finite/DiagEnd.lean) 与 [TwoGuesses](../replay/finite/TwoGuesses.lean)。

## 5　这对机器证明有什么约束

假定某给定审核渠道允许提交有限字符串，能机械检查字符串是否为输入 e 的合格肯定证书，且对所有真实肯定实例至少存在一个这种证书，对所有否定实例都绝不通过。遍历字符串就会枚举全部肯定实例，与上面的例子矛盾。反向证书也一样。这是从定理到审查流程的**条件推论**，要求表示统一、检查可有效执行、健全且覆盖全部相应实例。它不针对单个给定实例的可证性，不说明现行系统无法处理某个具体定理，也不要求怀疑一份已经在约定公理下通过的证明。

这里还需防止另一个误读。A 和各 $B_x$ 都是有限可描述的。纸面上给出程序或代码，的确可以唯一标识该集合。**能标识、给定 k 能查成员、能对全部 k 的尾部给出可靠结论**，是三个不同的任务。这也解释了为什么更细致的出处记录有实际价值，却没有因此变成通用判断程序。

[FiniteVerdict](../replay/finite/FiniteVerdict.lean) 的 `certificate` 合并各项结论。[公开接合](../replay/targets/Finite12.leaninc) 调用 `concrete12` 中的算术证明，未借用 APN 原文件的尺度选择或最终存在性定理。重放使用 [finite_check.py](../replay/finite_check.py)，收据见 [finite.json](../evidence/finite.json)。
