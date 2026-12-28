---
id: TP01-C741-P
type: primary-source-audit
subject: "第 741(i) 题下密度版的出处、移植、证明对象和依赖"
status: "两份固定源码在 Lean 4.33.1 重放并交叉核对，含独立标示的新增推论和干预"
depends_on: [TP01-C741, TP01-C741-L, TP01-C741-R, TP01-C741-X]
keywords: [数学认识论, 认识论依赖, 证明助手, 类型, 来源谱系, 证明重放, 见证同一性]
---

# 两处核验通过，为何不能记作两次发现

**可直接摘录。** 固定的 Pauzner 稿和署明来源的移植稿均证明第 741(i) 题的下密度版为假，所用集合对应相同。它们有明示的复用关系。ProofXiv 的条目指向后者。两次本地执行支持两个固定文件各能给出所述否定，不能把链接数当作独立来源数。两份文件也没有给出本文的完全加法基 X。

## 1　原文、记录和可重放声明

原始问题据 [Erdős 1994，第 263 页 §1.5](741.md)，未加限定的 density。这里按两个层次都用正下密度来读。自然数从零开始，同一加数可重复。令 $\ell(S)=\liminf_{n\to\infty}|S\cap[0,n)|/n$。问的是

$$
  Q(L):\quad \forall A\subseteq\mathbb N,\quad \ell(A+A)>0\ \Rightarrow\
  \exists T,O,\ A=T\mathbin{\dot\cup}O,\quad \ell(T+T)>0\ \land\ \ell(O+O)>0 .
$$

这里把正下密度作为当代明确列出的变体。上式为何构成一个值得核对的读法属于文本和数学实践判断。内核检查的是下表中的表达式。日期均按 UTC。

| 日期或版本 | 原始材料及锚点 | 可据以报告的事实 | 限制 |
|---|---|---|---|
| 2026-10-29 起 | [Formal Conjectures PR 7679](https://github.com/google-deepmind/formal-conjectures/pull/7679)，[元数据摘录](../evidence/741-records.json) | 链接一项形式反驳的题录修改提案。采集时状态为 open，头提交 `18ad83915ee25c212149910cb332f3b43e6ae3fa` | 不能说提案已经合并。提案分支头也不同于下列证明提交 |
| `aa88a549a5c17fce7cc97aef62949ebab69e2fb9` | [Ilia Pauzner，第 932–967 行](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L932-L967) | `Erdos741.erdos_741.variants.lower` 的类型为 $\neg Q(L)$。[第 374 行](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L374) 给出 `Erdos741.CounterexampleA` | 三处无关题录声明使用占位证明。不能笼统说全文件无占位 |
| 2026-11-27 10:56:40 | [Left to Solve PR 5190](https://github.com/lefttosolve2/open-math-agents/pull/5190)，合并提交 `4cf3c8a08f12430426461790190c76627c007abd` | [第 18–20 行](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/proofs/Erdos741.erdos_741.variants.lower.lean#L18-L20) 标注 Pauzner 来源与移植者。第 322 行在 `Erdos741.LowerDensityCounterexample` 中给出 `CounterexampleA`。[第 840 行](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/proofs/Erdos741.erdos_741.variants.lower.lean#L840) 是估计的一步，最终反驳在[第 864–896 行](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/proofs/Erdos741.erdos_741.variants.lower.lean#L864-L896)，名为 `OMA.disproof` | 合并记录不能代替本地核验。作者署名和工具使用据文件自述，未另做身份或生成史认证 |
| `9097e2f90e66d2f6244209cb1c07f7120d17ec53` | [移植所依赖的题录第 57 行](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/741.lean#L56-L60) | 这里 `Erdos741.erdos_741.variants.lower` 是正句 $Q(L)$，证明体为占位。移植末条取其类型，再证明该类型的否定 | 同一个全名在两个项目中指向互相否定的命题。单存全名仍不足以找回所证内容 |
| 2026-12-10 所列记录 | [ProofXiv](https://proofxiv.org/problems/erdos-problem-741-erdos-741-variants-lower) 指向 [Left to Solve 条目](https://lefttosolve.com/p/Erdos741.erdos_741.variants.lower) | 另一个检索入口 | 据此不能增计第三个证明或第三次独立检查 |

移植所用上游提交取自[合并时的目录](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/data/catalog.json)的 `meta.upstreamCommit`，并与[工具第 43 行](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/tools/oma.sh#L43)对照。核查了唯一题号、文件位置、行号和命题前缀。本地没有调用该项目的在线评判或投稿服务，未复原平台的内部检查日志。

## 2　原稿核验与相同对象

**固定来源。** 两个项目都写 Lean 4.33.1。Linux x86-64 编译器版本 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`。二者的 `lake-manifest.json` 相同，包括 Mathlib 的 `0df444a360eaa60ab8c11dca51a86af692955474` 等九个外部库。两个项目中的 `FormalConjecturesForMathlib` 和 `FormalConjecturesUtil` 目录 Git 树分别不同。外部依赖按相同提交共享并从源码构建，项目内编译输出各自隔离。[项目固定与目录证据](../evidence/native741/pins.json)、[工具链和哈希](../replay/native741-sources.json)。

**原样一词的范围。** 以完整文件为未改字节前缀，Pauzner 稿 52,710 字节，移植稿 49,347 字节。分别另取单文件模块名 `Source741` 和 `Port741`，附加 [目标查询及按前缀计数的重述](../replay/targets/Native741.leaninc)和[引用提取](../replay/targets/Boundary741.leaninc)。两边均未改用另一套导入，未增加心跳上限来通过原证明。此处复做指定文件及依赖，不等于复做远端 CI 的全部步骤。附加定义、查询程序、后续的对象比较与新结论都属于本研究。

| 检查项 | Pauzner 稿 | 移植稿 |
|---|---|---|
| 根声明及正下密度命题 | [9 项核查](../evidence/native741/origin.json)，[输出](../evidence/native741/origin.txt) | [9 项核查](../evidence/native741/port.json)，[输出](../evidence/native741/port.txt) |
| 另列的占位阳性对照 | `Erdos741.erdos_741.parts.i` 确含 `sorryAx`。全文件第 45、979、993 行有占位警告 | 进口题录 `Erdos741.erdos_741.variants.lower` 确含 `sorryAx`。移植稿本身只有模块说明的提示 |
| 将对方到集合为止的 31 个定义放入 `TP01.Compared`，保留原不可约标记，证明 `equal_objects` | [移植稿定义与本地原集合相等](../evidence/native741/origin-alignment.json) | [原稿定义与移植稿内集合相等](../evidence/native741/port-alignment.json) |
| 分别在两边导入原对象，重编分离证明 | [42 项](../evidence/native741/origin-analysis.json) | [42 项](../evidence/native741/port-analysis.json) |
| 用 `leanchecker` 按各自导入再次检查模块内的声明 | [成功记录](../evidence/native741/trace/origin-checker.json) | [成功记录](../evidence/native741/trace/port-checker.json) |

9 项分别覆盖根、集合、四个关键引理、密度换写、按计数的否定和指定集合的正下密度。被查目标只用 `propext`、`Classical.choice`、`Quot.sound` 的子集，阳性对照不算在内。`leanchecker` 复用同一个内核，未把已有导入全部从空环境重证。审查目标与公布文件中有无别处占位是两件事。

**复用路线。** [逐行比对](../evidence/741-lineage.json)在固定区段忽略空行、行首的 `--` 注释、行首分类及尾空格，各存 769 行。`RParam` 与 `getCfg` 差不可约标记，去掉这两处后相同。最终证明体的 32 行连空格一致。两份材料都通过对特殊数的选择迫使某色在指定尺度稀疏。署明来源、相同的验证对象与文字比对共同支持“有复用”。只用同名引理、同一命题或近似的文字不足以作出同等判断。

**同一个集合的极限。** 上表的 42 项属于 [本研究对原集合的推论](741-separation.md)，包括下密度恰为 $1/8$、上密度为 1、没有自然密度、存在任意长的空档以及有界挪移仍有空档。原稿给出的正下界 $3/256$ 本身不推出这些事实，更不推出全覆盖。完全加法基 [X](741-exact.md) 有另一份构造与证明。

## 3　从近似的文字走到受限的依赖图

**明确规定观测。** 以两份否定声明为根。对每个取到的常量，分别记下其类型、值以及归纳声明的构造子列表中直接出现的常量名集合。值包括可读的定理证明体和不透明值。每一类内同名只记一次。模块、名称、种类一并保存。该图没有记录参数的次序、局部变量、证明项的同一性、策略运行轨迹、编译器调用、物理设备或发现史。

[第一层脚本](../replay/targets/Boundary741.leaninc)在原检查文件内递归展开本地声明，遇到第一个已导入名字就停。[第二层脚本](../replay/targets/Trace741.leaninc)以普通导入重读编译结果，在 `env.checked.get` 中继续取出可达记录。遇到不认识的名字或不安全声明报错。读取 `c.value? true`，不调用公理查询作代替。另查公理时，Lean 4.33.1 对导入的声明可使用编译时已算好的公理表，见[工具链源码](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/Lean/Util/CollectAxioms.lean#L110-L157)。两条检查路径共享软件和输入，不能估作统计独立。

| 观测 | [原稿](../evidence/native741/trace/origin.json) | [移植稿](../evidence/native741/trace/port.json) |
|---|---:|---:|
| 本地记录 | 196 | 196 |
| 由本地直接用到的已导入名 | 786 | 790 |
| 这些名字来自的模块数 | 158 | 158 |
| 一直沿上述关系递归所得声明数，含根 | 12,647 | 12,630 |
| 有可达声明的模块数 | 490 | 490 |
| 区分类型、值、构造子三类的边数 | 275,631 | 275,058 |
| 可达的公理数 | 3 | 3 |

[重读器](../replay/trace741.py)交叉核对先后两次得到的本地记录与首批外部归属，检查每个节点从根可达，边的终点均在表内，无重复名字。图以 [原稿](../evidence/native741/trace/origin.jsonl.gz)和[移植稿](../evidence/native741/trace/port.jsonl.gz)两份 gzip 存储。每行数组依次为模块名、声明名、种类、类型用名、值用名和构造子。复算使用解压后的确定次序，避免把压缩软件差异当作证据变化。

**对齐有选择，故列出两次。** 只把根和公开命名空间换成同一标签而保留本地私有前缀时，[仅 92 个本地名字相合](../evidence/native741/frontiers-compared.json)。这主要反映模块私名的写法。进一步只对本地名删首部 `_private.<本模块>.0.`，把根的生成辅助名一并对齐，保留一切外部名，且拒绝重名碰撞。此时 196 个本地名字全对上。外部首层交集 781 个，原稿独有 5 个，移植稿独有 9 个。递归后[两图交集 12,628 个](../evidence/native741/control/summary.json)，原稿独有 19 个，移植稿独有 2 个。在共同节点上，11 条声明的值用名集合不同。其余受检查字段相符。这里说的是同一个观测规则下的逐项集合关系，未据此声称证明项本身定义相等。

[改变模块头的对照](../method/38-intervention.md)在固定数学文字下重现了首层差别。反过来，保留到每个声明的名字也会丢掉一次关键的参数交换，见 [T39](../method/39-order.md)。

## 4　如何报告共同见证

[联合核验](../replay/paired741.py)先在 4.33.1 下重编 26 个依赖模块。这套支持文件独立于两份原目标，只用标准库和相同的外部 Mathlib。随后在两种工程的各自目录内导入对应的原目标和这套支持文件。两份输出中都可直接查找 `TP01.Pair741.named_separation`：[原稿一侧](../evidence/native741/paired/origin.txt)，[移植一侧](../evidence/native741/paired/port.txt)。

令 `TP01.Pair741.A₀` 指本侧公开的 `CounterexampleA`。[联合声明模板](../replay/targets/Pair741.leaninc)把原来的全称反驳改写成 `origin_blocks`，直接对这个集合否认存在合格的二分。证明从假设该分割开始，复用移植稿第 868–896 行。对新集合 `TP01.Interfaces.X`，另查 `X_selfsum`、`X_forces_zero`、`X_partition` 和 `TP01.Pair741.X_blocks`。最终同一个结论还包含精确密度、抗有界移动、X 中存在距原集合任意远的项、单侧差集无限，以及两个集合不等。无需在两个没有互相导入的文件之间猜测末级名称指谁。

这里的适配值得把握。相对 4.27 代码，4.33.1 的支持文件在少数运算符后补了空格。生成的 `Design` 另导入 `Mathlib.Data.Fintype.Sets` 并为 `Picks` 明写局部的 `Subtype.fintype` 实例。原来自动推断在此版本不能通过。最终每种项目内均单独检查了 X 所需性质。[支持文件 120 次检查](../evidence/native741/paired/support.json)，两份联合文件各 61 次。没有断言不同版本里非计算性选择产生的每一个枚举都逐项相同。

**可核准的范围。** 这些结果给出同一版本内两对象的明确关系，且揭示了指称证据会在转交中怎样丢失。它们没有证明最早是谁发现了哪条引理，没有断言 X 是第一个完全反例，也没有仅凭被导入文件出现一个占位就撤销独立核验过的目标。
