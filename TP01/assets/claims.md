---
id: TP01-CLAIMS
type: claim-map
language: zh-CN
---

# 哪些判断可以复查

每条判断分开列出依据与适用范围。声明的链接指向保存的 Lean 输出，行数从 1 开始。公理表只能支持其中的形式部分。规范主张、文献解读和思想实验另看对应段落。文献键可在[书目](sources.md)中检索。

## TP01-K01　规范判断

在受众、异议范围和继续动作均固定且有依据时，允许无保留交付某一步，须有相容理由支持每一种已授权使用。

**范围**　不要求考察任意想象出来的误读。论证前提可拒绝，未把它等同于所有人的知识条件。

**论证**　[TP01-A2](../argument/answer.md)、[TP01-T1](../method/01-warrant.md)、[TP01-T9](../method/09-use.md)

**文献**　`hardwig85`、`moran05`、`owens06`、`williamson02`、`weiner05`、`group23`

- [`TP01.uniform_iff`](../evidence/lean-axioms.txt)　4.27.0　lean-axioms 第 3 行
- [`TP01.opposed_no_uniform`](../evidence/lean-axioms.txt)　4.27.0　lean-axioms 第 4 行
- [`TP01.Decision.one`](../evidence/lean-axioms.txt)　4.27.0　lean-axioms 第 190 行

## TP01-K02　理论比较

审查规格、区别陈述与证明忠实、按读法拆题均有明确先例。

**范围**　本文的进一步问题是同号时的对象复用与选取责任，未主张首先发现语义错配。

**论证**　[TP01-A1](../argument/dispute.md)、[TP01-A2](../argument/answer.md)

**文献**　`pollack97`、`duede25`、`vall26`、`corr26`、`eigner26`、`autoip26`、`refuto26`、`poiroux25`

## TP01-K03　形式推论

选择许可取决于同一可见记录中是否有共同可交付选项。

**范围**　若允许事后选择证明、背景变化或新约定，需要重新规定可用选项。

**论证**　[TP01-T9](../method/09-use.md)、[TP01-T10](../method/10-choice.md)

**文献**　`ciardelli17`、`ciardelli16`、`inq18`、`fervari17`

**材料**　[menus-results.json](../verification/menus-results.json)

- [`TP01.Decision.one`](../evidence/lean-axioms.txt)　4.27.0　lean-axioms 第 190 行
- [`TP01.Decision.menu`](../evidence/lean-axioms.txt)　4.27.0　lean-axioms 第 191 行
- [`TP01.Menus.coarsest_iff`](../evidence/lean-axioms.txt)　4.27.0　lean-axioms 第 205 行

## TP01-K04　可复查观察

两个 PDF 版次各有九个目标页面与链接对，指向八个路径。741(ii) 段落的落点为 12(ii)。

**范围**　固定仓库快照中的路径核对。不能投射到期刊补充材料、任意时间的 main 分支或作者意图。

**论证**　[TP01-C0](../cases/corpus.md)

**文献**　`apnv1`、`apnv2`、`science26`、`toledo`

**材料**　[corpus.json](../evidence/corpus.json)、[publication.json](../evidence/publication.json)

## TP01-K05　原文解释

741(i) 原段只写 density。自然与上密度均有解释依据，下密度按另列变体审查。

**范围**　三种口径未获相同历史权重。相邻段的习惯不能唯一反推其内心所指。

**论证**　[TP01-C741](../cases/741.md)

**文献**　`erdos94`、`apnv2`

**材料**　[publication.json](../evidence/publication.json)

## TP01-K06　公开重放

APN 固定提交中 741(i) 末项否定自然密度版。

**范围**　单靠这一条不能直接担保上密度的肯定句。

**论证**　[TP01-C741](../cases/741.md)、[TP01-C0](../cases/corpus.md)

**文献**　`apnv2`、`toledo`

- [`Erdos741.target_theorem_0`](../evidence/public/APN741N.txt)　4.27.0　APN741N 第 3543 行
- [`TP01.Replay.checkedN`](../evidence/public/APN741N.txt)　4.27.0　APN741N 第 3585 行

## TP01-K07　公开重放

另查的 Formal Conjectures 声明确认上密度版为是。

**范围**　与同文件其他占位声明分开。APN 的末条目标并未由这一证书改写。

**论证**　[TP01-C741](../cases/741.md)

**文献**　`apnv2`

- [`Erdos741.erdos_741.variants.upper`](../evidence/public/FC741U.txt)　4.27.0　FC741U 第 133 行
- [`TP01.Replay.checkedU`](../evidence/public/FC741U.txt)　4.27.0　FC741U 第 136 行
- [`TP01.Replay.checkedU`](../evidence/public/FC741UOnly.txt)　4.27.0　FC741UOnly 第 127 行

## TP01-K08　来源追踪

Pauzner 原文件与 Left To Solve 移植共享大量结构。ProofXiv 指向后者。

**范围**　三处展示不能加总为三份独立证明。文本比对不保证全部传递依赖等同。

**论证**　[TP01-C741-L](../cases/741-lower.md)、[TP01-C741-R](../cases/741-separation.md)

**材料**　[741-lineage.json](../evidence/741-lineage.json)、[741-records.json](../evidence/741-records.json)、[pins.json](../evidence/native741/pins.json)

- [`TP01.Compared.equal_objects`](../evidence/741-alignment427.txt)　4.27.0　741-alignment427 第 2 行

## TP01-K09　公开移植

Pauzner 下密度反例给出否定答案。

**范围**　此行是 4.27 环境下的兼容性重放。其原生构建另列，不由本行代替。

**论证**　[TP01-C741-L](../cases/741-lower.md)

- [`Erdos741.erdos_741.variants.lower`](../evidence/public/Pauzner741L.txt)　4.27.0　Pauzner741L 第 227 行
- [`TP01.Replay.checkedL741`](../evidence/public/Pauzner741L.txt)　4.27.0　Pauzner741L 第 230 行

## TP01-K10　本轮推导

锁定原集合 A₀。A₀+A₀ 的下密度恰为 1/8，上密度为 1。有限增补或任意一致有界的单向扰动不足以消除任意长的间隙。

**范围**　没有据此质疑该原件已满足的正下密度条件。

**论证**　[TP01-C741-R](../cases/741-separation.md)、[TP01-C741-L](../cases/741-lower.md)

- [`TP01.Original.exact_lower`](../evidence/741-objects.txt)　4.27.0　741-objects 第 298 行
- [`TP01.Original.exact_upper`](../evidence/741-objects.txt)　4.27.0　741-objects 第 300 行
- [`TP01.Original.no_density`](../evidence/741-objects.txt)　4.27.0　741-objects 第 302 行
- [`TP01.Original.unbounded_gaps`](../evidence/741-objects.txt)　4.27.0　741-objects 第 239 行
- [`TP01.Original.robust`](../evidence/741-objects.txt)　4.27.0　741-objects 第 247 行
- [`TP01.Original.X_far`](../evidence/741-objects.txt)　4.27.0　741-objects 第 306 行

## TP01-K11　本轮推导

另定义 X。X+X 等于全部自然数，任意两个不交子集至少一方自和下密度为零。

**范围**　此为在旧构造方法上更换对象后证明的主张。未声称从正下密度直接推出，未作世界优先权断言。

**论证**　[TP01-C741-X](../cases/741-exact.md)、[TP01-C741-R](../cases/741-separation.md)

**文献**　`nath16`、`bloom`

**材料**　[FCAPI.lean](../replay/FCAPI.lean)

- [`TP01.Interfaces.X`](../evidence/extensions.txt)　4.27.0　extensions 第 1219 行
- [`TP01.Interfaces.X_selfsum`](../evidence/extensions.txt)　4.27.0　extensions 第 1221 行
- [`TP01.Interfaces.X_forces_zero`](../evidence/extensions.txt)　4.27.0　extensions 第 1224 行
- [`TP01.Interfaces.X_partition`](../evidence/extensions.txt)　4.27.0　extensions 第 1227 行
- [`TP01.Interfaces.X_oscillates`](../evidence/extensions.txt)　4.27.0　extensions 第 1229 行

## TP01-K12　本轮推导

完全二阶加法基的三项障碍 N、L、G 恰好实现五行，即 L 推出 N 且 G。

**范围**　这里 N、L、G 表示各分割障碍。第 741(i) 题的普遍问句需另验母集前提。

**论证**　[TP01-C741-FIVE](../cases/741-five.md)、[TP01-C741-X](../cases/741-exact.md)、[TP01-C741-B](../cases/741-basis.md)

**文献**　`apssv26`、`apnv2`

- [`TP01.Witness.five_FC`](../evidence/extensions.txt)　4.27.0　extensions 第 1288 行
- [`TP01.Witness.roleS`](../evidence/extensions.txt)　4.27.0　extensions 第 1277 行
- [`TP01.Witness.roleX`](../evidence/extensions.txt)　4.27.0　extensions 第 350 行
- [`TP01.Witness.roleB`](../evidence/extensions.txt)　4.27.0　extensions 第 349 行
- [`TP01.Witness.roleZ`](../evidence/extensions.txt)　4.27.0　extensions 第 348 行
- [`TP01.Witness.role0`](../evidence/extensions.txt)　4.27.0　extensions 第 355 行

## TP01-K13　本轮推导

Z 与 X 的存在证明在 Lean 内定义相等，原见证的 N 用途取相反值。

**范围**　局限于只接收证明值的普通函数。看源码、文件名、语法或询问保管人都改变输入。

**论证**　[TP01-T11](../method/11-lean.md)、[TP01-C741-FIVE](../cases/741-five.md)

**文献**　`pollack97`、`verbeek16`

- [`TP01.Witness.checked_equality`](../evidence/extensions.txt)　4.27.0　extensions 第 382 行
- [`TP01.Witness.records_differ`](../evidence/extensions.txt)　4.27.0　extensions 第 384 行
- [`TP01.Witness.no_N`](../evidence/extensions.txt)　4.27.0　extensions 第 388 行
- [`TP01.Witness.keeping_data`](../evidence/extensions.txt)　4.27.0　extensions 第 389 行
- [`TP01.Erasure.accessible_iff`](../evidence/lean-axioms.txt)　4.27.0　lean-axioms 第 211 行

## TP01-K14　本轮推导

第 125 题中，含两个零次幂的母集下密度为零，可把否定答案传到任一固定正起点。

**范围**　仅无正自然密度的前提没有同样的普遍传递性。本文未裁决原题的上密度问。

**论证**　[TP01-C125](../cases/125.md)

**文献**　`burr96`、`apnv2`

- [`TP01.Replay.zeroL`](../evidence/public/APN125L.txt)　4.27.0　APN125L 第 1335 行
- [`TP01.Interfaces.lower_125`](../evidence/extensions.txt)　4.27.0　extensions 第 1263 行
- [`TP01.Interfaces.natural_125`](../evidence/extensions.txt)　4.27.0　extensions 第 1265 行
- [`TP01.Interfaces.transfer_125`](../evidence/extensions.txt)　4.27.0　extensions 第 1272 行

## TP01-K15　本轮推导

第 12(ii) 项可通过筛出真子集传递存在结论到 (i)。

**范围**　按 Lean 实数 liminf 的默认值，不能将增长过快的原件直接照用。改用扩充实数须另说明。

**论证**　[TP01-C12](../cases/12.md)、[TP01-T14](../method/14-transfer.md)、[TP01-T22](../method/22-readings.md)

**文献**　`erdos70`、`erdos75`、`apnv2`

- [`TP01.Replay.checked12B`](../evidence/public/APN12B.txt)　4.27.0　APN12B 第 1373 行
- [`TP01.Replay.changed12`](../evidence/public/APN12B.txt)　4.27.0　APN12B 第 1378 行
- [`TP01.Replay.from12B`](../evidence/public/APN12B.txt)　4.27.0　APN12B 第 1390 行

## TP01-K16　本轮推导

第 12(i) 项正文重建集合的归一化计数实数下极限为 1，附件 MyGoodSet 为 1/2。正文的 1/√2 下界不能填写到附件原例。

**范围**　重建到正式定义的文本对应另由读者检查，未认定附件承诺了该常数。

**论证**　[TP01-C12](../cases/12.md)、[TP01-T26](../method/26-named.md)、[TP01-T29](../method/29-two.md)

**文献**　`apnv2`、`hexagon12`

- [`TP01.PairedA.by_text`](../evidence/printed.txt)　4.27.0　printed 第 99 行
- [`TP01.PairedA.by_release`](../evidence/printed.txt)　4.27.0　printed 第 100 行
- [`TP01.PairedA.different`](../evidence/printed.txt)　4.27.0　printed 第 103 行
- [`TP01.PairedA.robust`](../evidence/printed.txt)　4.27.0　printed 第 104 行

## TP01-K17　本轮推导

第 12(ii) 项的参数选择可以导致同一文字路线下数值强度跨过附件阈值。

**范围**　比较特定名义参数和允许选择，不是对所有证明作无条件排序。

**论证**　[TP01-C12](../cases/12.md)、[TP01-T27](../method/27-choices.md)、[TP01-T28](../method/28-prefix.md)、[TP01-T30](../method/30-spheres.md)

**文献**　`apnv2`

**材料**　[sphere-example.json](../evidence/sphere-example.json)

- [`TP01.Sphere.separates`](../evidence/sphere.txt)　4.27.0　sphere 第 119 行
- [`TP01.Sphere.bracketed`](../evidence/sphere.txt)　4.27.0　sphere 第 120 行
- [`TP01.Sphere.no_rank`](../evidence/sphere.txt)　4.27.0　sphere 第 121 行

## TP01-K18　失败与修补

第 26 题登记项带占位。四月外链在锁定项目中原样编译失败，添加局部 Classical 后另版通过。

**范围**　原样、修补、五月及异项目诊断不得混为一次成功。

**论证**　[TP01-C26](../cases/26.md)、[TP01-T32](../method/32-literal.md)

**文献**　`erdos95`

**材料**　[26-registry.json](../evidence/26-registry.json)、[26-native-diagnostic.json](../evidence/26-native-diagnostic.json)、[26-controls.json](../evidence/26-controls.json)

- [`TP01.Text26.april_distinct`](../evidence/literal-april.txt)　4.27.0　literal-april 第 389 行
- [`TP01.Text26.read_target`](../evidence/literal-april.txt)　4.27.0　literal-april 第 426 行
- [`TP01.Text26.release_distinct`](../evidence/literal-apn.txt)　4.27.0　literal-apn 第 37 行

## TP01-K19　本轮推导

第 26 题的非零位移与含零位移要求有可实现的差别。

**范围**　句末声明，文件内可继续推出的命题，正文与原对象等同，须分开判断。

**论证**　[TP01-C26](../cases/26.md)、[TP01-T31](../method/31-shifts.md)

**文献**　`erdos95`、`apnv2`

- [`TP01.Shift.positive_and_zero`](../evidence/shifts.txt)　4.27.0　shifts 第 2351 行
- [`TP01.Shift.aug_zero`](../evidence/shifts.txt)　4.27.0　shifts 第 2327 行
- [`TP01.Shift.strong`](../evidence/shifts.txt)　4.27.0　shifts 第 2301 行
- [`TP01.Replay.sharper26`](../evidence/public/APN26T.txt)　4.27.0　APN26T 第 2837 行

## TP01-K20　条件性定理

Z、S、X 对 N、G、P 三个角色形成两两可共用一项而集体无公共项的真实表。

**范围**　复核时仅一处失误且未知位置，来源数、诚实范围均为模型设定。P 是存在正下密度好分割。

**论证**　[TP01-T33](../method/33-retest.md)、[TP01-C741-FIVE](../cases/741-five.md)

**文献**　`group23`、`damf24`

**材料**　[retests-results.json](../verification/retests-results.json)

- [`TP01.Review741.table`](../evidence/review.txt)　4.27.0　review 第 27 行
- [`TP01.Review741.pairs`](../evidence/review.txt)　4.27.0　review 第 29 行
- [`TP01.Review741.collective`](../evidence/review.txt)　4.27.0　review 第 30 行
- [`TP01.Review741.answer_one`](../evidence/review.txt)　4.27.0　review 第 32 行
- [`TP01.Review741.identify`](../evidence/review.txt)　4.27.0　review 第 33 行

## TP01-K21　条件性定理

n 个既有来源，补查任意二分，需 t 个真项。固定方案的阈值是 n+b≤(n−t)2^b，追问方案是 n+1≤(n−t)2^b。

**范围**　n 至少为 3，1≤t<n。计数仅指额外二元回答。原列及新增来源另见书面证法。

**论证**　[TP01-T34](../method/34-frontier.md)、[TP01-T33](../method/33-retest.md)

**文献**　`hamming50`、`wildon16`、`ellis08`

**材料**　[frontier-results.json](../verification/frontier-results.json)

- [`TP01.Consult.exact_cost`](../evidence/consult.txt)　4.27.0　consult 第 34 行
- [`TP01.Consult.adaptive_cost`](../evidence/consult.txt)　4.27.0　consult 第 55 行
- [`TP01.Consult.named`](../evidence/consult.txt)　4.27.0　consult 第 53 行

## TP01-K22　条件性定理

真条目由保管人选择。在排列对称模型下，首发与撤回后候选上限的联合条件为 P≤r·|M_k|。

**范围**　不适用于任意非对称历史关联或条目本身也不可信的场合。

**论证**　[TP01-T35](../method/35-disclosure.md)

**文献**　`hall35`、`simon24`、`kirk19`

**材料**　[disclosure-results.json](../verification/disclosure-results.json)

- [`TP01.Disclose.code_iff`](../evidence/disclosure.txt)　4.27.0　disclosure 第 8 行
- [`TP01.Disclose.plan_iff`](../evidence/disclosure.txt)　4.27.0　disclosure 第 13 行
- [`TP01.Disclose.neutral`](../evidence/disclosure.txt)　4.27.0　disclosure 第 26 行
- [`TP01.Disclose.threshold`](../evidence/disclosure.txt)　4.27.0　disclosure 第 27 行

## TP01-K23　本轮推导

五例的 N 列一格真值连同所选编号足以按约定恢复十张表。任一单格协议都无法保证不加初选标记的真实补充材料仍可解码。

**范围**　未要求虚构的保管人替现实机构负责。额外真话与同时抹去标记是两项变化。

**论证**　[TP01-T35](../method/35-disclosure.md)、[TP01-C741-FIVE](../cases/741-five.md)

**文献**　`kirk19`

**材料**　[disclosure-results.json](../verification/disclosure-results.json)

- [`TP01.OneCell.possible`](../evidence/disclosure741.txt)　4.27.0　disclosure741 第 6 行
- [`TP01.OneCell.clash`](../evidence/disclosure741.txt)　4.27.0　disclosure741 第 8 行
- [`TP01.OneCell.unstable`](../evidence/disclosure741.txt)　4.27.0　disclosure741 第 9 行
- [`TP01.OneCell.realize`](../evidence/disclosure741.txt)　4.27.0　disclosure741 第 32 行
- [`TP01.OneCell.onlyRows`](../evidence/disclosure741.txt)　4.27.0　disclosure741 第 33 行
- [`TP01.OneCell.checkable`](../evidence/disclosure741.txt)　4.27.0　disclosure741 第 34 行

## TP01-K24　未验证设想

同一事实材料改为三列对齐显示，可能改善同时接纳结论和拒绝错误归属的表现。

**范围**　只有预期检验功效。不含任何人类观察结果，未登记、未征募。

**论证**　[TP01-E1](../argument/experiment.md)

**文献**　`liao20`、`newcombe98`

**材料**　[stimuli.json](../argument/stimuli.json)、[design-results.json](../verification/design-results.json)

## TP01-K25　一般判据

若两方必须凭所见填同一项，应在任一方不可区分所连成的每个分量中有共同可用的选项。

**范围**　适用于给定情形、固定许可和可预先约定的规则。无限空间里的选择未必可计算。

**论证**　[TP01-T36](../method/36-joint.md)、[TP01-A2](../argument/answer.md)、[TP01-A1](../argument/dispute.md)

**文献**　`gk73`、`hm90`、`moses16`、`group23`

- [`TP01.Joint.agreement`](../evidence/joint741.txt)　4.27.0　joint741 第 5 行
- [`TP01.Joint.colouring`](../evidence/joint741.txt)　4.27.0　joint741 第 6 行
- [`TP01.Joint.sender`](../evidence/joint741.txt)　4.27.0　joint741 第 8 行

## TP01-K26　反例与修复

两份清单各从 B⁺ 与 X 选，机构知道清单相交。单向传话仍可能不能共同指认，编辑汇总后广播一位或双方各发一位即可保证。

**范围**　清单权限和通信条件是假设。基的性质和两种协议的成败有形式证明。

**论证**　[TP01-T36](../method/36-joint.md)、[TP01-C741-FIVE](../cases/741-five.md)、[TP01-A2](../argument/answer.md)

**文献**　`hm90`、`group23`

**材料**　[exchange-results.json](../verification/exchange-results.json)

- [`TP01.Shared.facts`](../evidence/joint741.txt)　4.27.0　joint741 第 29 行
- [`TP01.Shared.different`](../evidence/joint741.txt)　4.27.0　joint741 第 30 行
- [`TP01.Shared.local_use`](../evidence/joint741.txt)　4.27.0　joint741 第 31 行
- [`TP01.Shared.pooled`](../evidence/joint741.txt)　4.27.0　joint741 第 33 行
- [`TP01.Shared.no_left_msg`](../evidence/joint741.txt)　4.27.0　joint741 第 39 行
- [`TP01.Shared.no_right_msg`](../evidence/joint741.txt)　4.27.0　joint741 第 40 行
- [`TP01.Shared.editor`](../evidence/joint741.txt)　4.27.0　joint741 第 41 行
- [`TP01.Shared.exchange`](../evidence/joint741.txt)　4.27.0　joint741 第 42 行

## TP01-K27　通信下界

同时发标记、任意相交清单、各自输出同一准用物的任务中，p+q 至少为 2^k，双方各 2^(k−1) 种标记足够。

**范围**　p 与 q 是可分辨的标记数。并不直接表示预期通信长度或现实审稿成本。

**论证**　[TP01-T37](../method/37-exchange.md)、[TP01-T36](../method/36-joint.md)

**文献**　`gav20`、`gk73`

**材料**　[menu-certificates.json](../verification/menu-certificates.json)

- [`TP01.Exchange.nested`](../evidence/joint.txt)　4.27.0　joint 第 3 行
- [`TP01.Exchange.collision`](../evidence/joint.txt)　4.27.0　joint 第 4 行
- [`TP01.Exchange.total`](../evidence/joint.txt)　4.27.0　joint 第 8 行
- [`TP01.Exchange.omitted`](../evidence/joint.txt)　4.27.0　joint 第 9 行
- [`TP01.Exchange.symbols`](../evidence/joint.txt)　4.27.0　joint 第 10 行

## TP01-K28　五对象精确界

同时交付五种可复用对象时，若甲至多有 10 或 11 种标记，乙分别至少要 27 或 23 种。两个界都可实现。

**范围**　范围指任意相交的两张可用清单。强化下界经 Lean 检查，非均衡方案用独立程序核验。

**论证**　[TP01-T37](../method/37-exchange.md)、[TP01-C741-FIVE](../cases/741-five.md)

**文献**　`gav20`

**材料**　[exchange-results.json](../verification/exchange-results.json)、[menu-certificates.json](../verification/menu-certificates.json)

- [`TP01.Exchange.Five.pair_end`](../evidence/joint.txt)　4.27.0　joint 第 20 行
- [`TP01.Exchange.Five.triple_singleton`](../evidence/joint.txt)　4.27.0　joint 第 21 行
- [`TP01.Exchange.Five.bound_ten`](../evidence/joint.txt)　4.27.0　joint 第 37 行
- [`TP01.Exchange.Five.bound_eleven`](../evidence/joint.txt)　4.27.0　joint 第 38 行

## TP01-K29　原稿与移植

两份固定源码分别在 4.33.1 导出下密度版的否定。移植所用题录的同名正句另查确含占位。

**范围**　PR 的合并、静态题录和独立发现不能互相替代。题录是阳性对照，不计入通过项。

**论证**　[TP01-C741-P](../cases/741-provenance.md)、[TP01-C741](../cases/741.md)

**文献**　`erdos94`、`leanax`

**材料**　[741-records.json](../evidence/741-records.json)、[pins.json](../evidence/native741/pins.json)、[741-lineage.json](../evidence/741-lineage.json)

- [`Erdos741.erdos_741.variants.lower`](../evidence/native741/origin.txt)　4.33.1　origin 第 8 行
- [`TP01.Native.verified`](../evidence/native741/origin.txt)　4.33.1　origin 第 17 行
- [`OMA.disproof`](../evidence/native741/port.txt)　4.33.1　port 第 8 行
- [`TP01.Native.verified`](../evidence/native741/port.txt)　4.33.1　port 第 21 行
- [`Erdos741.erdos_741.variants.lower`](../evidence/native741/port.txt)　占位对照　port 第 27 行

## TP01-K30　共同环境中的对象

把对方的 31 个定义放到相同导入下，两边均能核对原集合相等。另在各自环境核对精确下密度 1/8、上密度 1 及有界移动障碍。

**范围**　相等判断在共同解释环境内，不能拿来说明全部引用图或生成史相同。

**论证**　[TP01-C741-P](../cases/741-provenance.md)、[TP01-C741-R](../cases/741-separation.md)

**材料**　[origin.json](../evidence/native741/trace/origin.json)、[port.json](../evidence/native741/trace/port.json)

- [`TP01.Compared.equal_objects`](../evidence/native741/origin-alignment.txt)　4.33.1　origin-alignment 第 5 行
- [`TP01.Compared.equal_objects`](../evidence/native741/port-alignment.txt)　4.33.1　port-alignment 第 5 行
- [`TP01.Original.exact_lower`](../evidence/native741/origin-analysis.txt)　4.33.1　origin-analysis 第 54 行
- [`TP01.Original.exact_upper`](../evidence/native741/origin-analysis.txt)　4.33.1　origin-analysis 第 56 行
- [`TP01.Original.robust`](../evidence/native741/origin-analysis.txt)　4.33.1　origin-analysis 第 16 行
- [`TP01.Original.no_density`](../evidence/native741/port-analysis.txt)　4.33.1　port-analysis 第 58 行
- [`TP01.Original.unbounded_gaps`](../evidence/native741/port-analysis.txt)　4.33.1　port-analysis 第 10 行

## TP01-K31　不同对象的联合声明

A₀ 和 X 均阻断两色自和同有正下密度。A₀ 的自和没有自然密度，X 的自和覆盖全部自然数。X 中有成员离 A₀ 任意远。

**范围**　每套导入内同一条命名声明给出并列结论。未假定不同 Lean 版本的每项选择相同。

**论证**　[TP01-C741-P](../cases/741-provenance.md)、[TP01-C741-R](../cases/741-separation.md)、[TP01-C741-X](../cases/741-exact.md)

**文献**　`bloom`

**材料**　[support.json](../evidence/native741/paired/support.json)、[Pair741.leaninc](../replay/targets/Pair741.leaninc)

- [`TP01.Pair741.named_separation`](../evidence/native741/paired/origin.txt)　4.33.1　origin 第 118 行
- [`TP01.Pair741.origin_blocks`](../evidence/native741/paired/origin.txt)　4.33.1　origin 第 105 行
- [`TP01.Pair741.X_blocks`](../evidence/native741/paired/origin.txt)　4.33.1　origin 第 107 行
- [`TP01.Pair741.named_separation`](../evidence/native741/paired/port.txt)　4.33.1　port 第 118 行
- [`TP01.Interfaces.X_selfsum`](../evidence/native741/paired/port.txt)　4.33.1　port 第 5 行
- [`TP01.Interfaces.X_forces_zero`](../evidence/native741/paired/port.txt)　4.33.1　port 第 8 行
- [`TP01.Interfaces.X_partition`](../evidence/native741/paired/port.txt)　4.33.1　port 第 11 行
- [`TP01.Original.X_far`](../evidence/native741/paired/port.txt)　4.33.1　port 第 97 行

## TP01-K32　类型与前提

删除题录模块，把同一正句作为局部变量的类型，离开局部环境仍可直接给出无前提的否定。换成上密度时原证明体失效，另一个肯定证明通过。

**范围**　单次编译错误本身不排除数学可能性。上密度肯定项另有依据。修改的文件均按对照报告。

**论证**　[TP01-T38](../method/38-intervention.md)、[TP01-C741-P](../cases/741-provenance.md)

**文献**　`alama12`、`leanmods`

**材料**　[switched.txt](../evidence/native741/control/switched.txt)、[upper.json](../evidence/native741/control/upper.json)

- [`OMA.disproof`](../evidence/native741/control/port-module.txt)　4.33.1　port-module 第 5 行
- [`TP01.Scoped.direct`](../evidence/native741/control/port-module.txt)　4.33.1　port-module 第 10 行
- [`OMA.switched`](../evidence/native741/control/matching.txt)　4.33.1　matching 第 1 行
- [`TP01.Upper.solved`](../evidence/native741/control/upper.txt)　4.33.1　upper 第 63 行

## TP01-K33　导入的干预

固定数学文字、工程和原集合，只把整数序模块的 import 改成 import all，可重现两原件首层图的差别。

**范围**　对比的对象为本地用名表及首次进入导入的边界。没有据此把全部表达式、技术环境或作者贡献等同。

**论证**　[TP01-T38](../method/38-intervention.md)、[TP01-C741-P](../cases/741-provenance.md)

**文献**　`alama12`、`leanmods`、`leanax`

**材料**　[summary.json](../evidence/native741/control/summary.json)、[intervene741.py](../replay/intervene741.py)

- [`OMA.disproof`](../evidence/native741/control/port-regular.txt)　4.33.1　port-regular 第 7 行
- [`TP01.Scoped.direct`](../evidence/native741/control/port-regular.txt)　4.33.1　port-regular 第 12 行
- [`OMA.disproof`](../evidence/native741/control/port-all.txt)　4.33.1　port-all 第 7 行
- [`TP01.Scoped.direct`](../evidence/native741/control/port-all.txt)　4.33.1　port-all 第 12 行
- [`TP01.Compared.equal_objects`](../evidence/native741/control/object-port-regular.txt)　4.33.1　object-port-regular 第 2 行
- [`TP01.Compared.equal_objects`](../evidence/native741/control/object-port-all.txt)　4.33.1　object-port-all 第 2 行

## TP01-K34　反向检验

对同一对已核对象交换严格包含的提问次序。两次的 7,345 个可达声明及 134,904 条带类别的边逐项相同，所问关系一真一假。

**范围**　新设对照文件。两条等价定理都真。按类型、值、构造子分别记录用名集合，未记参数次序。保留有序表达式可以区分。

**论证**　[TP01-T39](../method/39-order.md)、[TP01-T38](../method/38-intervention.md)、[TP01-C741-P](../cases/741-provenance.md)

**文献**　`tw24`、`g2t24`

**材料**　[forward.json](../evidence/native741/order/forward.json)、[reverse.json](../evidence/native741/order/reverse.json)、[order741.py](../replay/order741.py)

- [`TP01.Citation.strict`](../evidence/native741/order/base.txt)　4.33.1　base 第 1 行
- [`TP01.Citation.reversed`](../evidence/native741/order/base.txt)　4.33.1　base 第 2 行
- [`TP01.Citation.comparison`](../evidence/native741/order/base.txt)　4.33.1　base 第 3 行
- [`TP01.Citation.no_readout`](../evidence/native741/order/base.txt)　4.33.1　base 第 4 行
- [`TP01.Citation.answer`](../evidence/native741/order/forward.txt)　4.33.1　forward 第 3 行
- [`TP01.Citation.answer`](../evidence/native741/order/reverse.txt)　4.33.1　reverse 第 3 行

## TP01-K35　指称与权限

对所有准用清单，以对象选择代替本地名称查找而保持可行性，恰须能指定任一固定对象，且成功共指的结果在任一岗所见相同的情形间保持不变。

**范围**　比较所有清单。若只可逐项收紧既有清单，改用结果表包含判据。数学规则存在不等于当事人知道怎样实施。

**论证**　[TP01-T40](../method/40-naming.md)、[TP01-T36](../method/36-joint.md)、[TP01-C741-P](../cases/741-provenance.md)、[TP01-A2](../argument/answer.md)

**文献**　`names18`、`nzt26`、`gk73`

**材料**　[Naming.lean](../verification/Naming.lean)、[naming.json](../evidence/naming.json)

- [`TP01.Naming.refinements`](../evidence/naming.txt)　4.27.0　naming 第 2 行
- [`TP01.Naming.forward`](../evidence/naming.txt)　4.27.0　naming 第 6 行
- [`TP01.Naming.reverse`](../evidence/naming.txt)　4.27.0　naming 第 7 行
- [`TP01.Naming.replacement`](../evidence/naming.txt)　4.27.0　naming 第 8 行
- [`TP01.Naming.no_alias_iff`](../evidence/naming.txt)　4.27.0　naming 第 10 行

## TP01-K36　可执行的反例

对 B⁺ 与 X，可以安排两个方向各自失效。只在一个岗位保留可变别名，也可以完全不影响两种委托的可行性。

**范围**　指称对象及其 N、G、L 性质直接导入。菜单、查找与授权方式为思想实验。穷举频次不能当成实践中的失效率。

**论证**　[TP01-T40](../method/40-naming.md)、[TP01-T36](../method/36-joint.md)、[TP01-C741-P](../cases/741-provenance.md)、[TP01-A2](../argument/answer.md)

**文献**　`perm16`、`partial16`、`names18`

**材料**　[Commands741.lean](../replay/Commands741.lean)、[naming-examples.json](../evidence/naming-examples.json)、[naming_examples.py](../verification/naming_examples.py)

- [`TP01.Commands.distinguish`](../evidence/naming.txt)　4.27.0　naming 第 34 行
- [`TP01.Commands.full_menu`](../evidence/naming.txt)　4.27.0　naming 第 36 行
- [`TP01.Commands.same_object`](../evidence/naming.txt)　4.27.0　naming 第 38 行
- [`TP01.Commands.no_slots`](../evidence/naming.txt)　4.27.0　naming 第 39 行
- [`TP01.Commands.hint`](../evidence/naming.txt)　4.27.0　naming 第 40 行
- [`TP01.Commands.stable_names`](../evidence/naming.txt)　4.27.0　naming 第 41 行
- [`TP01.Commands.use_current`](../evidence/naming.txt)　4.27.0　naming 第 42 行
- [`TP01.Commands.cannot_select`](../evidence/naming.txt)　4.27.0　naming 第 43 行
- [`TP01.Commands.one_alias_enough_to_keep`](../evidence/naming.txt)　4.27.0　naming 第 45 行
