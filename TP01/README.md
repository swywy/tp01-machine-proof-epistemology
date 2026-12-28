---
id: TP01-START
type: research-package
title: "机器证明何以支持对原题的回答"
language: zh-CN
subject: "AI 生成的形式证明能把什么判断交给下一位研究者"
status: "第一轮限定问题结题，2026-12-28，中文研究稿，未送外审"
related: [TP01-A2, TP01-C741-P, TP01-C741-X, TP01-T40]
keywords: [技术哲学, 数学认识论, 人工智能, Lean, 认识论依赖, 见证同一性, 共同指称]
---

# 机器证明何以支持对原题的回答

**研究结论。** 一份题录允许读者省去某项核查，就得承担这项核查。若它向有不同读法的读者交付同一步推断，且承诺防范一组已说明的异议，须对每一种获准的继续使用都有相容依据。要是只能转交一个当前可用的例子，就不能再保证原附件里的同一个例子也可用。

[阅读 32 页报告](report/TP01.pdf)　·　[可缩放正文](report/TP01.html)　·　[研究日志](research-log.md)　·　[复核步骤](REPRODUCE.md)

## 怎样进入档案

| 想检验的判断 | 最短路径 |
|---|---|
| 为什么一个正确证明也可能不足以支持题录的承诺 | [规范论证与七项反对意见](argument/answer.md) · [与现有工作对照](argument/dispute.md) |
| 原题到底怎么写，哪一份证明回答哪一问 | [原刊及口径](cases/741.md) · [预印本链接逐项对照](cases/corpus.md) · [原稿与移植](cases/741-provenance.md) |
| 能不能用同一个反例 | [五种组合](cases/741-five.md) · [集合 X 的定义与证明](cases/741-exact.md) · [为何有限补点不能补救原例](cases/741-separation.md) |
| 名称、对象与实际分工为什么会改变结果 | [具名选择](method/36-joint.md) · [两种交付何时等价](method/40-naming.md) · [两个有序问题共用一张声明图](method/39-order.md) |
| 换一个集合后结论能否继续成立 | [第 125 题](cases/125.md) · [第 12 题](cases/12.md) · [第 26 题](cases/26.md) |
| 是否已经观察到人更容易答对 | [拟议实验](argument/experiment.md)。没有参与者，功效表是设计计算 |
| 怎么验证原始输出 | [复做说明](REPRODUCE.md) · [构建与对照](evidence/reproduction.json) · [归属](NOTICE.txt) |

**解压后使用。** 浏览器打开 `assets/TP01-reader.html`，按 K31、`X_selfsum` 或作者名检索。判断、反驳条件、文献和对应的日志摘录可以互相跳转。`assets/TP01-lab.html` 用来改动读法、交付要求和复核安排。两页均为自含页面，无网络请求。点击文献和仓库外链才会访问外部网站。若不能运行本地脚本，可直接读[目录](assets/contents.md)、[判断表](assets/claims.md)、[核读书目](assets/sources.md)。Markdown 中的相对路径以各文件所在位置为基准。

## 第 741(i) 题可以怎样引用

Erdős 1994 年原刊第 263 页 §1.5 询问，若 A 的自和有正密度，能否把 A 完整分为互不相交的两部分，使两边的自和都有正密度。这里允许同一加数用两次。自然数含零。下表每行在前件和后件使用同一密度。三行的历史依据强弱不同。

| 读法 | 答复 | 可追溯的声明 | 对象与界限 |
|---|---|---|---|
| 正自然密度 N | 否 | [Nexus 0647711a…](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_741.parts.i.lean#L1486-L1504) 的 `Erdos741.target_theorem_0` | S 是反例，却可分出两色自和均有正下密度 |
| 正下密度 L | 否 | [Pauzner aa88a549…](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L932-L967) 的 `Erdos741.erdos_741.variants.lower` | A₀ 的自和下密度恰为 1/8，上密度为 1。两项精确值为本项目另证。它没有自然密度 |
| 正上密度 U | 是 | [题库 9d492049…](https://github.com/google-deepmind/formal-conjectures/blob/9d492049e42167b0d2fd58a9e91da3bf160172b5/FormalConjectures/ErdosProblems/741.lean#L228-L238) 的[隔离检查](evidence/public/FC741UOnly.json)所列 `Erdos741.erdos_741.variants.upper` | 对每个合格母集给存在分割的结论。版本和原链接见报告第 4 至 6 页 |

[Formal Conjectures #7679](https://github.com/google-deepmind/formal-conjectures/pull/7679) 在核查时仍开放。[Left to Solve #5190](https://github.com/lefttosolve2/open-math-agents/pull/5190) 已于 2026-11-27 合并。其[移植末条](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/proofs/Erdos741.erdos_741.variants.lower.lean#L864-L896)为 `OMA.disproof`。[ProofXiv](https://proofxiv.org/problems/erdos-problem-741-erdos-741-variants-lower) 指向这项记录。复用关系、集合相等、两次执行和完整的依赖相等是四种判断，已有证据只支持前三种。所提取的两张可达用名图有差异。

**本项目另造的 X。** [直接接口](replay/FCAPI.lean)中的 `TP01.Interfaces.X` 是 `TP01.Exact.CounterexampleA` 的缩写。`X_selfsum` 给出 $X+X=\mathbb N$，`X_forces_zero` 证明任意两个不交子集至少一方自和下密度为零，`X_partition` 是二分特例。这个 X 同时可用于 N、L 和有界间隙障碍。它汲取已有配置与数位方法。没有从 A₀ 的正下密度结论推出完全覆盖，也不声称历史优先权。

[同一声明内的比较](replay/targets/Pair741.leaninc)名为 `TP01.Pair741.named_separation`。在 [4.33.1 原稿](evidence/native741/paired/origin.txt)和[移植环境](evidence/native741/paired/port.txt)均可查。两处给出 A₀、X 的精确分离、分割障碍以及有界挪移仍不能修复的范围。

## 结题边界

本轮在[列明的制度与证据前提](argument/answer.md)下回答了无保留转交资格问题。单一签发点有交集判据。两岗要直接选同一个对象有分量判据。两岗只能填写本地指令时，须检验指令能否指定目标、共指结果能否保持，或直接检查这次委托的可行性。具体反例及相应数学断言可复查。

仍开放的是读法的普遍选择标准、历史作者的唯一原意、这些制度理由是否在其他认识论立场下仍有约束力、真实读者使用效果，以及机器主体能否拥有数学知识等更广问题。两篇论文的版次、某一环境中的编译成败、出现同名命令与作者身份均须逐项分开。没有依据本项目判定谁最先发现了哪一证明。

## 数据入口

`assets/notes.jsonl` 逐篇给出 YAML 元数据、路径与内容散列。`claims.jsonl` 逐项给出论证类别、范围、引用键和日志位置。`sources.jsonl` 另记版本、页节、核读强度与用途。`proofs.jsonl` 记录每次公理查询的工程输出、行号、角色与 Lean 版本。`TP01.bib`、`TP01.csl.json` 可供文献工具导入。编号是包内引用键。不得把文献条数、程序组合数、文件数或核验次数解释成独立发现数。

归档提供代码、声明输出和有范围的证据记录。未附第三方论文全文、完整外部代码库、编译器或预编译 Mathlib。`MANIFEST.sha256` 可校验包内文件是否与整理时一致。散列不替代来源鉴定、内核执行或学术评审。
