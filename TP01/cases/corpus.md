---
id: TP01-C0
type: bounded-corpus-audit
subject: "两版预印本与固定发布目录的逐项核对"
keywords: [外链, 题面, 读法, 自动形式化, 机器验证, 原始文献]
coverage: "arXiv 2605.22763v1/v2，ErdosProblems 文件夹 9 个条目"
---

# 从印刷页走到声明的九条路径

**范围。** Tsoukalas 等的 [v1](https://arxiv.org/pdf/2605.22763v1) 与 [v2](https://arxiv.org/pdf/2605.22763v2)，和 [2026 年 6 月 5 日固定提交里的 ErdosProblems 目录](https://github.com/google-deepmind/alphaproof-nexus-results/tree/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems)。该目录恰好有九个文件。表中“标题→链接”是 PDF 物理页号，可能同页。题号一栏是按段落人工对齐的读法，脚本另查定位短语与页面顺序，未做自动语义判断。

| 段落 | v1 标题→链接 | v2 标题→链接 | 点击该处的路径指向 | 按段落题号另查的声明与收据 |
|---|---:|---:|---|---|
| 12(i) | 30→33 | 31→34 | 12(i) | [1228–1229 行](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_12.parts.i.lean#L1228-L1229)，[检查](../evidence/public/APN12A.json) |
| 12(ii) | 31→33 | 32→34 | 12(ii) | [762–763 行](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_12.parts.ii.lean#L762-L763)，[检查](../evidence/public/APN12B.json) |
| 125 | 34→35 | 34→35 | 125 正下密度版 | [342–347 行](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_125.variants.positive_lower_density.lean#L342-L347)，[检查](../evidence/public/APN125L.json) |
| 138 差分版 | 35→35 | 35→36 | 138 差分版 | [906–911 行](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_138.variants.difference.lean#L906-L911)，[检查](../evidence/public/APN138D.json) |
| 741(i) | 35→37 | 36→37 | 741(i)，正文说上密度，代码为正自然密度 | [1486–1491 行](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_741.parts.i.lean#L1486-L1491)，[检查](../evidence/public/APN741N.json) |
| 741(ii) | 37→37 | 37→38 | **12(ii)** | [741(ii) 的 634–635 行](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_741.parts.ii.lean#L634-L635)，[另查所得检查](../evidence/public/APN741B.json) |
| 26 变体 | 38→39 | 38→40 | 26 变体 | [1053–1054 行](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_26.variants.tenenbaum.lean#L1053-L1054)，[检查](../evidence/public/APN26T.json) |
| 846 | 39→41 | 40→42 | 846 | [909–914 行](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_846.lean#L909-L914)，[检查](../evidence/public/APN846.json) |
| 152 | 41→42 | 42→43 | 152 | [505–510 行](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_152.lean#L505-L510)，[检查](../evidence/public/APN152.json) |

**可重复的直接观察。** 两版分别有 59、60 页。各有 16 组指向该库的不同页面与网址对。只保留指向目标目录的项目，均得到 23 个可点区域。长网址折行会对应多个区域，同页同网址合并后为九组，覆盖八个不同文件。两个 12(ii) 网址位于不同页。两版的九项落点顺序相同。所列的 2026 年 5 月 19 日至 6 月 5 日六次提交中，该目录的 Git 树标识均为 `4e095b735d0afa8a01178d01c771264c1e111133`。[检查脚本](../replay/corpus.py)给出复算程序，[数据](../evidence/corpus.json)记录两个 PDF 的散列、全部链接、片段数、六个提交及九个文件的散列、目标签名与答案布尔值。对 741 两处措辞另见[逐处提取](../evidence/publication.json)。

**这些结果没有证明什么。** 原网址使用 `main`，并未在论文中固定这些提交。作者写作时实际看到哪个对象、某日分支何时公开、读者点击时得到什么，均不能单由提交时间推出。目录层面的“题号与部分吻合”八组，不是语义吻合率，更不能据此估计 AI 证明的总错误率。两版的重复落点可能由复用材料造成，不能算独立样本。检查对象是预印本，未把这个链接判断移至[期刊版](https://doi.org/10.1126/science.aej2213)。[Toledo 的复核](https://carlostoledo.co/reports/alphaproof-nexus.html) 与 [741(i) 读书卡](https://erdosproblems.ai/wiki/library/additive_combinatorics/tsoukalas_2026_advancing_mathematics_research_ai_driven_formal_proof_search/erdos_741_i)也已注意本案有关差异。

**程序与解释分工。** 对每份上列文件，在固定 4.27.0 环境，以整份原文为前缀，按需要闭合名字空间并在末尾附上目标重述与公理查询。[运行程序](../replay/public_check.py)还独立处理其他目标、截取片段和移植文件，这些不计为第十个目录项。各份的 `target_theorem_0` 是其名字空间内的声明，可以在不同文件中同名。`answer(False) ↔ P` 支持对 P 的否定，不意味着 P 的逻辑补题使用了某个指定构造。对 138、846、152 此次只定位、重述及核验形式声明，未认证原始历史问题的每一步语义对应。深入分析集中于 [741](741.md)、[125](125.md)、[12](12.md) 与 [26](26.md)。选择这四例为的是分开方向、量词、对象与版本，属于回顾性的目的抽样。

