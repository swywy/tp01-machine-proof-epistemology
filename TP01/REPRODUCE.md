---
id: TP01-REPRO
type: reproducibility-guide
language: zh-CN
status: "按 2026-12-28 的固定输入整理。来自同一云端工作区的两次执行"
related: [TP01-START, TP01-C741-P, TP01-C741-X, TP01-T40]
keywords: [复现, Lean, 数据校验, 证据索引, 公开源码]
---

# 如何重新核验

以下均在解压出的 `TP01` 根目录执行。选择所需层次即可。建议把新结果写到包外，保留原件用于比较。最简环境用 Python 3.12 标准库。`-B` 避免生成字节码缓存。构建第三方项目时请使用自己的隔离目录，先核对源码和构建配置。全部脚本无需投稿、联系作者或接入在线判题系统。

## 1　只核对已有证据，不安装 Lean

```bash
python3 -B verification/verify.py
python3 -B verification/catalog.py --find named_separation
python3 -B verification/catalog.py --find X_selfsum
python3 -B verification/catalog.py --find conventions12
```

第一条按包内清单验文件，再查声明、已存的实际输出、底层构建日志、两次重做的对照、干预和声明图。其余三条打印不同上下文的命中项。直接读 `assets/TP01-reader.html` 也能定位。汇总的 2,805 次目标中，有较早的重复子集和跨环境检查，不可推断有 2,805 个不同结论。所有 5 次含 `sorryAx` 的预期对照单列。检查归档只能确认内容间的关系，不能替代执行编译器。

```bash
python3 -B verification/verify.py --models
python3 -B verification/verify.py --documents
python3 -B verification/verify.py --browser
```

各开关可合并。`--models` 重算 18 个 Python 对照程序、球面参数例及目录试验。`--documents` 复算含 YAML 元数据的索引、BibTeX、CSL-JSON、报告 HTML 和阅读器，再查 PDF。`--browser` 在内存中离线加载自写内容，重测查表实验和检索器。后三种检查也都不需要 Lean。它们不访问外部页面。要验散列，也可单用 `sha256sum -c MANIFEST.sha256`。对照程序会执行包内代码，散列本身未由外部权威签名。

## 2　环境、空间和隔离

| 项目 | 本轮实际值或要求 |
|---|---|
| 系统 | Linux x86-64，支持符号链接，Python 3.12.14，Git 2.56.1 |
| Lean 4.27.0 | 编译器提交 `db93fe1608548721853390a10cd40580fe7d22ae`。项目版号见 [lean-toolchain](verification/lean-toolchain) |
| Lean 4.33.1 | 编译器提交 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`。含同版 `lake`、`leanchecker` |
| PDF 与目录复算 | PyMuPDF 1.26.6、PyYAML 6.0.3、Pandoc 3.1.11.1。原文锚点提取只需前者 |
| 页面测试 | Playwright 1.62.0，系统 Chromium 156.0.8078.79，Liberation、Noto CJK 等本地字体 |
| 大型构建 | 实际按源码构建。预留数十 GB 可写空间，低并发更省内存。首次构建两套依赖可能需数小时。不要在两个版本间复用 `.olean` |

[Lean 4.27.0 官方版本](https://github.com/leanprover/lean4/releases/tag/v4.27.0)的 `lean-4.27.0-linux.tar.zst` 本次文件 SHA-256 为 `056e2dc8564fc064a801e69f3eb18c044b9b546bc8b0e5a2c00247f8a1cb8ce6`。[4.33.1 官方版本](https://github.com/leanprover/lean4/releases/tag/v4.33.1)的相应文件为 `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`。可用能匹配上述提交的其他安装方式。脚本不会安装工具链或改全局默认版本。若用解压的发行包，每段命令开始前在该终端把对应 `bin` 放到 PATH 最前，检查 `lean --version` 与 `lake --version`。保持工作目录路径不含冒号。

先指定空白工作区。在两次调用之间保留 W 的值。以下 Bash 示例假定已在包外配置相应版本。`--fetch` 从公开 Git 仓库、原始文件服务和 arXiv 读取指定输入。不使用它时可提供已准备好的固定源。Lake 自身也可能访问远端，完全离线时须事先备齐包和构建输入。

```bash
W="$(mktemp -d)"
printf '%s\n' "$W"
export LEAN_NUM_THREADS=1
```

## 3　Lean 4.27.0

只重编标准库部分，不需 Mathlib 或仓库下载。

```bash
python3 -B verification/run_checks.py --lean-only --save-evidence "$W/stdlib"
```

这一步有 30 个模块、204 次公理查询。完整流程含这一步。在 4.27.0 环境运行下列命令。`--dry-run` 只打印计划。实际获取清单固定的 APN 源、外部项目、独立版本文件、论文 v1/v2 和四月分支。`--out` 与 `--input` 必须互不包含。

```bash
python3 -B replay/suite.py --input "$W/public" --out "$W/run427" --fetch --dry-run
python3 -B replay/suite.py --input "$W/public" --out "$W/run427" --fetch
python3 -B verification/compare_receipts.py --v427 "$W/run427/receipts"
```

- 仅查源码和两版 PDF 可在完整运行前先执行 `python3 -B replay/suite.py --input "$W/public" --out "$W/text" --fetch --sources-only`。之后完整运行会复用下载目录。
- 若过程中断，确认输入及代码未变，用同一命令追加 `--resume`。已经完成的步骤按同一命令行跳过。部分构建目录保留。若中断在下载阶段，使用一个新空目录重新作完整下载，或核实补齐缺件后执行 `python3 -B replay/acquire.py --into "$W/public" --with-pdf --verify-only`。完成记录不能保证使用者后来没有编辑文件。若代码或版本改变，应使用新输出目录。
- 本轮用分开的、已经核实的项目与历史工作树，传 `--nexus`、`--history`、`--fork`、`--registry` 指定。默认布局按脚本取得 APN 截至该提交的六次提交历史。已另用默认布局核对输入与五份文本证据。源码版只认固定提交和清单，不能以当前主分支替代。首次源构建的日志有 7,994 项，后一次增量为 7,989 项。Lake 的工作项数会随环境变化。
- [公开检查脚本](replay/public_check.py)共 16 组，含 12 组原文件加查询、2 组隔离片段、1 组下密度移植和 1 组另换尺度后的推导。每份 `evidence/public/*.json` 都带 `part`、输入散列、版本与公理输出。`APN12BUniformOnly` 不属于原稿末条目标重放。
- [扩展脚本](replay/extension_check.py)在固定公开导入下检查 159 个模块及 908 次查询。保留的早期 84 个模块、473 次查询在这组内完整出现。另存的 13 个旧模块日志为 59 次，其对应输出也逐项出现。早期条件性集成见 `evidence/history/conditional.lean.txt`，它把辅助引理列作参数。最终的公开导入接合请查 `APN12BUniformOnly` 末尾的 `TP01.Replay.conventions12`。
- 第 21 步**应当**观察到四月第 26 题未经修改的原件在 `155:113` 出现 `DecidablePred` 实例问题，脚本对预期的失败做检查。若原件将来通过，须重审诊断。第 22 步一条路线用 5 月 APN 文件，另一条路线在四月目标前加局部 `open scoped Classical in`。两个上游工程的树并不相同。后者的 50 次目标查询属于修补后结果。两个题录占位控制与一项单独的登记项控制不算证明。
- 第 23 至 29 步检查复问、材料选取、两岗的共同选择与名称。整套运行中第 27 至 29 步在已完成上游工作的目录续接，未重算旧步骤。

## 4　Lean 4.33.1

若没有执行第 3 节中的下载，单独取得外部片段即可。若已有 `$W/public/extras`，跳过这一条。

```bash
python3 -B replay/acquire.py --into "$W/public" --extras-only
```

在 4.33.1 的终端中使用同一个 W。先读 [两个工程和九个外部库的固定表](replay/native741-sources.json)，再执行以下命令。

```bash
python3 -B replay/native_suite.py --workspace "$W/w433" --extras "$W/public/extras" --save-evidence "$W/r433" --fetch --dry-run
python3 -B replay/native_suite.py --workspace "$W/w433" --extras "$W/public/extras" --save-evidence "$W/r433" --fetch
python3 -B verification/compare_receipts.py --v433 "$W/r433"
```

两个工程分别是 Pauzner 的 `aa88a549…` 和移植所用目录指定的 `9097e2f9…`。移植文件固定在 `4cf3c8a0…`。官方源码之外的移植文件用原文 49,347 字节作为前缀，原稿也保留未改前缀。辅助检查追加在后。`tools/oma.sh` 仅作静态阅读，未运行。项目间只共用已指纹核对的同版外部库。`--built` 仅适用于已经完整构建这两个项目的情况。第二次本地重做使用这个选项，工作区的 `origin`、`registry` 指向先前核验的底层工程，`checks`、`paired` 等从新目录开始。

| 阶段 | 程序 | 结果口径 |
|---|---|---|
| 1 | [native741](replay/native741.py) | 原文件、对方的 31 项定义、精确密度与空档。各工程 9、1、42 次目标，另 1 次占位对照 |
| 2 | [trace741](replay/trace741.py) | 点名执行同版 `leanchecker`。从导入后的环境递归保存声明种类、类型和值的用名、构造子。没有保存完整表达式或生成史 |
| 3 | [intervene741](replay/intervene741.py) | 2×2 模块对照、单词干预、对象相等、上密度正对照与故意错配的失败。21 次目标 |
| 4 | [paired741](replay/paired741.py) | 26 个支持模块 120 次，联合检查每工程 61 次。接口适配列在生成器和收据，公开前缀不变 |
| 5 | [order741](replay/order741.py) | 同一环境交换实参，两次引用名字图相同但有序问题不同。6 次目标 |

如要分段续接，用 `--dry-run` 打印的实际命令，向**各阶段脚本**提供同一组路径，并保留成功的上游产物。单独用 `--native` 后才有 `--align`、`--analysis` 及后续所需的模块。只想复查导出的图可以直接在包内运行下列三条，不启动 Lean。

```bash
python3 -B replay/trace741.py --save-evidence evidence/native741 --audit
python3 -B replay/intervene741.py --save-evidence evidence/native741 --audit
python3 -B replay/order741.py --save-evidence evidence/native741
```

## 5　怎样解释第二次核验

[结果对照](evidence/reproduction.json)记录来自同一工作区的两批运行。对 4.27 的 84 份文件与 4.33 的 74 份文件逐一核对，157 份字节相同。唯一差异是预期失败的[初次](evidence/26-native-diagnostic.txt)与[再次](evidence/rerun/26-native-diagnostic.txt)输出首行耗时从 65s 变成 35s。其余字节相同。该日志两次均已去掉一行绝对构建路径。`--strict-bytes` 连耗时也计作差异。重新运行时若机器、Python 微版本、PDF 解析器、压缩库、警告或实际运行结果发生变化，比较程序可能报告差异，请读差异本身。

`evidence/builds/` 中 `427`、`433`、`433-projects` 三份压缩日志保留底层构建输出。另三份是复查输出，省去包含机器绝对路径的启动行并标注。`gzip -dc evidence/builds/433-projects.log.gz` 可逐行阅读。此前在本工作区未取得预编译缓存，故从源码构建；为腾出空间，已完成的一部分旧工作目录的编译配置曾压缩保留。该操作不改变固定源。本包不含这些临时产物。

公理表只接受 `propext`、`Classical.choice`、`Quot.sound` 的子集或无公理。`#print axioms` 有范围，不能保证所有导入项无占位。重复检查使用同一套内核实现与硬件。打印的命题、版本对应、PDF 中自然语言的解释和规范前提还需独立审查。

## 6　重新生成阅读材料

先把修改版放在单独副本。包中的源稿是 UTF-8。下列操作会在该副本中更新索引，故只用于维护。改动后应把原始档案与修改结果分开保管。

```bash
python3 -B verification/reindex.py --write --pandoc
python3 -B verification/catalog.py --write
python3 -B report/render.py --html report/TP01.html --pdf "$W/report.pdf" --audit "$W/layout.json"
python3 -B report/reader.py --write
```

渲染从内存读取本地内容，PDF 字体子集和文件标识符可能随环境不同。无须把不同 PDF 的字节相同作为判准。应查正文、书签、外链、页脚间距与溢出。原始资料的使用范围、代码片段来源和改动见 [NOTICE](NOTICE.txt)。
