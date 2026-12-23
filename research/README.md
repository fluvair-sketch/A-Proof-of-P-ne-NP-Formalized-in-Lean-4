# 正交编织 · 第 9–18 章研究源码
# Orthogonal Weaving · Research sources for Chapters 9–18

刘畅 / Chang Liu · 0.4.0-pre4

**研究范围**　这些 Lean 文件给出条件定理、等价命题与反例。P 与 NP 是否相等仍未解决。第 18 章检验的是一项具体推断。目标 1（左前缀有解）能否强制原题拒绝位为 1？[局部反例](src/FWReversePublic.lean)给出目标为 1、原题拒绝位为 0 的情形。[全局边界](src/FWReverseBoundary.lean)证明，如果要求每一个 `Supply` 都满足这项推断，这一要求本身就等价于 P ≠ NP。

**Scope**　These Lean files establish conditional results, equivalences and counterexamples. P versus NP remains open. Chapter 18 asks whether a target value of 1 (the left prefix has a solution) forces the rejection bit of the original instance to be 1. The [local counterexample](src/FWReversePublic.lean) has target 1 and rejection bit 0. The [global boundary](src/FWReverseBoundary.lean) shows that requiring this implication for every `Supply` is itself equivalent to P ≠ NP.

沿表中的入口查看定理的量词与假设，再沿文件开头的 `import` 追踪依赖。表中每一行对应论文中的一组数学论证。类比和数值实验有各自的适用范围。

Start with a theorem's quantifiers and hypotheses, then follow the imports. Each row points to mathematical arguments in the paper. The analogies and numerical experiments have separate scopes.

## 论证索引 / Reading the argument

| 章 / Ch. | 追踪的问题 / Question | 源码入口 / Entry points |
|---|---|---|
| 9 | 剪开以后，怎样从同一个输入选中缺口所在的一边？ / Which side contains the hole, and can a single selector choose it uniformly? | [FiberLine](src/FiberLine.lean) · [SeamConclusion](src/SeamConclusion.lean) · [CutConclusion](src/CutConclusion.lean) |
| 10 | 同时停下时还要检查什么？相同的张量读数能否区分不同来源？ / What does simultaneous stopping leave to check? Can the same tensor readings distinguish sources? | [ClockTicks](src/ClockTicks.lean) · [ClockConclusion](src/ClockConclusion.lean) · [StopConclusion](src/StopConclusion.lean) · [DefectSymmetry](src/DefectSymmetry.lean) · [VLComparison](src/VLComparison.lean) · [KnotSynthesis](src/KnotSynthesis.lean) |
| 11 | 电梯门开前能得到什么？两面可打印后，一次过线怎样计费？ / What can be learned before the lift doors open? How much does a crossing cost when either side can be printed? | [LiftPassengers](src/LiftPassengers.lean) · [MiddleBlind](src/MiddleBlind.lean) · [LiftCollision](src/LiftCollision.lean) · [WallRuns](src/WallRuns.lean) · [VolumeMain](src/VolumeMain.lean) · [VolumeControl](src/VolumeControl.lean) |
| 12 | 校准后还剩哪些候选？消去的次数和等待的时长怎样区分？ / Which alternatives survive calibration? How do elimination counts differ from waiting time? | [BatteryDecision](src/BatteryDecision.lean) · [BatteryAnchor](src/BatteryAnchor.lean) · [BatteryCount](src/BatteryCount.lean) · [BatteryRead](src/BatteryRead.lean) |
| 13 | 整题压制后重做电池实验，怎样让过去和此刻约束同一条运行？ / After the whole input is compressed, can the past and present constrain the same run? | [PaperTen](src/PaperTen.lean) · [PaperHistory](src/PaperHistory.lean) · [ThirdNet](src/ThirdNet.lean) · [ThirdTailExact](src/ThirdTailExact.lean) · [ThirdRejoin](src/ThirdRejoin.lean) |
| 14 | 穿过防御网后怎样在原判定器上检验回传？ / What must a return across the defence net satisfy at the original checker? | [ThirdExtraction](src/ThirdExtraction.lean) · [PacketCut](src/PacketCut.lean) · [FeedbackControl](src/FeedbackControl.lean) · [Ordered](src/Ordered.lean) |
| 15 | 固定哪类动作，怎样计入同一份原码？ / Which action type stays fixed, and how is the combined code charged? | [QuantCost](src/QuantCost.lean) · [QuantSide](src/QuantSide.lean) · [QuantLast](src/QuantLast.lean) · [QuantFinal](src/QuantFinal.lean) |
| 16 | 两个平方怎样共边？扭角的代数检验何时给出实际交叉？ / How do the squares share an edge? When does an algebraic corner test yield a physical crossing? | [FWAngle](src/FWAngle.lean) · [FWAngleGate](src/FWAngleGate.lean) · [FWAngleJoint](src/FWAngleJoint.lean) · [FWTwist](src/FWTwist.lean) · [FWRubik](src/FWRubik.lean) |
| 17 | 同一动作如何兼顾两项开销？固定门、有限补丁及原包条件怎样改变结论？ / When can one action cover two costs? What changes with a fixed gate, a finite menu of repairs or a native packet? | [OwnCubePressExit](src/OwnCubePressExit.lean) · [FWBlindCorner](src/FWBlindCorner.lean) · [FWEndgame](src/FWEndgame.lean) · [FWMenuEnd](src/FWMenuEnd.lean) · [FWShoreTransport](src/FWShoreTransport.lean) · [FWShoreControl](src/FWShoreControl.lean) |
| 18 | 怎样在同一行检查三个条件？有限个编码可选时还有什么限制？ / How are the three conditions tested on one row, and what can a finite menu encode? | [FWThreeFinal](src/FWThreeFinal.lean) · [FWThreeMenu](src/FWThreeMenu.lean) · [FWThreeSeven](src/FWThreeSeven.lean) · [FWAlignActual](src/FWAlignActual.lean) |
| 18 | 最后一行和两个停止时刻怎样计费？见到问题后才选账本，会改变什么？ / How are the last row and two stopping times charged? What changes if the ledger is chosen after the query? | [FWLastEnd](src/FWLastEnd.lean) · [FWStopPair](src/FWStopPair.lean) · [FWQuantJoint](src/FWQuantJoint.lean) |
| 18 | 固定共同历史后还能区分哪些坐标？ / Which coordinates can still be distinguished after fixing the common history? | [FWSquareCut](src/FWSquareCut.lean) · [FWSquareProbe](src/FWSquareProbe.lean) · [FWSquareXorBits](src/FWSquareXorBits.lean) |
| 18 | 同一次运行中，面板、账本和替换按什么顺序选取？ / In what order are the panel, ledger and substitution chosen on one run? | [FWWeftEnd](src/FWWeftEnd.lean) · [FWLoopEnd](src/FWLoopEnd.lean) · [FWAfterEnd](src/FWAfterEnd.lean) |
| 18 | 两边分别可行时，为什么合起来仍可能不可行？ / Why can two separately feasible extensions fail together? | [FWParityWindow](src/FWParityWindow.lean) · [FWParityHalt](src/FWParityHalt.lean) · [FWParityLive](src/FWParityLive.lean) · [FWReverseExample](src/FWReverseExample.lean) |
| 18 | 怎样在同一张反向题目板上检验返回值和见证的变化？ / How are the reply and the witness change checked on one reverse board? | [FWReverseImage](src/FWReverseImage.lean) · [FWReversePrefix](src/FWReversePrefix.lean) · [FWReversePublic](src/FWReversePublic.lean) · [FWReverseFold](src/FWReverseFold.lean) |
| 18 | 把完整定长输入接到最小电路后，哪些结论还需要全局假设？ / Which conclusions still require global hypotheses for minimum circuits on the full fixed-length slice? | [FWReversePorts](src/FWReversePorts.lean) · [FWReverseNet](src/FWReverseNet.lean) · [FWReverseSlice](src/FWReverseSlice.lean) · [FWReverseGlobal](src/FWReverseGlobal.lean) · [FWReverseBoundary](src/FWReverseBoundary.lean) |

## 第 18 章的结论边界 / Reading the last step

- [`ReverseExample.sample`](src/FWReverseExample.lean) 给出合法负页。`family` 明确给出该页来源不满足 `Shore.real`。[`Reverse.counterexample`](src/FWReversePublic.lean) 在局部实验中使用同一个公开门，无需假设存在全局求解器。
- [`Reverse.minimum_case`](src/FWReverseSlice.lean) 先固定公开门，再覆盖该长度上所有最小实现。这里的最小性按 `Net.cost` 度量，比较对象是计算整个定长函数的网络。[`Reverse.ports`](src/FWReversePorts.lean) 给出原题目板的逐位接线。
- [`Reverse.global_network`](src/FWReverseSlice.lean) 明确带有 `Supply` 等假设。[`Reverse.no_force`](src/FWReverseBoundary.lean) 证明每份给定的 `Supply` 都会违反所提的 `terminalForce` 条件。尚无无条件证明说明所有 `Supply` 都必须满足该条件。

- [`ReverseExample.sample`](src/FWReverseExample.lean) gives a valid negative page. The source in `family` fails `Shore.real`. [`Reverse.counterexample`](src/FWReversePublic.lean) uses one public gate for the local experiment without assuming a global solver.
- [`Reverse.minimum_case`](src/FWReverseSlice.lean) fixes the public gate before ranging over all minimum implementations at the chosen length. Minimality uses `Net.cost` among networks computing the full fixed-length function. [`Reverse.ports`](src/FWReversePorts.lean) wires the literal packet bit by bit.
- [`Reverse.global_network`](src/FWReverseSlice.lean) explicitly assumes a `Supply` among other hypotheses. [`Reverse.no_force`](src/FWReverseBoundary.lean) proves that every given supply violates the proposed `terminalForce` condition. A proof requiring every supply to satisfy that condition remains open.

## 复核范围 / Verification

[源码清单](modules.json)包含 3,565 个 Lean 文件、71 个依赖图根与 246 个上游导入。3,405 个源文件与 pre3 的摘要相同，另有 8 个仅清理了注释中的私人来源标识。新增文件包括 132 个 FinalWeave 模块、11 个 OrthGraph 模块、5 个 ReturnImage 模块和 4 个 GateSelf 模块。清单记录包内相对路径、SHA-256 和直接导入。所有旧入口仍在包内。文件校验、依赖闭合、无环性和上游输入解析已通过。

The [manifest](modules.json) lists 3,565 Lean files, 71 graph roots and 246 upstream imports. Of these sources, 3,405 match the pre3 digests and eight have changes confined to comments identifying private sources. The additions comprise 132 FinalWeave, 11 OrthGraph, 5 ReturnImage and 4 GateSelf modules. Each record gives a package-relative source path, SHA-256 and direct imports. All previous entry points remain available. Checks covered file integrity, complete acyclic local imports and upstream input resolution.

[定向核验](FocusedChecks.json)区分了三项工作。先用已编译的依赖重新编译本包的 `FWReverseSlice`，再导入六个新增根，重查 132 个新增 FinalWeave 模块中全部 473 条显式公理查询。结果逐项符合原编译记录，所列公理均为 `propext`、`Classical.choice`、`Quot.sound` 的子集。另有 7 个逐字节相同的旧文件，沿用原有 28 条查询结果。四个切片定理已计入 473 条，合计 501 条。源码检查未发现 `sorry`。本次未从零编译全部源码，也未对其余所有声明逐个审计公理。

The [focused checks](FocusedChecks.json) distinguish three kinds of evidence. Lean re-elaborated the shipped `FWReverseSlice` source using previously built dependencies. Importing the six new roots allowed all 473 explicit axiom queries in the 132 added FinalWeave modules to be repeated. The results match the successful module checks and use only subsets of `propext`, `Classical.choice` and `Quot.sound`. Another 28 results were retained for seven byte-identical files. The four slice queries already count toward the 473, giving 501 results in total. The source scan found no `sorry` placeholders. This release has not undergone a clean rebuild of all modules or a separate axiom audit of every other declaration.

公理查询完成后，8 份依赖文件的注释经过清理。已比对清理前后的源码，去掉注释后内容相同。所有查询所在文件的摘要均未改变。此次注释清理后未重新执行 Lean 审计。

Eight dependency files had comments edited after the axiom queries. The source text with comments removed was compared before and after the edits and matched. All files containing the queries retain their recorded digests. The Lean audit was not repeated after this cleanup.

## 本地复核 / Reproducing the checks

在本目录运行。第一行仅需 Python 3.10+，离线检查清单、导入图和查询记录。第二行需要 Lean 4.35.0-rc3 和本地已编译的上游库，路径请按本机修改。第三行是从干净目录借助 Lake 获取锁定依赖并编译六个新增根的示例。编译会同时处理它们的全部传递依赖。

Run in this directory. The first command uses Python 3.10+ to check the manifest, import graph and recorded query names offline. The second needs Lean 4.35.0-rc3 and an existing dependency directory. Substitute its local path. The third illustrates a clean build of all six new roots and their dependencies, using Lake to prepare the pinned libraries.

```sh
python check_sources.py
python rebuild.py --inputs-only --deps /path/to/.lake/packages
python rebuild.py --fetch --root FWAlignActual FWReverseSlice FWSquareCut FWSquareProbe FWSquareXorBits FWThreeSeven
```

若要从源码复核全部 501 条记录，先构建所有入口，再检查本地编译日志。这一步会耗费较多时间和磁盘空间。重建生成的 `build/` 目录、第三方库和编译缓存均未随包分发。

To reproduce all 501 records, build every root and compare the resulting local compiler logs. This larger check can require substantial time and disk space. Generated build files, upstream libraries and compilation caches are excluded from the distribution.

```sh
python rebuild.py --fetch
python check_sources.py --compare-build
```

出处与许可见 [NOTICE.md](NOTICE.md) 和 [Apache 2.0](LICENSE-Apache-2.0.txt)。See the attribution and licence files for terms governing the adapted material.
