# Orthogonal Weaving · Lean 4 · 0.4.0-pre4

**P versus NP remains open. 本版没有证明 P ≠ NP。** The original strict implication is the proposition [SourceTransfer](src/PNP/ArithmeticTransfer.lean). The checked conditional theorem takes it explicitly as an argument. The admitted draft entry point is absent. The archive ships source, never project object files.

## 先看这里

- [WeavingJointRank](src/WeavingJointRank.lean) 先按付费行集合展开再按来源展开。一般实矩阵结果为 `collective`，两笔账的附加价格界为 `surcharge`。原供给上的 `joint_minimum` 精确确定固定历史、给定实付秩和总宽度的最低价。 `incompatible` 说明实付方向重叠至少多付一列。
- The [aggregate rank argument](src/WeavingJointRank.lean) is in namespace `WeavingPaper.JointRank`. The statement `joint_minimum` fixes the source and the entire run before it specifies paid rank and excess width. See Chapter 17 of the bilingual manuscript.

- [WeavingCore](src/WeavingCore.lean) 给出原价下的最优总宽度谱、历史约束下的最小值与条件分离。对任意指定历史且不要求供给的版本见 [WeavingAttainment](src/WeavingAttainment.lean) 中的 `spectrum`。给定原供给的版本为 `joint_spectrum`。
- [WeavingPaper](src/WeavingPaper.lean) 提供一只固定二状态探针的有限预处理菜单、十个公开变换及其与原目标的等价式。它没有证明等价式任一端成立。
- [原双账定义](src/PNP/Replay.lean)、[原供给和折价命题](src/PNP/ArithmeticTransfer.lean)、[与复杂性类的等价证明](src/ObligationStrength.lean) 和 [第四控制位联合入口](src/OwnCubePressExit.lean) 均保留原定义。
- [AuditCore](src/AuditCore.lean) 核对 46 个数学源模块。[AuditPaper](src/AuditPaper.lean) 核对 2,996 个数学源模块，已经包含核心范围。两个审计入口本身另计。完整发行共 2,998 份 Lean 源文件。
- 请从全新的解压目录运行。依赖已经固定。首次联网构建使用下列 `--fetch` 命令。若已有同版本上游缓存，换用 `--deps` 指向已有项目的 `.lake/packages` 即可。根目录必须是当前包含 `rebuild.py` 的目录。
- 输出写入本目录的 `build/`。只检查输入文件的 `--inputs-only` 不代表证明通过。正常验收以进程退出码为零、对应的 `finish-<pid>.json` 记录和审计日志的 PASS 为准。

## Rebuild

Use Git, Python 3.10 or newer, and the Lean toolchain specified by [lean-toolchain](lean-toolchain) with its matching Lake. With elan installed, working in this directory selects the pinned toolchain. The Python verifier uses only the standard library. Choose a short extraction path, especially on Windows.

For an initial check with network access, choose one of the following commands. The first builds the core. The second checks both scopes.

```text
python rebuild.py --fetch --root AuditCore
python rebuild.py --fetch
```

For a prepared upstream installation, supply the path containing the package directories. It must already contain the compiled upstream modules. The local source build uses a separate cache in this directory.

```text
python rebuild.py --deps "/path/to/prepared/.lake/packages" --root AuditCore
python rebuild.py --deps "/path/to/prepared/.lake/packages"
```

Use `--lean` and `--lake` to specify matching executable paths if needed. The default is one project build job. A complete build can take many hours. `--jobs 2` allows a second independent compilation, with a memory headroom check on Windows. Reducing the Lean per-process thread count with `--threads 1` can lower peak memory.

The manifest [modules.json](modules.json) gives module paths, ordered imports, source digests and the two audit roots. The script checks source hashes and dependency revisions where Git metadata is available. It validates build signatures and object hashes before reusing its local cache. It does not authenticate someone else's compiled libraries. For a cold check, extract another copy of the source archive, use trusted upstream libraries and start with no local `build/` directory.

Each worker records `build/progress.json`, `build/events.jsonl`, per-module files in `build/logs/` and a terminal receipt `build/finish-<pid>.json`. The audit logs are `build/logs/AuditCore.log` and `build/logs/AuditPaper.log`. The latter is required only for the full build. A failed build can be resumed with the same command after resolving the cause.

## What was checked

[Verification.json](Verification.json) 保留 pre1 的历史审计结果，并分别列出历史清单与本包清单的摘要。pre4 在 8 个源文件的注释中去除了私人来源标识。逐一比对后，去掉注释的源码及导入保持一致。已更新文件摘要，未为这次清理重新构建或运行审计。

[Verification.json](Verification.json) preserves the historical pre1 audit and distinguishes its manifest digest from that of this distribution. In pre4, eight source files had private provenance identifiers removed from comments. Their Lean text after comment removal and all imports matched the previous files. The current checksums reflect those edits. The build and audit were not repeated for this cleanup.

The historical run used the pinned upstream installation and incremental compilation. It reused 2,995 earlier local build products after checking source, dependency and object signatures and compiled the remaining three modules, including both audit entries. Upstream libraries were already compiled.

The audit checks the presence of every listed project module, disallows local axioms and admissions in those modules, and checks the transitive axiom set of theorem declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Private and generated theorems count as declarations. A conditional proof can pass this audit while its hypothesis remains open.

## Reuse and provenance

See [NOTICE.md](NOTICE.md) and [the Apache 2.0 text](LICENSE-Apache-2.0.txt) for the specifically attributed material. The pre-release does not select a new licence for the author's original material. All external dependencies remain separate.
