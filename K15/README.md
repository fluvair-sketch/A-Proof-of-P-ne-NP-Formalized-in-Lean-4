# K15　从公开权重到实际回答 / From public weights to actual answers

这是论文的数值补充。K15 是有十五个顶点、十五条三元约束的题板名。行与顶点从零编号，字串左端是顶点 0。先让两个固定程序分别回答同一份公开题包，再核对它们的回答。其余小题板有各自的输入，结果不能混用。

This numerical companion starts with a board of fifteen vertices and fifteen triples. Rows and vertices are numbered from zero. The leftmost character is the bit at vertex 0. Two fixed programs see the same packet. The checks examine what each program actually returned. The smaller comparison boards below use separate inputs.

## 离线复算 / Offline replay

在本目录运行，使用 Python 3.10 或更新版本及标准库，开启断言。无需网络或 Lean。先看前三条命令中的任一条。

Run from this directory with Python 3.10 or later and the standard library. Keep assertions enabled. No network access or Lean installation is needed.

```text
python -I -B solver_first.py
python -I -B verify.py public
python -I -B verify.py all --details
```

第一条只读 [question.json](question.json)，其中只有权重和目标，没有见证、探针或题板行。第二条还从权重还原三元组，与 [K15.json](K15.json) 核对，并穷举 32,768 个源字。第三条运行 21 项检查。去掉 `--details` 只打印主要复核值。每个脚本的断言和 [results.json](results.json) 中的数值同时参与核对。

The first command reads only the weights and target in [question.json](question.json). The second also reconstructs the incidence rows, compares them with [K15.json](K15.json), and enumerates all 32,768 source words. The third runs 21 checks. Omit `--details` to print selected numerical results. Each script checks its own assertions and the runner compares selected output against [results.json](results.json).

| 检查组 / Group | 核对内容 / Scope |
|---|---|
| `public` | 两次实际调用、奇校验放宽、整数余差。Two actual returns, parity relaxation and integer residuals. |
| `lift` | 剪开部件、两次展开、有向差。Cut gadget, both expanded boards and the signed comparison. |
| `local` | 九点题板、共面立方、柯西与 Walsh 检验。Nine points, common faces and Cauchy and Walsh checks. |
| `prefix` | 78 位公式、代表剪枝、两种 Q 编码、八拍反馈。The 78-bit formula, representative pruning, two Q encodings and eight-beat feedback. |
| `rows` | 独立枚举 21 变量 Q 板。Independent enumeration of the 21-variable Q board. |
| `history` | K15 全前缀、重编译、强制历史、32 个槽和符号相关。K15 prefix tree, recompilation, forced histories, 32 slots and sign correlations. |
| `loom` | 67 条前缀上的三态观察深度。Depth of ternary observations on 67 prefixes. |

例如单独运行 `python -I -B verify.py lift`。题板与数值证书分别列于 [local/seal.json](local/seal.json)、[release/board.json](release/board.json) 和 [checks/loom](checks/loom)。表中组名可替换 `lift`。

To run one group, use `python -I -B verify.py lift` with any group in the table. The fixed records are [local/seal.json](local/seal.json), [release/board.json](release/board.json), and the files in [checks/loom](checks/loom).

## 两次回答 / Two returns

| 程序 / Program | 公开回答 / Returned word | 原得分减目标 / Original gap | 提升重量 / Lift weight | 有向差计数 / Counts (−1, 0, +1) |
|---|---|---:|---:|---|
| Greedy | `110000000000001` | −908676355956735366 | 22,725 | 0, 32,767, 1 |
| Repair | `100000101001001` | 0 | 22,723 | 32,767, 1, 0 |

首次贪心分歧在深度二，实际选了 11，唯一能补全的分支为 10。修复程序从奇校验放宽的八个字中验出唯一满足赋值。另设对照字 `110000101001001`，只改动解的第 1 位，使第 0、3、4 行出错。这个干预字与上述两次回答均不同。

在 68,169 行的展开上，定义有向差为“实际回答的提升得分减去比较字的提升得分，再除以 Δ”。它与原始整数差分开计量。贪心回答仅有一个正向反例。修复回答虽有 32,767 个非零差，却没有一个正向反例。对照的另一套展开共有 23,808 行，满足赋值提升后的重量是 7,936。这里穷举源字并检验确定的提升规则，未穷举整个扩展布尔立方。

The greedy return first loses the true path at depth two, taking 11 when only 10 extends. The repair program verifies the unique satisfying word among eight parity candidates. A separate control `110000101001001` flips vertex 1 of the solution and fails rows 0, 3 and 4. Neither attempt returned that control.

On the 68,169-row expansion subtract the lifted comparison score from the lifted return score, then divide by Δ. This signed difference is distinct from the raw integer gap. Greedy has one positive counterexample. Repair has 32,767 nonzero comparisons and none is positive. The separate 23,808-row expansion gives a lifted solution of weight 7,936. The finite checks enumerate the source and test the forced completion rules. They do not enumerate the expanded Boolean cube.

## 三种观察 / Three observations

1. **同一 K15。** 在 65,535 个长度不超过十五的前缀中，有 32,890 个报告 A 和 32,645 个报告 B。两报告相差 32 项。重编译的 Q 板在 32 个前缀上检查了 16,777,216 组私有赋值。前缀 10 有六个同时通过两个方向的赋值，只有三个满足全方程，11 的两个数均为零。32 槽实验的首次完整扫描在第 30、31、32 步，不计最初的失败提交。
2. **独立 Q 板。** [21 变量原式](checks/q-relation.cnf) 中固定两位为零，枚举 16,384 个公开行和每行的 32 个补全。1,080 行有解。一对固定方向在 6,400 个无解行上排除了所有符合钉位的候选。[新检查](checks/check_q_rows.py) 直接核验 201 条子句，再与六个残差方程比较。它没有重算全部观察精化或移动博弈。
3. **独立的 67 条前缀。** 子句为 `x₀ ∨ ¬x₄ ∨ ¬x₈`。每条前缀长十四位。二层 1,026 个读数全同。允许再查询半径 94 的归一化三态三角观察，菜单大小为 531,441。5,304 个子集覆盖全部首问，证明两次读取不足。三个固定问题就够，最难分支的大小依次为 67、21、3、1。删去任意一点后两问就够。这里限定了观察菜单，不能据此限制能够回读整个输入的机器。

1. **K15.** Among the 65,535 prefixes of length at most fifteen, 32,890 have report A and 32,645 have report B. The two reports differ at 32 entries. The compiled Q board checks 16,777,216 private assignments over 32 prefixes. Six assignments pass both directions at prefix 10 but only three satisfy every equation. Both counts vanish at 11. The three scans first complete at attempts 30, 31 and 32, excluding the initial rejected submission.
2. **Separate Q board.** Pin two format bits to zero in the [21-variable formula](checks/q-relation.cnf). Each of 16,384 public rows has 32 completions. There are 1,080 live rows. A fixed pair of directions jointly rules out all allowed candidates on 6,400 dead rows. The [new check](checks/check_q_rows.py) independently evaluates all 201 clauses and compares their models against the six residuals. It does not recompute the full refinement sequence or the edit game.
3. **Separate family of 67 prefixes.** Use `x₀ ∨ ¬x₄ ∨ ¬x₈` and fourteen-bit prefixes. All 1,026 level-two coordinates coincide. The additional menu consists of 531,441 normalized ternary triangular probes of radius 94. A cover of 5,304 subfamilies rules out every adaptive two-read strategy. Three fixed probes suffice, with branch sizes 67, 21, 3 and 1 along the hardest path. Any one deletion brings the depth down to two. This lower bound concerns that menu. A machine with access to the original input has different permissions.

## 重新生成三态读数 / Regenerating the ternary readings

```text
python -I -B verify.py regenerate
```

可选命令在本目录的临时子目录中重算 67 × 531,441 个读数，与 [critical.bin](checks/loom/critical.bin) 逐字节比较。该数据文件含 67 行，每行用两个小端位平面分别标记值 1 和 2。两处均为零即值为零。每个位平面占 66,431 字节。正常回放只需 `loom` 检查组。

This optional command recomputes all 67 × 531,441 readings in a temporary subdirectory and compares them byte for byte against [critical.bin](checks/loom/critical.bin). Each of its 67 rows contains two little-endian bit planes of 66,431 bytes each, indicating values 1 and 2. Two zero bits denote value zero. Ordinary replay uses the `loom` group.

本目录取材于作者 DSH 存档的 K15 公共算例。本版增加统一入口、独立 Q 行检查和复核值，区分一位干预与实际调用。所有结论均沿用各自的有限输入及观察权限。

This selection uses the author's archived DSH examples. This edition adds a common runner, an independent Q-row check and numerical checkpoints, and distinguishes the one-bit intervention from the program returns. Each result retains its finite input and observation model.

