# 有限算例 / Finite examples

在本目录运行 Python 3.10 或更新版本。以下脚本只用标准库。

```text
python -B check.py
python -B ten_checks.py
python -B clock/positive_examples.py
```

前两项只读核对。第三项按第十章四位缩例重建公式和输入，并复写 clock/examples/ 下四份 positive-both 文件。保留本目录与发行包 lean/ 的相对位置，构造器直接取核列。入口是 clock/positive_examples.py，同目录其他脚本提供原有的公共函数。核列路径已相应改为发行包版本。

- [原始公式](clock/examples/positive-both.cnf) 保留稀疏变量编号。开头依次是模式、零位、侧、标签与四位地址，候选占后续四位。
- [枚举结果](clock/examples/positive-both.json) 先列平衡、再列严格模式。两列分别得到 20 对 20 和 20 对 19。十六个地址各测两个模式、两侧、两个标签。最高地址 1001 的实际交卷携带 00、01、10。
- [其他计算](ten_checks.py) 核对相邻采样、五刻横档、十二位读数、三位二分支的各 512 个张量条目及固定接头的矩阵值。有限分解的逐项相等验证上界，精确秩的下界见论文证明。

Use Python 3.10 or later and the standard library. The first two commands check without writing. The third regenerates four positive-both files under clock/examples/ and reads the kernel columns from the bundled lean/ tree. Keep the relative locations intact. The first mode allows equality and the second imposes strictness on channel 11. The calculation checks occupied ports. The exact rank lower bounds are proved in the paper.

## Chapter 18 · 第十八章

Run these standard-library examples in a working copy. Each writes its own JSON file. The examples illustrate finite statements and do not assume or establish a universal solver.

- [reverse_one.py](terminal/reverse_one.py) enumerates a nine-variable 3-CNF, its 32 addresses and the two responses at each address.
- [parity_terminal.py](terminal/parity_terminal.py) locates the single parity change for ordered lists of 3 to 64 rows.
- [after_commit.py](terminal/after_commit.py) tests the order of choices on all 65,535 nonempty four-row systems.
- [loop_replay.py](terminal/loop_replay.py) decodes every even mask on 8 and 16 slots from either half and a shared message.
- [weft_native.py](terminal/weft_native.py) tests feasible extensions on three rows.

在副本中运行上面的 Python 程序会重新写入各自的 JSON 文件。有限算例不主张存在全域求解器。
