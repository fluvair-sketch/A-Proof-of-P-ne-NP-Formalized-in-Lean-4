# Toward a Proof of P ≠ NP in Lean 4

**Chang Liu · 刘畅**　[fluvair@gmail.com](mailto:fluvair@gmail.com)　·　Research preprint **0.4.0-pre4**

**P versus NP remains open.** This repository formalizes conditional results and a counterexample to a proposed step in a separation argument.

[English paper · 336 pages](P-vs-NP-EN.pdf)　|　[中文论文 · 298 页](P-vs-NP-ZH.pdf)　|　[Chapter 18](book/en/ch18.tex)　|　[Lean entry points](research/README.md)　|　[Proof index](ProofIndex.tsv)

![An example with a fixed public input, a changing selected witness, and an unchanged decision](plates/terminal.svg)

## A three-minute test

Suppose a verifier can satisfy either of two remaining checks but cannot satisfy both with the same short certificate. Let each bit of $x$ turn on one check. The refusal table is $0001$ in lexicographic order, so $f(x)=x_1x_2$. The only rejection is correct.

Now take the one-product circuit for $f$. At its output mask, the reverse test asks for

$$T(x,y)=x_1x_2 \oplus y_1y_2.$$

With $x=00$, changing $y$ from $01$ to $11$ changes the target from zero to one. The left child of a prefix now has a witness. The zero-first selector switches to it. The right-hand witness remains valid. **Loss from a selected image and loss of satisfiability are different events.**

[Run the nine-variable 3-CNF](examples/terminal/reverse_one.py) or [inspect the 32 addresses](examples/terminal/reverse_one.json). The Lean development uses the original compiler and extends the test to minimum circuits for the entire fixed-length input function.

## Where to start checking

| Question | Statement | What it establishes |
|---|---|---|
| When can a program change its answer? | [`After.common_core`](research/src/FWAfterCore.lean#L76) | A repaired row and a sacrificed row lie in one minimal obstruction after maximizing the retained checks. |
| Why does parity change at the end? | [`Parity.timeline`](research/src/FWParityTime.lean#L81) | The mixed Boolean difference for two adjacent checks is one exactly at the final pair under the stated gate hypothesis. |
| Is the change forced? | [`Reverse.switch_iff`](research/src/FWReverseFold.lean#L68) | A positive reverse target is equivalent to a change in the selected witness. |
| Does it force rejection? | [`Reverse.counterexample`](research/src/FWReversePublic.lean#L112) · [`minimum_case`](research/src/FWReverseSlice.lean#L94) | A single public gate answers all tests in the finite experiment optimally. Its extension can depend on input length. |
| What remains open? | [`Reverse.strength`](research/src/FWReverseBoundary.lean#L57) | Imposing the proposed transfer at every qualifying terminal archive of every global supply is equivalent to P ≠ NP. |

### The conditional trichotomy

Chapter 18 links a refusal of a live ticket, a strict excess in aggregate arithmetic cost, and the existence of a short certificate for the original packet. [The theorem](research/src/FWLoopCase.lean#L45) explicitly requires `handoff`, a way to turn the local discrepancy into responses to a common collection of constraints. **That hypothesis is unproved.** The [original transfer obligation](lean/src/PNP/ArithmeticTransfer.lean) is also open.

The most useful criticism would identify a property of a uniform solver that forces a common commitment while still permitting legitimate changes of witness. The four-input example is a test any such property has to pass.

![The three conditional exits, the return while unchecked rows remain, and the stop at the last row](plates/18-Loop-EN.png)

[Figure 18.1 in Chinese](plates/18-Loop-ZH.png) · [Editable figure](book/figures/closing-loop.tex)

## Download and verify

[Research Lean · ZIP](downloads/Lean-Research-0.4.0-pre4.zip) · [Baseline Lean · ZIP](downloads/Lean-Baseline-0.4.0-pre4.zip) · [Bilingual TeX · ZIP](downloads/Manuscript-0.4.0-pre4.zip)

[SHA-256 manifest](SHA256SUMS.txt) · [Timestamp receipts](timestamps/) · [Verification instructions](timestamps/README.md)

The detached timestamps cover the exact manifest bytes. Its entries include both PDFs, the three archives and the full source checksum list. The evidence establishes a time commitment to those files. It makes no claim about mathematical correctness.

## Reproduce the checks

```sh
python -B examples/terminal/reverse_one.py
cd research
python check_sources.py
python rebuild.py --fetch --root FWReverseSlice
```

The first two checks use Python 3.10+ and its standard library. The Lean build uses Git, Lake and the pinned Lean **4.35.0-rc3** toolchain. A clean build of the local dependency graph can take hours. See [build instructions](research/README.md) for using an existing dependency cache.

The [research snapshot](research/) contains 3,565 Lean sources, including 152 additions since pre3. [Focused verification](research/FocusedChecks.json) covers 473 new axiom queries and 28 retained records. The [earlier baseline](lean/) overlaps with the research snapshot and carries its own [historical audit](lean/Verification.json). These counts do not describe a new full cold build.

[Manuscript source](book/) · [Offline bilingual reader](index.html) · [Verification scope](Verification.json) · [Attribution](research/NOTICE.md)

## 中文导读

第十八章从一个具体问题出发。反设先交出替代码，我们再选它牺牲的旧行。若要求保住共同通过的检查，两个方向各自有解，合在一起却可能无解。沿真实归档走到最后两行，拒绝表变成 `0001`。这一次奇偶变化仍允许四格门价都为 1。

[第十八章原文](book/zh/ch18.tex)给出反设回环、三赢的交接前提，以及改选见证的反例。[第 18 章对应的 Lean 源码](research/README.md)和[中英索引](ProofIndex.tsv)可逐项核查。**本文没有证明 P ≠ NP。**

AI assistance in preparing the bilingual manuscript, examples, proof checks and Lean formalizations is described in [the acknowledgements](book/en/ch20.tex).

