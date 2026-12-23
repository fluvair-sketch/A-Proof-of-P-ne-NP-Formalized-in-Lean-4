# Attribution and scope

Chang Liu (刘畅) · fluvair@gmail.com

This supplementary source collection preserves the original project proofs and selected source dependencies. Several modules adapt material from [Complexitylib V1](https://github.com/SamuelSchlesinger/complexitylib-v1/tree/1d31cd7627ebca5290ae808c15ed74a49d227baa) under the Apache License, Version 2.0. Their source headers record the adaptations.

- [BoxDegree](src/BoxDegree.lean) adapts Samuel Schlesinger's linear counting argument to a basis restricted per row (2026).
- [KnotTime](src/KnotTime.lean) adapts Bolton Bailey's finite-domain read/write steps, retaining the exact transition count (2026).
- [MotionTrace](src/MotionTrace.lean) adapts Samuel Schlesinger's same-except-input synchronization to the observed head location (2026).
- [StretchPad](src/StretchPad.lean) adapts Samuel Schlesinger's composition argument to the actual printed length (2026).
- [SingleClockPhysicalExactProbe](src/PNPBlueprint/SingleClockPhysicalExactProbe.lean) adapts parts of Samuel Schlesinger's clocked universal-machine initialization and seeking proofs (2025).

The [Apache 2.0 licence](LICENSE-Apache-2.0.txt) applies to that material. The external toolchain and libraries are not bundled. Their own terms apply. Internal reuse includes the private mixed-row expansion from PNP.WeightedDet in WeavingLattice, WeavingJointRank and FWModPick. No additional permission for the author's original text or code is implied by inclusion of this attribution.

本说明保留第三方改编代码的署名与许可范围。原稿与项目原创部分的发布许可由作者另行决定。
