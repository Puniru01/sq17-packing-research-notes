# 17 个单位正方形装填的阶段结果

任务 `L-square-packing-cut-32a50befccc6c78550099f21` 要求证明边长 4.67553 的正方形装不下 17 个各自任意旋转的闭单位正方形，允许边界相切。我们做出了一个可以单文件重放的占区排除证明，同时找到了临界占区里一组必须满足的角度条件。如何把局部证明推广到所有摆法，仍是这份工作的主要缺口。

精确最优边长约为 4.675530093604551。Oscar Fitzharding 已发布完整最优性证明，并说明了大规模有限部分采用的原生计算核验方式。这里的 F2 证明使用其闭多边形分区与方块分离引理，保留原 MIT 许可，并给出一条适用 Lean 4.36 内核直接核验的局部路线。[上游项目与作者说明](https://github.com/ofitzharding/sq17-lean)

## F2 的完整局部证明

在稍大的 4.676 容器内，不能给 11 个不同的单位正方形分别指派区号 0、1、4、6、8、12、16、17、18、19、20，使每块中心都落在对应的闭多边形中。方块可以独立旋转。证明针对连续位置和角度，处理了处在区界、格界和恰好相切的情形。单文件还将这个引理直接接到了 4.67553 题面的墙界和内部不交条件。[Lean 证明](f2/F2Standalone.lean) · [中文说明与公理报告](f2/F2_REPORT.txt)

以闭矩形覆盖各区的中心。每块方块的内切圆和受墙约束的内接轴平行正方形提供三种碰撞判据。556 条矩形排除最后覆盖了区号 12 的整个初始域。单文件为 338,106 字节，在 Windows 实测编译 89.2 秒、峰值 2.50 GiB，另行运行 `leanchecker` 重放为 84.6 秒、峰值 1.54 GiB。几何定理的公理报告仅列 `propext`、`Classical.choice` 和 `Quot.sound`。[编译记录](f2/metrics-F2Standalone.json) · [重放记录](f2/metrics-ReplayF2Standalone.json)

## 全局筛选和临界占区

- 七组禁形在先前本地筛选的基础上净排除了 2,427 个占区对称类别，剩余 30,278 类。F2 已经计入这次统计。每类仍代表可连续移动、转动的一整族摆法。[证明与去重口径](global/PROOF_OF_CERTIFIED_RESULTS.txt) · [剩余类别清单](global/remaining_orbits.txt)
- 在参考摆法附近已有六块投影链的代数下界。后续排除了相应中心邻域内只要求 9、13 两块近同向的子类。[条件下界的 Lean 源码](research-work/square-packing-467553-round06/ExactCriticalFamily.lean) · [邻域证明](critical/PROOF.txt)
- 对实际标签方向 3439615、规范代表 1900015，最后一轮只取 `(1,1)` 分支。这里额外要求 0 号方块中心高度大于 0.894，3 号方块中心高度小于 3.78153。左侧四块 0、2、8、3 中至少有一块的最近水平边转角满足 `|sin φ| > 23/200`。还排除了一个九块同时落在指定中心盒和角区间的组合。[分支证明](branch11/PROOF.txt) · [九块排除证书](branch11/components/shared_center/PROJECTED_NOGOOD.json)

最后的有限外覆盖保留了 23,782 个单块状态。每对方块在盒内各自能找到兼容位置，仍未解决 17 块能否同时使用同一套中心和方向。按左侧四块中首个跨过角度阈值的方块及其转角符号分类，还有 8 支开放。已保留一个满足分支条件的真实四块摆法，便于继续研究的人测试新判据。[全分支简报](branch11/REPORT.txt) · [8 个开放分支](branch11/OPEN_BRANCHES.json)

## 复核

Lean 环境为 4.36.0，Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。将 `f2/F2Standalone.lean` 放在已装好该版本 Mathlib、已有 `.lake/build/lib/lean` 的工程根目录，运行

```text
lake env lean -j 1 -o .lake/build/lib/lean/F2Standalone.olean F2Standalone.lean
lake env leanchecker -v F2Standalone
```

在本仓库根目录运行以下两条命令可分别重放 F2 矩形证书和最后一轮的五项离线核查。第一条只需 Python 标准库。第二条还需要 NumPy。

```text
python -B f2/verify_rectangles.py
python -B branch11/replay.py
```

本次分享作为阶段研究记录。原题还缺一份覆盖全部摆法、符合平台验收要求的证明。
