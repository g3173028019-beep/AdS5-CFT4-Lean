![AdS₅/CFT₄ in Lean](docs/cover.png)

[English](README.md)　·　[AdS/CFT 总览](https://github.com/g3173028019-beep/AdS-CFT-Lean/blob/main/README.zh-CN.md)　·　[定理导读](docs/Reading-guide.md)　·　[共用数学模块](https://github.com/g3173028019-beep/AdS-CFT-Lean/blob/main/docs/Shared.md)　·　[AdS₄/CFT₃ ↗](https://github.com/g3173028019-beep/AdS4-CFT3-Lean/blob/main/README.zh-CN.md)

这个项目借助 AI，使用 Lean 4 形式化 AdS₅/CFT₄ 对应中的一系列数学结果。研究从四维 𝒩 = 4 超对称 Yang–Mills 理论的具体模型出发，延伸到有限耦合可积系统、五维黑洞和十维几何。每一项结果都附有适用条件，完整非微扰对偶仍是开放问题。

**12,836 个物理模块 · 1,068,969 行源码 · Lean 与 Mathlib 4.37.1**

[工程入口](AdS5CFT4/AdS5CFT4.lean) · [源码目录](AdS5CFT4/AdS5CFT4) · [定理检查示例](AdS5CFT4/Checks) · [模块索引](docs/Modules.csv)

## 从一个问题开始

**改变色秩后，一圈和两圈算符之间的关系还能保留多少？**

取色秩二，把[三个二次迹变量](AdS5CFT4/AdS5CFT4/Protected/BKSInvariantTraceCoordinates.lean#L7)的 $d$ 次齐次多项式拉回到场变量上。对这类 $F$，[两圈关系](AdS5CFT4/AdS5CFT4/Protected/BKSRankTwoTwoLoopDegree.lean#L29)为

$$D_4 F = -4d\,D_2 F.$$

到了色秩三，已经可以找到一个[具体的源](AdS5CFT4/AdS5CFT4/Protected/BKSCommWitnessPhysical.lean#L18)，在指定评价下，两个算符的对易子给出 $-3072$。但在双味多项式模型中，有一条[更普遍的关系](AdS5CFT4/AdS5CFT4/Protected/BKSActualTwoLoopKernel.lean#L35)对任意色秩都成立。只要 $D_2F=0$，就有 $D_4F=0$。

## 六个研究方向

| 方向 | 数学问题 | 证明入口 |
|---|---|---|
| 黑洞与输运 | 指定视界条件及边界源后，怎样确定光学响应？ | [STU 边值问题](AdS5CFT4/AdS5CFT4/Gauge/STUOpticalRealBVPComplete.lean#L34) |
| 十维几何 | 怎样从矩阵迹导出约化标量势？ | [SL₃ 扇区](AdS5CFT4/AdS5CFT4/Moduli/TenS5SL3Potential.lean#L62) |
| 有限色秩 | 三态子空间中的两圈贡献有多大？ | [锐界](AdS5CFT4/AdS5CFT4/Protected/BKSLongRelativeSharp.lean#L63) |
| 可积系统 | 对每个实耦合，BES 积分方程是否存在唯一解？ | [存在唯一性](AdS5CFT4/AdS5CFT4/Perturbative/BESCuspAllCouplingHilbert.lean#L69) |
| Wilson 线 | 标量梯形图模型的基态能量如何随耦合改变？ | [基态导数](AdS5CFT4/AdS5CFT4/Localization/CuspLadderFeynmanHellmann.lean#L83) |
| 超共形谱 | 精确的反演数据能确定哪些原初算符的权重？ | [可见权重](AdS5CFT4/AdS5CFT4/SUSY/CollinearPrimaryPhysicalHeadInverse.lean#L27) |

## 如何使用

主工程与 AdS4CFT3 目录保持同级，后者提供 122 个共享依赖。参见[单模块检查命令](README.md#inspect-one-proof)和[六个示例](AdS5CFT4/Checks/README.md)。从仓库根目录运行 `python3 tools/check.py` 可检查文件完整性。

公开版保留了部分入口以外的研究源码，未做整库联合重编译。[核验说明](docs/Scope.md)区分历史构建记录与待核验源码。[源码致谢及第三方许可](docs/ATTRIBUTION.md)
