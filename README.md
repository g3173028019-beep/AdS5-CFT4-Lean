![AdS₅/CFT₄ in Lean](docs/cover.png)

[中文](README.zh-CN.md)　·　[AdS/CFT hub](https://github.com/g3173028019-beep/AdS-CFT-Lean)　·　[Theorem guide](docs/Reading-guide.md)　·　[Shared mathematics](https://github.com/g3173028019-beep/AdS-CFT-Lean/blob/main/docs/Shared.md)　·　[AdS₄/CFT₃ ↗](https://github.com/g3173028019-beep/AdS4-CFT3-Lean)

An AI-assisted Lean 4 library for selected mathematical results in the AdS₅/CFT₄ correspondence. It covers four-dimensional 𝒩 = 4 super Yang–Mills theory, integrability, black hole response and ten-dimensional geometry. The [theorem guide](docs/Reading-guide.md) explains the assumptions behind each example. The full nonperturbative duality remains open.

**12,836 physics modules · 1,068,969 source lines · Lean and Mathlib 4.37.1**

[Project entry](AdS5CFT4/AdS5CFT4.lean) · [Source tree](AdS5CFT4/AdS5CFT4) · [Selected checks](AdS5CFT4/Checks) · [Module index](docs/Modules.csv)

## Begin with a theorem

**Which two-loop identities survive a change of colour rank?** At rank two, take a homogeneous polynomial of degree $d$ in three quadratic trace coordinates and pull it back to the fields. On this class the two dilatation coefficients obey

$$D_4 F = -4d\,D_2 F.$$

At rank three, an explicit source gives a commutator whose evaluation is $-3072$. A weaker relation survives for any colour rank in the two-flavour polynomial model. Every vector killed by $D_2$ is also killed by $D_4$.

[Trace coordinates](AdS5CFT4/AdS5CFT4/Protected/BKSInvariantTraceCoordinates.lean#L7) · [Rank two](AdS5CFT4/AdS5CFT4/Protected/BKSRankTwoTwoLoopDegree.lean#L29) · [Rank three](AdS5CFT4/AdS5CFT4/Protected/BKSCommWitnessPhysical.lean#L18) · [Arbitrary rank](AdS5CFT4/AdS5CFT4/Protected/BKSActualTwoLoopKernel.lean#L35)

## Explore six directions

| Direction | Question | Lean example |
|---|---|---|
| Black hole response | What fixes the optical response to a prescribed boundary source? | [STU boundary problem](AdS5CFT4/AdS5CFT4/Gauge/STUOpticalRealBVPComplete.lean#L34) |
| Ten-dimensional geometry | How does the matrix trace reduce to a scalar potential? | [Selected SL₃ sector](AdS5CFT4/AdS5CFT4/Moduli/TenS5SL3Potential.lean#L62) |
| Finite rank | How large can the two-loop term be on a three-state space? | [Sharp bounds](AdS5CFT4/AdS5CFT4/Protected/BKSLongRelativeSharp.lean#L63) |
| Integrability | Does the BES equation have a unique solution for each real coupling? | [Integral equation](AdS5CFT4/AdS5CFT4/Perturbative/BESCuspAllCouplingHilbert.lean#L69) |
| Wilson lines | How does the ground energy change with coupling? | [Scalar ladder derivative](AdS5CFT4/AdS5CFT4/Localization/CuspLadderFeynmanHellmann.lean#L83) |
| Superconformal spectra | Which primary weights are determined by exact inversion data? | [Visible weights](AdS5CFT4/AdS5CFT4/SUSY/CollinearPrimaryPhysicalHeadInverse.lean#L27) |

## Inspect one proof

Keep both project directories together. The sibling [AdS4CFT3](AdS4CFT3) supplies 122 shared modules. With elan and Git available, enter the repository and run

```sh
cd AdS5CFT4
lake exe cache get
lake build +AdS5CFT4.Protected.BKSRankTwoTwoLoopDegree
lake env lean Checks/RankTwo.lean
```

The last command prints the theorem type and its axiom dependencies. [Five more examples](AdS5CFT4/Checks/README.md) use the same pattern. To check file integrity from the repository root, run `python3 tools/check.py`.

This source edition includes material outside the main import list. The [scope note](docs/Scope.md) distinguishes historical records from a fresh build. No full build of this edition has been run.

[Source credits and third-party licenses](docs/ATTRIBUTION.md)
