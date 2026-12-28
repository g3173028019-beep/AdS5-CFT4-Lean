# Inspect individual declarations

From the AdS5CFT4 project directory, fetch the pinned Mathlib cache, build the selected module and run its short inspection file. For example

~~~sh
lake exe cache get
lake build +AdS5CFT4.Protected.BKSRankTwoTwoLoopDegree
lake env lean Checks/RankTwo.lean
~~~

| Inspection file | Target module |
|---|---|
| [RankTwo](RankTwo.lean) | [AdS5CFT4.Protected.BKSRankTwoTwoLoopDegree](../../AdS5CFT4/AdS5CFT4/Protected/BKSRankTwoTwoLoopDegree.lean) |
| [Response](Response.lean) | [AdS5CFT4.Gauge.STUOpticalRealBVPComplete](../../AdS5CFT4/AdS5CFT4/Gauge/STUOpticalRealBVPComplete.lean) |
| [Potential](Potential.lean) | [AdS5CFT4.Moduli.TenS5SL3Potential](../../AdS5CFT4/AdS5CFT4/Moduli/TenS5SL3Potential.lean) |
| [Integral](Integral.lean) | [AdS5CFT4.Perturbative.BESCuspAllCouplingHilbert](../../AdS5CFT4/AdS5CFT4/Perturbative/BESCuspAllCouplingHilbert.lean) |
| [Ladder](Ladder.lean) | [AdS5CFT4.Localization.CuspLadderFeynmanHellmann](../../AdS5CFT4/AdS5CFT4/Localization/CuspLadderFeynmanHellmann.lean) |
| [Inversion](Inversion.lean) | [AdS5CFT4.SUSY.CollinearPrimaryPhysicalHeadInverse](../../AdS5CFT4/AdS5CFT4/SUSY/CollinearPrimaryPhysicalHeadInverse.lean) |

Each file asks Lean to display the type and axiom dependencies of one declaration. These files are entry points for local inspection. No run of them is reported in this edition.
