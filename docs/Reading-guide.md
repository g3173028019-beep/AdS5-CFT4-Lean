# Selected results in AdS₅/CFT₄

[Overview](../README.md) · [Scope](Scope.md) · [Module inventory](Modules.csv) · [Checks](../AdS5CFT4/Checks/README.md)

The links point directly to Lean declarations. Each section separates the input model from the conclusion. For source records use the module name in the inventory. An aggregate in this guide is a sum over indistinguishable states, not an individual-state reconstruction.

## Finite colour

| Input | Derived statement |
|---|---|
| $N=2$. A homogeneous degree-$d$ polynomial in the three quadratic trace coordinates, pulled back by `invPull 2`. Its field degree is $2d$. | [Two-loop identity](../AdS5CFT4/AdS5CFT4/Protected/BKSRankTwoTwoLoopDegree.lean#L29) $D_4=-4dD_2$ on that class. |
| $N=3$ and the specified trace source. | [Commutator witness](../AdS5CFT4/AdS5CFT4/Protected/BKSCommWitnessPhysical.lean#L18) gives a matrix-polynomial evaluation of $-3072$. The rank-two identity cannot be applied to all colour ranks. |
| Any $N$, two flavours, $D_2F=0$. | [Kernel inclusion](../AdS5CFT4/AdS5CFT4/Protected/BKSActualTwoLoopKernel.lean#L35) gives $D_4F=0$. This statement concerns two coefficients. |
| $N\ge4$ and the indicated three-state subspace. | [Rayleigh bounds and critical direction](../AdS5CFT4/AdS5CFT4/Protected/BKSLongRelativeSharp.lean#L63) for the truncated form. The critical value concerns this truncation. |

[Source norm](../AdS5CFT4/AdS5CFT4/Protected/BKSLongAllRankSourceMeasure.lean) · [Finite-colour projection](../AdS5CFT4/AdS5CFT4/Protected/BKSLongAllRankProjection.lean#L21)

## Black hole response

The [ingoing class](../AdS5CFT4/AdS5CFT4/Gauge/STUOpticalAllIngoing.lean#L34) specifies a six-component state approaching the prescribed horizon seed. [Horizon algebra](../AdS5CFT4/AdS5CFT4/Gauge/STUOpticalAllHorizon.lean#L18) checks the residue condition. For the subextremal STU parameters, [existence in the right half-plane](../AdS5CFT4/AdS5CFT4/Gauge/STUOpticalAllResponse.lean#L37) and [uniqueness](../AdS5CFT4/AdS5CFT4/Gauge/STUOpticalAllUnique.lean#L34) relate an arbitrary source to its response. [The nonzero real-frequency theorem](../AdS5CFT4/AdS5CFT4/Gauge/STUOpticalRealBVPComplete.lean#L34) treats the physical frequency axis in its own statement. Uniqueness is within that ingoing class.

The [longitudinal constraint argument](../AdS5CFT4/AdS5CFT4/Gauge/STULongPhysicalClosure.lean#L30) uses a divergence identity and constraint data. The [Evans test](../AdS5CFT4/AdS5CFT4/Gauge/STULongActualEvans.lean) has its own frequency and momentum hypotheses. The [parameter example](../AdS5CFT4/AdS5CFT4/Gauge/STULongParamEvansNonzero.lean) uses a prescribed charge path. Do not infer a theorem on every charged background from this example.

## Ten-dimensional geometry

The [reduced potential](../AdS5CFT4/AdS5CFT4/Moduli/TenS5SL3Potential.lean#L62) first uses a gauge-trace identity. The final theorem in the file supplies it. The [angular calculation](../AdS5CFT4/AdS5CFT4/Moduli/TenS5SL3UpliftMetric.lean#L62) computes the polar and two tangential eigenvalue relations. The [warp and axiodilaton calculation](../AdS5CFT4/AdS5CFT4/Moduli/TenS5SL3UpliftWarp.lean#L58) assumes two volume and warp identities, then derives $\rho^4=ab$, the determinant condition and positivity of the imaginary part. Reconstructing a line element uses the geometric interpretation of these blocks.

## Finite coupling

[The BES integral equation](../AdS5CFT4/AdS5CFT4/Perturbative/BESCuspAllCouplingHilbert.lean#L69) has a unique solution in the specified function space for each real $g$. The [cusp readout](../AdS5CFT4/AdS5CFT4/Perturbative/BESCuspAllCouplingReadout.lean#L8) defines how the solution supplies a physical observable.

[QSC finite-grid selection](../AdS5CFT4/AdS5CFT4/Perturbative/QSCOmegaFamilyFiniteSelection.lean#L42) fixes a positive coupling and a compact trial family. Heights and grid sizes must tend to infinity. The charge residual and uniform sampled residual must tend to zero. Under these assumptions the result extracts a parameter satisfying the stated exact conditions. [The exact equations](../AdS5CFT4/AdS5CFT4/Perturbative/QSCOmegaFamilyPhysicalExact.lean#L13) identify those conditions. The theorem does not supply the approximating sequence or a floating-point error certificate.

## Wilson lines and localization

[Variational ground state](../AdS5CFT4/AdS5CFT4/Localization/CuspLadderBirmanGroundForm.lean#L121) · [Feynman–Hellmann derivative](../AdS5CFT4/AdS5CFT4/Localization/CuspLadderFeynmanHellmann.lean#L83) · [Continuity](../AdS5CFT4/AdS5CFT4/Localization/CuspLadderFeynmanHellmann.lean#L104)

For $0<\varphi<\pi$ and $\kappa>0$ in the scalar ladder model, the derivative of the ground energy is the negative potential expectation. Continuity is proved along the coupling variable. The operator and potential specify the physical sector.

## Inverse problem

[Physical-head inversion](../AdS5CFT4/AdS5CFT4/SUSY/CollinearPrimaryPhysicalHeadInverse.lean#L27) compares two countable spectra satisfying the stated block-shape, summability and primary-head conditions. It assumes equality of a countably infinite family of exact inversion samples. The [common descendant table](../AdS5CFT4/AdS5CFT4/SUSY/CollinearCommonDescendantTable.lean#L60) is derived. [Visible-key inversion](../AdS5CFT4/AdS5CFT4/SUSY/CollinearVisiblePrimaryInverse.lean#L46) recovers equality of aggregated primary weights on nonzero-phase keys. Invisible keys, splitting degenerate states and stability under finite noisy samples lie beyond this implication.
