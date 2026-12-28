import AdS5CFT4.SUSY.MarginalQGTPhysical
import AdS5CFT4.SUSY.MarginalQGTBerry

/-! Couple the true two-parameter Berry curvature to
two actual marginal eigenpaths and to the original
integrated scalar-primary insertion normalization.
The frame is a fixed local identification, the packet
closed, and mixed derivative regularity/normalization
explicit. No assertion about unknown additional
connection/contact terms or regulator removal. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalQGT
open MarginalSpectral Complex Real Finset Filter
open scoped ComplexConjugate Topology
variable {I:Type*}[Fintype I][DecidableEq I]

lemma actual_axis_derivatives(S:StateJet I)(P Q:SpectralPath I)
    (X:∀ᶠ t in 𝓝 0,∀i,P.v t i=S.psi t 0 i)
    (Y:∀ᶠ t in 𝓝 0,∀i,Q.v t i=S.psi 0 t i):
    S.dx 0=P.v1 0∧S.dy 0=Q.v1 0:=by
  constructor
  · funext i
    have A:=S.xActual.self_of_nhds i
    have B:=P.v_first.self_of_nhds i
    exact A.unique (B.congr_of_eventuallyEq (X.mono fun t h=>(h i).symm))
  · funext i
    have A:=S.yActual.self_of_nhds i
    have B:=Q.v_first.self_of_nhds i
    exact A.unique (B.congr_of_eventuallyEq (Y.mono fun t h=>(h i).symm))

theorem actual_spectral_Berry(S:StateJet I)(P Q:SpectralPath I){a:I}{E:I→ℝ}
    (F:InitialFrame P a E)(G:InitialFrame Q a E)
    (X:∀ᶠ t in 𝓝 0,∀i,P.v t i=S.psi t 0 i)
    (Y:∀ᶠ t in 𝓝 0,∀i,Q.v t i=S.psi 0 t i):
    deriv (berryY S) 0-deriv (berryX S) 0=2*(gapTensor a E (P.H1 0) (Q.H1 0)).im:=by
  have E0:∀i,S.psi 0 0 i=basisVec a i:=by
    intro i
    rw [←X.self_of_nhds i,F.vector]
    rfl
  rw [actual_berry_curvature S a E0,(actual_axis_derivatives S P Q X Y).1,
    (actual_axis_derivatives S P Q X Y).2]
  unfold curvature
  change _=_
  rw [←actual_gap_squared P Q F G]
  rfl

theorem actual_physical_Berry(S:StateJet I)(P Q:SpectralPath I){a:I}{E:I→ℝ}
    (F:InitialFrame P a E)(G:InitialFrame Q a E)
    (X:∀ᶠ t in 𝓝 0,∀i,P.v t i=S.psi t 0 i)
    (Y:∀ᶠ t in 𝓝 0,∀i,Q.v t i=S.psi 0 t i)
    (C D:I→I→ℂ)(U:∀i j,P.H1 0 i j= -cylinderTransition (C i j))
    (W:∀i j,Q.H1 0 i j= -cylinderTransition (D i j)):
    deriv (berryY S) 0-deriv (berryX S) 0=8*π^4*(gapTensor a E C D).im:=by
  rw [actual_spectral_Berry S P Q F G X Y,←actual_gap_squared P Q F G,
    actual_marginal_QGT P Q F G C D U W]
  rw [Complex.smul_im]
  ring

theorem actual_spectral_geometry_bound(S:StateJet I)(P Q:SpectralPath I){a:I}{E:I→ℝ}
    (F:InitialFrame P a E)(G:InitialFrame Q a E)
    (X:∀ᶠ t in 𝓝 0,∀i,P.v t i=S.psi t 0 i)
    (Y:∀ᶠ t in 𝓝 0,∀i,Q.v t i=S.psi 0 t i):
    (gapTensor a E (P.H1 0) (Q.H1 0)).re^2+
      ((deriv (berryY S) 0-deriv (berryX S) 0)/2)^2≤
        (gapTensor a E (P.H1 0) (P.H1 0)).re*(gapTensor a E (Q.H1 0) (Q.H1 0)).re:=by
  rw [actual_spectral_Berry S P Q F G X Y,←actual_gap_squared P Q F G,
    ←actual_gap_squared P P F F,←actual_gap_squared Q Q G G]
  exact actual_metric_curvature_bound a (P.v1 0) (Q.v1 0)

#print axioms actual_spectral_Berry
#print axioms actual_physical_Berry
#print axioms actual_spectral_geometry_bound
end AdS5CFT4.SUSY.MarginalQGT
