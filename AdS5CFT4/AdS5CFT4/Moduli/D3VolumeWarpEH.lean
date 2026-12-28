import AdS5CFT4.Moduli.D3VolumeWarpAnsatz
import AdS5CFT4.Moduli.RGWallEinstein
/-! Independent Einstein-Hilbert density and kinetic normalization of
the overall S⁵ volume mode on the actual radial domain wall. The
self-dual RR contribution is deliberately NOT substituted into an
on-shell F² pseudo-action; its potential came from the separate actual
Einstein equations. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp
open Real Matrix MeasureTheory Ix Filter
open scoped BigOperators Topology

def warpedProductDensity(L U:ℝ)(G:AdS5CFT4.Moduli.Metric5):ℝ:=
  sqrt |(Matrix.fromBlocks (exp (-10*U/3)•G) (0:AdS5CFT4.Moduli.Metric5) 0
    ((breathingRadius L U)^2•(1:AdS5CFT4.Moduli.Metric5))).det|
theorem actual_volume_density {L:ℝ}(lp:0<L)(U:ℝ)(G:AdS5CFT4.Moduli.Metric5):
    warpedProductDensity L U G=L^5*exp (-10*U/3)*sqrt |G.det|:=by
  unfold warpedProductDensity
  rw [AdS5CFT4.Moduli.product_volume_density _ (show 0<breathingRadius L U by unfold breathingRadius;positivity)]
  rw [Matrix.det_smul,Fintype.card_fin,abs_mul,abs_of_pos (by positivity :0<(exp (-10*U/3))^5),
    sqrt_mul (by positivity :0≤(exp (-10*U/3))^5)]
  have sq:sqrt ((exp (-10*U/3))^5)=exp (-25*U/3):=by
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [←exp_natCast_mul,←exp_natCast_mul];push_cast;ring_nf
  rw [sq]
  unfold breathingRadius
  rw [mul_pow,←exp_natCast_mul]
  have h:exp (5*U)*exp (-25*U/3)=exp (-10*U/3):=by rw [←exp_add];ring_nf
  calc _=L^5*(exp (5*U)*exp (-25*U/3))*sqrt |G.det|:=by push_cast;ring
    _=_:=by rw [h]

def scalar10(L:ℝ)(A U:ℝ→ℝ)(t:ℝ):ℝ:=sum10 (fun i=>breathingRicci L A U t i i)
def reducedCurvature(L U a u app upp:ℝ):ℝ:=
  -8*app-20*a^2+10/3*scalarBox a u upp-40/3*u^2+5*curvedS L U
theorem actual_scaled_scalar_curvature {L R t:ℝ}(lp:0<L)(ht:R<t)
    {A U Ap Up:ℝ→ℝ}{app upp:ℝ}
    (dA:∀r>R,HasDerivAt A (Ap r) r)(dU:∀r>R,HasDerivAt U (Up r) r)
    (ddA:HasDerivAt Ap app t)(ddU:HasDerivAt Up upp t):
    scalar10 L A U t=exp (10*U t/3)*reducedCurvature L (U t) (Ap t) (Up t) app upp:=by
  unfold scalar10
  simp only [actual_breathing_Ricci lp ht dA dU ddA ddU,sum10,scaledRicci]
  simp [Localized.δ,Finset.sum_const,reducedCurvature,scaledRR,scaledXX,scaledSS,scalarBox]
  ring

/-- Actual measured volume times true curvature, with arbitrary
external determinant and the actual sphere volume integral. -/
def measuredEH(L U K:ℝ)(G:AdS5CFT4.Moduli.Metric5):ℝ:=
  ∫ _ :AdS5CFT4.Moduli.FiveSphere,warpedProductDensity L U G*K ∂AdS5CFT4.Moduli.sphereMeasure
theorem measured_EH_reduction {L R t:ℝ}(lp:0<L)(ht:R<t)
    {A U Ap Up:ℝ→ℝ}{app upp:ℝ}
    (dA:∀r>R,HasDerivAt A (Ap r) r)(dU:∀r>R,HasDerivAt U (Up r) r)
    (ddA:HasDerivAt Ap app t)(ddU:HasDerivAt Up upp t)
    (G:AdS5CFT4.Moduli.Metric5):
    measuredEH L (U t) (scalar10 L A U t) G=
      π^3*L^5*sqrt |G.det| *
        (AdS5CFT4.Moduli.RGWall.scalarCurv A t+10/3*scalarBox (Ap t) (Up t) upp-
          40/3*(Up t)^2+20/L^2*exp (-16*U t/3)):=by
  have e:∀ᶠ r in 𝓝 t,HasDerivAt A (Ap r) r:=(lt_mem_nhds ht).mono (fun r hr=>dA r hr)
  rw [AdS5CFT4.Moduli.RGWall.actual_scalar_curvature e (dA t ht) ddA]
  unfold measuredEH
  rw [actual_volume_density lp,actual_scaled_scalar_curvature lp ht dA dU ddA ddU]
  simp [AdS5CFT4.Moduli.fiveSphere_area,smul_eq_mul,reducedCurvature,curvedS]
  have h:exp (-10*U t/3)*exp (10*U t/3)=1:=by rw [←exp_add];ring_nf;simp
  simp only [neg_mul] at h ⊢
  linear_combination (π^3*L^5*sqrt |G.det| *
    (-(8*app)-20*(Ap t)^2+10/3*scalarBox (Ap t) (Up t) upp-
      40/3*(Up t)^2+20/L^2*exp (-(16*U t)/3)))*h

/-- Actual external density-weighted □U is a total derivative; hence
the independently computed EH kinetic coefficient is 40/3 (or
canonical scalar √(80/3)U), modulo this explicit boundary term. -/
theorem box_boundary_jet {A Up:ℝ→ℝ}{t a upp:ℝ}
    (dA:HasDerivAt A a t)(ddU:HasDerivAt Up upp t):
    HasDerivAt (fun r=>exp (4*A r)*Up r) (exp (4*A t)*scalarBox a (Up t) upp) t:=by
  apply (((dA.const_mul 4).exp).mul ddU).congr_deriv
  unfold scalarBox;ring
#print axioms actual_volume_density
#print axioms actual_scaled_scalar_curvature
#print axioms measured_EH_reduction
#print axioms box_boundary_jet
end AdS5CFT4.Moduli.VolumeWarp
