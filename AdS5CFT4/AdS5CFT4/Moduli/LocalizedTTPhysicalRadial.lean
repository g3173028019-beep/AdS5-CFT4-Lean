import AdS5CFT4.Moduli.LocalizedTTJetConstraints
import AdS5CFT4.Moduli.D3RRStress
/-! Selected l=1 static radial equation at the internal north pole.
The external true Ricci variation and the independently computed
internal angular Christoffel derivative are combined. At this point
all mixed external/internal Christoffels vanish (∂Y=0, sphere fixed);
the new radial Ricci term is precisely internalRadialRicci. The
Lorentzian continuation changes the time metric sign, not the mixed
r-r expression; RR stress in its actual orthonormal frame is constant.
This is a necessary radial row, not the full ten-dimensional spectral
problem or a proof of a globally regular GL zero mode. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized.GL
open Localized Filter Real Matrix
open scoped Topology BigOperators

def northRadialRicci(L:ℝ)(F A B C:ℝ→ℝ)(u e:ℝ):ℝ:=
  warpRicciMixedRR (timeWarp F A e) (radialWarp F B e) (sphereWarp C e) u+
    internalRadialRicci L (1/F u) e (B u)

theorem mixed_external_TT_variation {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u)
    {A B C Ap Bp Cp:ℝ→ℝ}{App Bpp Cpp:ℝ}
    (jA:∀t>H,HasDerivAt A (Ap t) t)(jB:∀t>H,HasDerivAt B (Bp t) t)
    (jC:∀t>H,HasDerivAt C (Cp t) t)
    (ddA:HasDerivAt Ap App u)(ddB:HasDerivAt Bp Bpp u)(ddC:HasDerivAt Cp Cpp u)
    (TT:∀t>H,mixedTrace (A t) (B t) (C t)=0∧
      ∀j,mixedDiv (Global.F L (Global.mass L H)) A B C t j=0):
    HasDerivAt (fun e=>warpRicciMixedRR
      (timeWarp (Global.F L (Global.mass L H)) A e)
      (radialWarp (Global.F L (Global.mass L H)) B e) (sphereWarp C e) u)
      (radialEinsteinTT (Global.F L (Global.mass L H)) A B C u/2) 0:=by
  let F:=Global.F L (Global.mass L H)
  let Fp:=Global.FD L (Global.mass L H)
  let Fpp:=Global.FDD L (Global.mass L H) u
  let g:=sampledBackground F Fp u Fpp
  let h:=sampledPerturbation A B C Ap Bp Cp u App Bpp Cpp
  have ff:∀t>H,0<F t:=fun _ ht=>exterior_lapse_pos lp hp ht
  have dF:∀t>H,HasDerivAt F (Fp t) t:=fun _ ht=>Global.dF _ _ (hp.trans ht)
  have ddF:HasDerivAt Fp Fpp u:=Global.ddF _ _ (hp.trans hu)
  have eq:(fun e=>warpRicciMixedRR (timeWarp F A e) (radialWarp F B e) (sphereWarp C e) u)=deformedExterior g h:=by
    funext e
    exact deformed_external_Ricci hp hu ff dF jA jB jC ddF ddA ddB ddC e
  have hh:=actual_TT_jets hp hu ff dF jA jB jC ddF ddA ddB ddC TT
  have h1:=on_TT_jets (g:=g) (hp.trans hu) (ff u hu) h hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
  have dBp:deriv B=ᶠ[𝓝 u] Bp:=by
    filter_upwards [lt_mem_nhds hu] with t ht
    exact (jB t ht).deriv
  have dBpp:HasDerivAt (deriv B) Bpp u:=ddB.congr_of_eventuallyEq dBp
  have h2:radialEinsteinTT F A B C u=independentlyContracted g h:=
    actual_radial_EinsteinTT lp hp hu (jA u hu) (jB u hu) (jC u hu) dBpp
  rw [eq]
  apply (actual_exterior_variation (ff u hu) h).congr_deriv
  linarith

theorem north_Ricci_linear {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u)
    {A B C Ap Bp Cp:ℝ→ℝ}{App Bpp Cpp:ℝ}
    (jA:∀t>H,HasDerivAt A (Ap t) t)(jB:∀t>H,HasDerivAt B (Bp t) t)
    (jC:∀t>H,HasDerivAt C (Cp t) t)
    (ddA:HasDerivAt Ap App u)(ddB:HasDerivAt Bp Bpp u)(ddC:HasDerivAt Cp Cpp u)
    (TT:∀t>H,mixedTrace (A t) (B t) (C t)=0∧
      ∀j,mixedDiv (Global.F L (Global.mass L H)) A B C t j=0):
    HasDerivAt (northRadialRicci L (Global.F L (Global.mass L H)) A B C u)
      ((radialEinsteinTT (Global.F L (Global.mass L H)) A B C u+5/L^2*B u)/2) 0:=by
  have h:=mixed_external_TT_variation lp hp hu jA jB jC ddA ddB ddC TT
  have w:=linear_internal_mass lp (one_div_pos.mpr (exterior_lapse_pos lp hp hu)) (B u)
  apply (h.add w).congr_deriv
  ring

/-- Determinant of the genuine local Lorentzian external metric diagonal
at the S³ chart origin, for arbitrary internal harmonic value q. Its
volume does not change for trace-free perturbations (not merely to
linear order). This is the determinant factor multiplying the fixed
round S³ chart density at general angular position. -/
def lorentzDeformedDiag(f u e q A B C:ℝ):Fin 5→ℝ:=
  ![-f*exp (e*q*A),exp (e*q*B)/f,u^2*exp (e*q*C),u^2*exp (e*q*C),u^2*exp (e*q*C)]
theorem tracefree_external_det {f:ℝ}(fp:0<f)(u e q A B C:ℝ)(tr:A+B+3*C=0):
    (Matrix.diagonal (lorentzDeformedDiag f u e q A B C)).det= -u^6:=by
  rw [Matrix.det_diagonal]
  simp [lorentzDeformedDiag,Fin.prod_univ_succ]
  have h:exp (e*q*A)*exp (e*q*B)*exp (e*q*C)*exp (e*q*C)*exp (e*q*C)=1:=by
    rw [←exp_add,←exp_add,←exp_add,←exp_add]
    have e0:e*q*A+e*q*B+e*q*C+e*q*C+e*q*C=0:=by linear_combination (e*q)*tr
    rw [e0,exp_zero]
  field_simp [fp.ne']
  linear_combination u^6*h

def rrMixedSource(L metricRR:ℝ):ℝ:=
  (metricRR*AdS5CFT4.Moduli.IIB.RR.RRstress (4/L) 1 1)/metricRR
theorem exact_RR_radial_source {L metricRR:ℝ}(lp:0<L)(gp:0<metricRR):
    rrMixedSource L metricRR= -4/L^2:=by
  unfold rrMixedSource
  rw [AdS5CFT4.Moduli.IIB.RR.ordered_contraction]
  norm_num [AdS5CFT4.Moduli.IIB.RR.orientWeight,AdS5CFT4.Moduli.IIB.RR.aSet,
    AdS5CFT4.Moduli.IIB.RR.eta]
  field_simp [gp.ne',lp.ne']

/-- At a putative smooth static l=1 IIB perturbation with unchanged
self-dual volume-form flux, the north radial Einstein equation requires
the following independently derived differential row to vanish.
This is a selected necessary condition; other polarizations/boundary
conditions do not follow from it. -/
theorem necessary_l1_radial {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u)
    {A B C Ap Bp Cp:ℝ→ℝ}{App Bpp Cpp:ℝ}
    (jA:∀t>H,HasDerivAt A (Ap t) t)(jB:∀t>H,HasDerivAt B (Bp t) t)
    (jC:∀t>H,HasDerivAt C (Cp t) t)
    (ddA:HasDerivAt Ap App u)(ddB:HasDerivAt Bp Bpp u)(ddC:HasDerivAt Cp Cpp u)
    (TT:∀t>H,mixedTrace (A t) (B t) (C t)=0∧
      ∀j,mixedDiv (Global.F L (Global.mass L H)) A B C t j=0)
    (linearizedRadial:HasDerivAt (northRadialRicci L (Global.F L (Global.mass L H)) A B C u) 0 0):
    radialEinsteinTT (Global.F L (Global.mass L H)) A B C u+5/L^2*B u=0:=by
  have h:=north_Ricci_linear lp hp hu jA jB jC ddA ddB ddC TT
  have e:=h.unique linearizedRadial
  linarith
#print axioms mixed_external_TT_variation
#print axioms north_Ricci_linear
#print axioms tracefree_external_det
#print axioms exact_RR_radial_source
#print axioms necessary_l1_radial
end AdS5CFT4.Moduli.Localized.GL
