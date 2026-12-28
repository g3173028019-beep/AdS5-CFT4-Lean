import AdS5CFT4.Gauge.SphereTensorAverageBinding
import AdS5CFT4.Gauge.SphereTensorStatic
/-! Bind the genuine fixed point to the original spherical tensor
radial Sturm equation. The compact average is exact, not a fitted
ODE. Normalize at the actual UV limit after solving at horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereTensor
open AdS5CFT4.Gauge.ShearVolterra (Seg clip clipC)
open AdS5CFT4.Moduli.Global Real Filter Set
open scoped Topology Interval
def profile(a:ℝ)(ha:2<a):ℝ→ℝ:=primitive a (sol a ha)
theorem profile_agrees {a:ℝ}(ha:2<a)(x:Seg):profile a ha x=sol a ha x:=by
  exact congrArg (fun f:Space=>f x) (fixed ha)
theorem profile_jet {a:ℝ}(ha:2<a)(x:ℝ):
    HasDerivAt (profile a ha) (liftDeriv a (sol a ha) x) x:=
  primitive_jet (by linarith) _ x
def compactF(a x:ℝ):ℝ:=x*(a/(1-x)+a+1)
def compactFlux(a:ℝ)(ha:2<a)(x:ℝ):ℝ:=compactF a x*deriv (profile a ha) x
theorem compactFlux_value {a x:ℝ}(ha:2<a)(hx:0<x)(hu:x<1):
    compactFlux a ha x=2*cumulative (sol a ha) x:=by
  let X:Seg:=⟨x,⟨hx.le,hu.le⟩⟩
  have E:=actual_weighted_substitution (sol a ha) (x:=X) hx hu
  change cumulative (sol a ha) x=x/(1-x)*avg (sol a ha) X at E
  have P:clip x=X:=projIcc_of_mem zero_le_one X.property
  unfold compactFlux
  rw [(profile_jet ha x).deriv,liftDeriv,P,derivOp,E]
  change compactF a x*(coef a X*avg (sol a ha) X)=_
  unfold compactF coef
  change x*(a/(1-x)+a+1)*(2/(a+(1-x)*(a+1))*avg (sol a ha) X)=_
  have D:0<a+(1-x)*(a+1):=add_pos_of_pos_of_nonneg (by linarith) (by positivity [sub_pos.mpr hu])
  field_simp [(sub_pos.mpr hu).ne',D.ne'] <;>ring
theorem compactFlux_jet {a x:ℝ}(ha:2<a)(hx:0<x)(hu:x<1):
    HasDerivAt (compactFlux a ha) (2*profile a ha x/(1-x)^2) x:=by
  have P:clip x=⟨x,⟨hx.le,hu.le⟩⟩:=projIcc_of_mem zero_le_one ⟨hx.le,hu.le⟩
  have Q:(clip x:ℝ)=x:=congrArg Subtype.val P
  have E:(compactFlux a ha)=ᶠ[𝓝 x](fun t=>2*cumulative (sol a ha) t):=by
    filter_upwards [Ioo_mem_nhds hx hu] with t ht
    exact compactFlux_value ha ht.1 ht.2
  have H:=((cumulative_jet (sol a ha) hx.le hu).const_mul 2).congr_of_eventuallyEq E
  apply H.congr_deriv
  unfold weighted
  rw [←profile_agrees ha (clip x),Q]
  ring
theorem compact_second {a x:ℝ}(ha:2<a)(hx:0<x)(hu:x<1):
    DifferentiableAt ℝ (deriv (profile a ha)) x:=by
  have E:deriv (profile a ha)=ᶠ[𝓝 x](fun t=>compactFlux a ha t/compactF a t):=by
    filter_upwards [Ioo_mem_nhds hx hu] with t ht
    have N:0<compactF a t:=by unfold compactF;positivity [show 0<a by linarith,ht.1,sub_pos.mpr ht.2]
    unfold compactFlux
    field_simp [N.ne']
  have D:DifferentiableAt ℝ (compactF a) x:=by
    unfold compactF
    have N:DifferentiableAt ℝ (fun t:ℝ=>a/(1-t)) x:=by
      have A:DifferentiableAt ℝ (fun _:ℝ=>a) x:=differentiableAt_const _
      have B:DifferentiableAt ℝ (fun t:ℝ=>1-t) x:=by fun_prop
      exact A.div B (sub_pos.mpr hu).ne' 
    apply (differentiableAt_id.mul ((N.add_const a).add_const 1))
  have P:0<compactF a x:=by unfold compactF;positivity [show 0<a by linarith,sub_pos.mpr hu]
  exact ((compactFlux_jet ha hx hu).differentiableAt.div D P.ne').congr_of_eventuallyEq E
def radialX(H r:ℝ):ℝ:=1-H^2/r^2
def radialXD(H r:ℝ):ℝ:=2*H^2/r^3
theorem radialX_jet {H r:ℝ}(hr:0<r):HasDerivAt (radialX H) (radialXD H r) r:=by
  have D:=((hasDerivAt_const r (H^2)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr.ne'))
  convert (hasDerivAt_const r (1:ℝ)).sub D using 1
  · rfl
  · unfold radialXD
    norm_num
    field_simp [hr.ne'] <;>ring
theorem radialX_inside {H r:ℝ}(hp:0<H)(hr:H<r):0<radialX H r∧radialX H r<1:=by
  have rp:=hp.trans hr
  have P:0<H^2/r^2:=div_pos (sq_pos_of_pos hp) (sq_pos_of_pos rp)
  have Q:H^2/r^2<1:=(div_lt_one (sq_pos_of_pos rp)).2 (pow_lt_pow_left₀ hr hp.le (by norm_num))
  unfold radialX
  exact ⟨sub_pos.mpr Q,by linarith⟩
theorem radial_lapse_bound {L H r:ℝ}(hl:0<L)(hp:0<H)(hr:H<r):
    F L (mass L H) r=compactF (H^2/L^2) (radialX H r):=by
  unfold F mass compactF radialX
  have rp:=hp.trans hr
  field_simp [hl.ne',hp.ne',rp.ne'] <;>ring
def radialProfile(L H:ℝ)(ha:2<H^2/L^2)(r:ℝ):ℝ:=profile (H^2/L^2) ha (radialX H r)
theorem radial_profile_jet {L H r:ℝ}(ha:2<H^2/L^2)(hr:0<r):
    HasDerivAt (radialProfile L H ha)
      (deriv (profile (H^2/L^2) ha) (radialX H r)*radialXD H r) r:=by
  have A:=profile_jet ha (radialX H r)
  rw [←A.deriv] at A
  exact A.comp r (radialX_jet hr)
theorem original_flux_identity {L H r:ℝ}(hl:0<L)(hp:0<H)(hr:H<r)(ha:2<H^2/L^2):
    radialFlux L H (radialProfile L H ha) r=2*H^2*compactFlux (H^2/L^2) ha (radialX H r):=by
  rw [radialFlux,(radial_profile_jet ha (hp.trans hr)).deriv,radialP,radial_lapse_bound hl hp hr]
  unfold compactFlux radialXD
  field_simp [(hp.trans hr).ne'] <;>ring
theorem original_static_ode {L H r:ℝ}(hl:0<L)(hp:0<H)(hr:H<r)(ha:2<H^2/L^2):
    HasDerivAt (radialFlux L H (radialProfile L H ha)) (8*r*radialProfile L H ha r) r:=by
  obtain ⟨A,B⟩:=radialX_inside hp hr
  have J:HasDerivAt (fun r=>2*H^2*compactFlux (H^2/L^2) ha (radialX H r))
      (2*H^2*(2*profile (H^2/L^2) ha (radialX H r)/(1-radialX H r)^2*radialXD H r)) r:=
    ((compactFlux_jet ha A B).comp r (radialX_jet (hp.trans hr))).const_mul _
  have E:(radialFlux L H (radialProfile L H ha))=ᶠ[𝓝 r]
      (fun r=>2*H^2*compactFlux (H^2/L^2) ha (radialX H r)):=by
    filter_upwards [Ioi_mem_nhds hr] with v hv
    exact original_flux_identity hl hp hv ha
  apply (J.congr_of_eventuallyEq E).congr_deriv
  unfold radialProfile
  generalize profile (H^2/L^2) ha (radialX H r)=u
  unfold radialX radialXD
  field_simp [hp.ne',(hp.trans hr).ne'] <;>ring
#print axioms compactFlux_value
#print axioms compact_second
#print axioms original_static_ode
end AdS5CFT4.Gauge.SphereTensor
