import AdS5CFT4.Gauge.BulkSoundEFRecoveryODE
/-! General compact master profile transformed to the
regular EF frame, with its actual derivative continuous at r=1.
Combining this with the nondegenerate EF first-order reconstruction
excludes a C⁰/C¹ horizon divergence for any matching trace-free EF
metric solving the full Einstein rows. This does not by itself
construct the matching gauge on the whole UV-to-horizon chart. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.EF
open Complex Real Filter Set
open scoped Topology

def clockD(x:ℝ):ℝ:=1/(1+x)+(1+x)/(1+x^2)
theorem actual_regularClock_d {x:ℝ}(xp:0<x):
    HasDerivAt regularClock (clockD x) x:=by
  have A:=((hasDerivAt_id' x).const_add 1).log (show 1+x≠0 by positivity)
  have B:=((((hasDerivAt_id' x).pow 2).const_add 1).log (show 1+x^2≠0 by positivity)).div_const 2
  have C:=hasDerivAt_arctan x
  unfold regularClock clockD
  apply (A.fun_add B |>.fun_add C).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [show 1+x≠0 by positivity,show 1+x^2≠0 by positivity]
  ring

theorem actual_regularPhase_d {x:ℝ}(xp:0<x)(w:ℂ):
    HasDerivAt (regularPhase w) ((-I*w*(clockD x:ℂ))*regularPhase w x) x:=by
  unfold regularPhase
  apply (((actual_regularClock_d xp).ofReal_comp.const_mul (-I*w)).cexp).congr_deriv
  ring

def transformProfile(w:ℂ)(Y:ℝ→ℂ)(r:ℝ):ℂ:=4*(regularPhase w (1/r)*Y (1/r^2))
def transformProfileD(w:ℂ)(Y Yd:ℝ→ℂ)(r:ℝ):ℂ:=
  4*regularPhase w (1/r)*
    ((I*w*(clockD (1/r):ℂ)/(r:ℂ)^2)*Y (1/r^2)-2/(r:ℂ)^3*Yd (1/r^2))

theorem actual_transform_jet {r:ℝ}(rp:0<r)(w:ℂ){Y Yd:ℝ→ℂ}
    (H:HasDerivAt Y (Yd (1/r^2)) (1/r^2)):
    HasDerivAt (transformProfile w Y) (transformProfileD w Y Yd r) r:=by
  have A:HasDerivAt (fun t:ℝ=>1/t) (-1/r^2) r:=by
    apply ((hasDerivAt_const r (1:ℝ)).fun_div (hasDerivAt_id' r) rp.ne').congr_deriv
    ring
  have B:HasDerivAt (fun t:ℝ=>1/t^2) (-2/r^3) r:=by
    apply ((hasDerivAt_const r (1:ℝ)).fun_div ((hasDerivAt_id' r).pow 2) (pow_ne_zero _ rp.ne')).congr_deriv
    simp only [Pi.pow_apply]
    field_simp [rp.ne'];ring
  have P:HasDerivAt (fun t:ℝ=>regularPhase w (1/t))
      ((-1/r^2:ℝ)•((-I*w*(clockD (1/r):ℂ))*regularPhase w (1/r))) r:=
    (actual_regularPhase_d (one_div_pos.mpr rp) w).scomp r A
  have M:=H.scomp_of_eq r B (by rfl : (1/r^2:ℝ)=1/r^2)
  change HasDerivAt (fun t:ℝ=>Y (1/t^2)) ((-2/r^3:ℝ)•Yd (1/r^2)) r at M
  unfold transformProfile transformProfileD
  apply ((P.fun_mul M).const_mul 4).congr_deriv
  simp [Complex.real_smul]
  push_cast
  field_simp [ofReal_ne_zero.mpr rp.ne']
  ring

set_option maxHeartbeats 500000 in
theorem actual_transform_D_cont(w:ℂ){Y Yd:ℝ→ℂ}
    (HY:ContinuousAt Y 1)(HD:ContinuousAt Yd 1):
    ContinuousAt (transformProfileD w Y Yd) 1:=by
  have P:ContinuousAt (regularPhase w) (1:ℝ):=(actual_regularPhase_d (by norm_num) w).continuousAt
  have H1:ContinuousAt (fun r:ℝ=>1/r) 1:=by fun_prop (disch:=norm_num)
  have H2:ContinuousAt (fun r:ℝ=>1/r^2) 1:=by fun_prop (disch:=norm_num)
  have P1:ContinuousAt (fun r:ℝ=>regularPhase w (1/r)) 1:=P.comp_of_eq (f:=fun r:ℝ=>1/r) H1 (by norm_num)
  have R1:ContinuousAt (fun r:ℝ=>Y (1/r^2)) 1:=HY.comp_of_eq (f:=fun r:ℝ=>1/r^2) H2 (by norm_num)
  have D1:ContinuousAt (fun r:ℝ=>Yd (1/r^2)) 1:=HD.comp_of_eq (f:=fun r:ℝ=>1/r^2) H2 (by norm_num)
  have U:ContinuousAt (fun r:ℝ=>(r:ℂ)) 1:=continuous_ofReal.continuousAt
  have CD:ContinuousAt (fun r:ℝ=>(clockD (1/r):ℂ)) 1:=by
    have W:ContinuousAt (fun r:ℝ=>clockD (1/r)) 1:=by unfold clockD;fun_prop (disch:=norm_num)
    exact continuous_ofReal.continuousAt.comp W
  have A:ContinuousAt (fun r:ℝ=>I*w*(clockD (1/r):ℂ)/(r:ℂ)^2) 1:=
    (CD.const_mul (I*w)).div (U.pow 2) (by norm_num)
  have B:ContinuousAt (fun r:ℝ=>2/(r:ℂ)^3) 1:=continuousAt_const.div (U.pow 3) (by norm_num)
  exact (P1.const_mul 4).mul ((A.mul R1).sub (B.mul D1))

#print axioms actual_transform_jet
#print axioms actual_transform_D_cont
end AdS5CFT4.Gauge.BulkSound.EF
