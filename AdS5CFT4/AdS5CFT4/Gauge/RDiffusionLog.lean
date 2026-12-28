import AdS5CFT4.Gauge.RDiffusionPhysical

/-! # Second-order R-density dispersion: the actual five-dimensional radial moment
The first profile is the Maxwell resolvent's first source, not the metric
shear source. Integration by parts reduces the rate correction to the
integral of x/(1+x²), fixing its logarithm with no frequency fit. -/
noncomputable section
namespace AdS5CFT4.Gauge.RDiff
open Complex Set Filter MeasureTheory
open BulkSound (S extn ext_val ext_cont primitive primitive_exact rightOp)
open RadialMoment (weighted leftW weighted_int)
open ShearVolterra (Seg clip)
open VectorShear (right)
open scoped Topology Interval

private theorem left_eval (n:ℕ) (X:S) (x:Seg):
    leftW n X x=(∫t in (0:ℝ)..1,((clip t:ℝ):ℂ)^n*X (VectorShear.left x (clip t))):=rfl
private theorem right_eval (n:ℕ) (X:S) (x:Seg):
    rightOp n X x=(∫t in (0:ℝ)..1,((right x (clip t):ℝ):ℂ)^n*X (right x (clip t))):=rfl
private theorem flux_eval (X:S) (x:Seg): fluxOp X x=invB x*(BulkSound.xM x*leftW 1 X x-rightOp 1 X x):=rfl
theorem first_profile (x:Seg) : fluxOp (1:S) x= -1/(2*(1+((x:ℝ):ℂ))*(1+((x:ℝ):ℂ)^2)):=by
  have J:(∫t in (0:ℝ)..1,(t:ℂ))=1/2:=by
    have e:=RadialMoment.weighted_one 1
    rw [weighted_int] at e
    change (∫t in (0:ℝ)..1,(t:ℂ)^1*1)=_ at e
    norm_num at e;exact e
  have a:leftW 1 (1:S) x=1/2:=by
    rw [left_eval];simp only [pow_one,ContinuousMap.one_apply,mul_one]
    rw [←J];apply intervalIntegral.integral_congr;intro t h;rw [uIcc_of_le zero_le_one] at h
    simp [clip,projIcc_of_mem zero_le_one h]
  have b:rightOp 1 (1:S) x=(1+((x:ℝ):ℂ))/2:=by
    rw [right_eval];simp only [pow_one,ContinuousMap.one_apply,mul_one]
    rw [intervalIntegral.integral_congr (g:=fun t:ℝ=>((x:ℝ):ℂ)+(1-((x:ℝ):ℂ))*(t:ℂ)) (by
      intro t h;rw [uIcc_of_le zero_le_one] at h;simp [right,clip,projIcc_of_mem zero_le_one h])]
    rw [intervalIntegral.integral_add (f:=fun _:ℝ=>((x:ℝ):ℂ)) (g:=fun t:ℝ=>(1-((x:ℝ):ℂ))*(t:ℂ)) intervalIntegrable_const ((continuous_const.mul continuous_ofReal).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,J,intervalIntegral.integral_const]
    simp [Complex.real_smul];ring
  rw [flux_eval,a,b];change ((1+((x:ℝ):ℂ))*(1+((x:ℝ):ℂ)^2))⁻¹*(((x:ℝ):ℂ)*(1/2)-(1+((x:ℝ):ℂ))/2)=_
  have h: (1+((x:ℝ):ℂ))≠0:=by exact_mod_cast (show 1+(x:ℝ)≠0 by linarith [x.property.1])
  have h2: (1+((x:ℝ):ℂ)^2)≠0:=by exact_mod_cast (show 1+(x:ℝ)^2≠0 by positivity)
  field_simp [h,h2];ring

private def intU (X:S) (t:ℝ):= -(∫u in t..1,extn X u)
private theorem intUd (X:S) (t:ℝ):HasDerivAt (intU X) (extn X t) t:=by
  have c:=ext_cont X
  apply (intervalIntegral.integral_hasDerivAt_left (a:=t) (b:=1) (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter ..) c.continuousAt).neg.congr_deriv;ring

theorem primitive_moment (X:S):weighted 1 (primitive X)= -weighted 2 X/2:=by
  have U:=continuous_iff_continuousAt.mpr (fun t=>(intUd X t).continuousAt)
  have a:Continuous (fun t:ℝ=>(t:ℂ)*intU X t):=continuous_ofReal.mul U
  have b:Continuous (fun t:ℝ=>(t:ℂ)^2*extn X t):=(continuous_ofReal.pow _).mul (ext_cont X)
  have D (t:ℝ):HasDerivAt (fun u:ℝ=>(u:ℂ)^2*intU X u) (2*((t:ℂ)*intU X t)+(t:ℂ)^2*extn X t) t:=by
    have z:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 t:=(hasDerivAt_id' t).ofReal_comp
    apply ((z.pow 2).mul (intUd X t)).congr_deriv;simp;ring
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1) (fun t _=>D t) (((continuous_const.mul a).add b).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (f:=fun t:ℝ=>2*((t:ℂ)*intU X t)) (g:=fun t:ℝ=>(t:ℂ)^2*extn X t) ((continuous_const.mul a).intervalIntegrable _ _) (b.intervalIntegrable _ _),intervalIntegral.integral_const_mul,←weighted_int] at E
  have m:weighted 1 (primitive X)=(∫ t in (0:ℝ)..1,(t:ℂ)*intU X t):=by
    rw [weighted_int];apply intervalIntegral.integral_congr;intro t h;rw [uIcc_of_le zero_le_one] at h
    let x:Seg:=⟨t,h⟩
    change (t:ℂ)^1*extn (primitive X) t=(t:ℂ)*intU X t
    rw [show t=(x:ℝ) by rfl,ext_val,primitive_exact];simp [intU]
  rw [←m] at E;simp [intU] at E;linear_combination E/2

theorem first_moment : weighted 1 (fluxOp 1)/2-weighted 1 (primitive (fluxOp 1))= -(Real.log 2:ℂ)/8:=by
  let W:=fluxOp (1:S)
  have D (t:ℝ):HasDerivAt (fun t:ℝ=>((Real.log (1+t^2):ℝ):ℂ)) (((2*t/(1+t^2)):ℝ):ℂ) t:=by
    have nz:1+t^2≠0:=by positivity
    apply ((((hasDerivAt_id' t).pow 2).const_add 1).log nz).ofReal_comp.congr_deriv;push_cast;simp
  have integ: (∫t in (0:ℝ)..1,((2*t/(1+t^2):ℝ):ℂ))=(Real.log 2:ℂ):=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>D t)
      ((continuous_ofReal.comp (by fun_prop (disch:=intro x;positivity) : Continuous (fun t:ℝ=>2*t/(1+t^2)))).intervalIntegrable _ _)]
    norm_num
  have ADD: weighted 1 W+weighted 2 W= -(Real.log 2:ℂ)/4:=by
    rw [weighted_int,weighted_int,←intervalIntegral.integral_add (f:=fun t:ℝ=>(t:ℂ)^1*extn W t) (g:=fun t:ℝ=>(t:ℂ)^2*extn W t) (((continuous_ofReal.pow 1).mul (ext_cont W)).intervalIntegrable _ _)
      (((continuous_ofReal.pow 2).mul (ext_cont W)).intervalIntegrable _ _)]
    rw [←integ,show (-(∫t in (0:ℝ)..1,((2*t/(1+t^2):ℝ):ℂ)))/4=(-1/4:ℂ)*(∫t in (0:ℝ)..1,((2*t/(1+t^2):ℝ):ℂ)) by ring,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr;intro t h;rw [uIcc_of_le zero_le_one] at h
    let x:Seg:=⟨t,h⟩
    have v:extn W t= -1/(2*(1+(t:ℂ))*(1+(t:ℂ)^2)):=(ext_val W x).trans (first_profile x)
    change (t:ℂ)^1*extn W t+(t:ℂ)^2*extn W t=(-1/4:ℂ)*((2*t/(1+t^2):ℝ):ℂ)
    rw [v];push_cast
    have n:1+(t:ℂ)≠0:=by exact_mod_cast (show (1+t:ℝ)≠0 by linarith [h.1])
    have n2:1+(t:ℂ)^2≠0:=by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity)
    field_simp [n,n2];ring
  rw [primitive_moment];change weighted 1 W/2- -weighted 2 W/2=_;linear_combination ADD/2
#print axioms first_moment
end AdS5CFT4.Gauge.RDiff
