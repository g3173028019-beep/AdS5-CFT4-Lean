import AdS5CFT4.Moduli.TrailingCompactFlux
/-! The string-specific first retarded derivative, including its reactive
part. For d=2 the exact horizon-regular seed reduces to 1/(1+x²), and the
first integrated momentum/admittance difference has no inverse trigonometric
term: its integrand is precisely 1/t² along the exterior. -/
noncomputable section
namespace AdS5CFT4.Moduli.Trailing.Volterra
open AdS5CFT4.Gauge.ShearVolterra Real Filter Set MeasureTheory
open scoped Topology Interval
def tangent (s:ℂ)(t:ℝ):ℂ:=(srcSeed 2 (clip t):ℂ)-wintegralOp 2 (slope 2 s) (clip t)/(q (clip t):ℂ)
def coeff (s:ℂ)(x:ℝ):ℂ:=∫ t in x..1, tangent s t*(1+1/(t:ℂ)^2)
theorem tangent_cont (s:ℂ):Continuous (tangent s):=by
  have qc:Continuous q:=by unfold q;fun_prop
  have Q(x:Seg):0<q x:=zero_lt_one.trans_le (q_one x)
  have sc:Continuous (srcSeed 2):=by unfold srcSeed geom;fun_prop (disch:=intro x;exact (Q x).ne')
  exact ((Complex.continuous_ofReal.comp sc).comp clipC).sub
    (((woperator_cont 2 _).comp clipC).div ((Complex.continuous_ofReal.comp qc).comp clipC)
      (fun x=>Complex.ofReal_ne_zero.mpr (Q (clip x)).ne'))
theorem true_tangent {s:ℂ}(small:‖s‖<1/4)(t:ℝ):
    liftSlope 2 s t=s*tangent s t:=by
  exact (congrArg (fun f:Space=>f (clip t)) (slope_fixed 2 small)).symm
theorem rational_seed (t:ℝ)(h:t∈Icc (0:ℝ) 1):srcSeed 2 (clip t)=1/(1+t^2):=by
  have e : (clip t:ℝ)=t:=congrArg Subtype.val (projIcc_of_mem zero_le_one h)
  change (geom 2 (clip t:ℝ))/(1+(clip t:ℝ)+(clip t:ℝ)^2+(clip t:ℝ)^3)=_
  rw [e];simp only [geom,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,pow_zero,pow_one]
  have n:=h.1;field_simp [ne_of_gt (by positivity:0<1+t+t^2+t^3),ne_of_gt (by positivity:0<1+t^2)];ring
theorem tangent_error (s:ℂ){t:ℝ}(h:t∈Icc (0:ℝ) 1):
    ‖tangent s t-((1/(1+t^2):ℝ):ℂ)‖≤4*‖s‖:=by
  rw [←rational_seed t h,tangent,sub_sub_cancel_left,norm_neg,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le (q_one _))]
  exact (div_le_self (norm_nonneg _) (q_one _)).trans ((wop_bound 2 _ _).trans
    (by linarith [slope_bound 2 s]))
private theorem gf_int (s:ℂ){x:ℝ}(hx:0<x)(hu:x≤1):IntervalIntegrable (g 2 s) volume x 1:=by
  apply ContinuousOn.intervalIntegrable;intro t ht;rw [uIcc_of_le hu] at ht
  exact ((slope_cont 2 s).continuousAt.div (Complex.continuous_ofReal.pow 2).continuousAt
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hx.trans_le ht.1).ne'))).continuousWithinAt
theorem actual_jet {s:ℂ}(small:‖s‖<1/4){x:ℝ}(hx:0<x)(hu:x≤1):
    P 2 s x-profile 2 s x=s*coeff s x:=by
  simp only [P,profile,coeff];rw [←intervalIntegral.integral_const_mul]
  rw [show (1+(∫ t in x..1,g 2 s t)-(1-∫ t in x..1,liftSlope 2 s t))=
      (∫ t in x..1,g 2 s t)+(∫ t in x..1,liftSlope 2 s t) by ring]
  rw [←intervalIntegral.integral_add (gf_int s hx hu) ((slope_cont 2 s).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr;intro t _
  simp only [Pi.add_apply,g,show (2:Fin 5).val=2 from rfl,true_tangent small];ring
private theorem inv_int {x:ℝ}(hx:0<x)(hu:x≤1):IntervalIntegrable (fun t:ℝ=>1/(t:ℂ)^2) volume x 1:=by
  apply ContinuousOn.intervalIntegrable;intro t ht;rw [uIcc_of_le hu] at ht
  fun_prop (disch:=all_goals positivity [hx.trans_le ht.1])
private theorem factor_int (s:ℂ){x:ℝ}(hx:0<x)(hu:x≤1):
    IntervalIntegrable (fun t:ℝ=>tangent s t*(1+1/(t:ℂ)^2)) volume x 1:=by
  apply ContinuousOn.intervalIntegrable;intro t ht;rw [uIcc_of_le hu] at ht
  exact ((tangent_cont s).continuousAt.mul (continuousAt_const.add (continuousAt_const.div
    (Complex.continuous_ofReal.pow 2).continuousAt (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hx.trans_le ht.1).ne'))))).continuousWithinAt
theorem free_integral {x:ℝ}(hx:0<x)(hu:x≤1):
    (∫ t in x..1,1/(t:ℂ)^2)=1/(x:ℂ)-1:=by
  have d(t:ℝ)(ht:t∈uIcc x 1):HasDerivAt (fun t:ℝ=> -1/(t:ℂ)) (1/(t:ℂ)^2) t:=by
    have nt:=Complex.ofReal_ne_zero.mpr (hx.trans_le (uIcc_of_le hu ▸ ht).1).ne'
    apply ((hasDerivAt_const t (-1:ℂ)).fun_div (Complex.ofRealCLM.hasFDerivAt.hasDerivAt) nt).congr_deriv
    simp
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt d (inv_int hx hu)
  rw [e];push_cast;ring
theorem coeff_small {x:ℝ}(hx:0<x)(hu:x≤1):
    Tendsto (fun s=>coeff s x) (𝓝 (0:ℂ)) (𝓝 (1/(x:ℂ)-1)):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr;apply squeeze_zero (fun _=>norm_nonneg _) (g:=fun s:ℂ=>4*‖s‖*(1+1/x^2)*(1-x))
  · intro s;rw [←free_integral hx hu,coeff,←intervalIntegral.integral_sub (factor_int s hx hu) (inv_int hx hu)]
    have b:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=x) (b:=1) (C:=4*‖s‖*(1+1/x^2))
      (f:=fun t:ℝ=>tangent s t*(1+1/(t:ℂ)^2)-1/(t:ℂ)^2) (fun t ht=>by
        rw [uIoc_of_le hu] at ht;have pt:=hx.trans ht.1
        have eq:tangent s t*(1+1/(t:ℂ)^2)-1/(t:ℂ)^2=
          (tangent s t-((1/(1+t^2):ℝ):ℂ))*((1+1/t^2:ℝ):ℂ):=by
          push_cast;field_simp [Complex.ofReal_ne_zero.mpr pt.ne',show (1+(t:ℂ)^2)≠0 by exact_mod_cast (by positivity:1+t^2≠0)];ring
        rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity:0<1+1/t^2)]
        exact mul_le_mul (tangent_error s ⟨pt.le,ht.2⟩) (by gcongr;exact ht.1.le) (by positivity) (by positivity))
    rw [abs_of_nonneg (sub_nonneg.mpr hu)] at b;exact b
  · have cc:Continuous (fun s:ℂ=>4*‖s‖*(1+1/x^2)*(1-x)):=by fun_prop
    convert cc.tendsto 0 using 1;simp
#print axioms actual_jet
#print axioms coeff_small
end AdS5CFT4.Moduli.Trailing.Volterra
