import AdS5CFT4.Gauge.MagneticWallRates
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! # Nonzero metric normalizations: honest asymptotically AdS ends
Limits of the log slopes alone do not imply finite rescaled metrics. Here
integrability of those errors gives strictly positive, finite coefficients.
Thus one fixed rescaling on each UV axis suffices. IR Poincaré radius is
1/√3 and W stays |B|/(2√3); this is a zero-temperature geometry. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticWall.Flow
open Real Set Filter MeasureTheory
open scoped Topology
theorem normalized {F y:ℝ→ℝ} {k C c a:ℝ} (pos:∀t,0<F t)
    (df:∀t,HasDerivAt F (2*F t*y t) t) (cy:Continuous y) (pc:0<c)
    (bd:∀t≥a,|y t-k|≤C*exp (-c*t)):
    ∃A:ℝ,0<A ∧ Tendsto (fun t=>F t/exp (2*k*t)) atTop (𝓝 A):=by
  let s:=fun t=>log (F t)-2*k*t
  have jet (t):HasDerivAt s (2*(y t-k)) t:=by
    apply (((df t).log (pos t).ne').fun_sub ((hasDerivAt_id' t).const_mul (2*k))).congr_deriv
    field_simp [(pos t).ne'] <;>ring
  have intg:IntegrableOn (fun t=>2*(y t-k)) (Ioi a):=by
    apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos pc) a).const_mul (2*C)).mono'
    · exact (continuous_const.mul (cy.sub continuous_const)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))];nlinarith [bd t ht.le]
  have H:=tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (f:=s) (fun t _=>jet t) intg
  refine ⟨exp (limUnder atTop s),exp_pos _,?_⟩
  simpa [Function.comp_def,s,exp_sub,exp_log (pos _)] using continuous_exp.continuousAt.tendsto.comp H

theorem UV_normalizations {B:ℝ} (b:B≠0):∃p w:ℝ,0<p ∧ 0<w ∧
    Tendsto (fun t=>P t/exp (2*t)) atTop (𝓝 p) ∧
    Tendsto (fun t=>W B t/exp (2*t)) atTop (𝓝 w):=by
  obtain ⟨a,_,est⟩:=uv_rate
  have cy:Continuous A0:=continuous_iff_continuousAt.mpr (fun s=>(A0_jet s).continuousAt)
  have cv:Continuous V0:=continuous_iff_continuousAt.mpr (fun s=>(everywhere s).2.continuousAt)
  have ex (t:ℝ):exp (-(t-a))=exp a*exp (-1*t):=by rw [←exp_add];congr 1;ring
  have p (t:ℝ) (h:a≤t):|A0 t-1|≤(2*defect a*exp a)*exp (-1*t):=by
    have e:=est t h;rw [ex] at e;nlinarith [(uv_warps t).1]
  have w (t:ℝ) (h:a≤t):|V0 t-1|≤(defect a*exp a)*exp (-1*t):=by
    have e:=est t h;rw [ex] at e;nlinarith [(uv_warps t).2]
  obtain ⟨p,p0,Hp⟩:=normalized (F:=P) (fun _=>exp_pos _) P_jet cy (by norm_num:0<(1:ℝ)) p
  obtain ⟨w,w0,Hw⟩:=normalized (F:=W B) (W_pos b) (W_jet b) cv (by norm_num:0<(1:ℝ)) w
  exact ⟨p,w,p0,w0,by simpa using Hp,by simpa using Hw⟩

theorem IR_normalization:∃p:ℝ,0<p ∧ Tendsto (fun t=>P t/exp (2*sqrt 3*t)) atBot (𝓝 p):=by
  have cA:Continuous A0:=continuous_iff_continuousAt.mpr (fun s=>(A0_jet s).continuousAt)
  have jc (t:ℝ):HasDerivAt (fun s=>P (-s)) (2*P (-t)*(-A0 (-t))) t:=by
    apply ((P_jet (-t)).comp t (hasDerivAt_id' t).neg).congr_deriv;ring
  have e (t:ℝ) (h:0≤t):|-A0 (-t)-(-sqrt 3)|≤30*exp (-(24*β)*t):=by
    rw [show -A0 (-t)-(-sqrt 3)= -(A0 (-t)-sqrt 3) by ring,abs_neg]
    have q:=ir_rate (t:=-t) (by linarith);rw [mul_neg,←neg_mul] at q;nlinarith [ir_warp (-t)]
  obtain ⟨p,hp,h⟩:=normalized (F:=fun t=>P (-t)) (fun _=>exp_pos _) jc (cA.comp continuous_neg).neg (mul_pos (by norm_num) βpos) e
  refine ⟨p,hp,?_⟩;simpa [Function.comp_def] using h.comp tendsto_neg_atBot_atTop

theorem leading_flux {B:ℝ} (b:B≠0):∃M:ℝ,0<M ∧ Tendsto (fun t=>M0 t*exp (4*t)) atTop (𝓝 M):=by
  obtain ⟨_,w,_,w0,_,hw⟩:=UV_normalizations b
  refine ⟨(B/w)^2,sq_pos_of_ne_zero (div_ne_zero b w0.ne'),?_⟩
  have h:=((tendsto_const_nhds (x:=B)).div hw w0.ne').pow 2
  apply h.congr';exact Eventually.of_forall (fun t=>by
    change (B/(W B t/exp (2*t)))^2=M0 t*exp (4*t)
    rw [←flux b,show exp (4*t)=exp (2*t)^2 by rw [pow_two,←exp_add];congr 1;ring]
    field_simp [(W_pos b t).ne',(exp_pos (2*t)).ne'] <;>ring)
#print axioms UV_normalizations
#print axioms IR_normalization
#print axioms leading_flux
end AdS5CFT4.Gauge.MagneticWall.Flow
