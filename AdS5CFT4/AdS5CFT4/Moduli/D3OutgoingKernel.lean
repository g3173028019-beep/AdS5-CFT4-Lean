import AdS5CFT4.Gauge.HotShearVolterra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Interaction-picture transport of the true asymptotically flat D3
radial wave. Write x^(5/2)φ=A e^(ix)+B e^(-ix),
(x^(5/2)φ)′=i(Ae^(ix)−Be^(-ix)), and compactify s=1/x=Rt.
The centrifugal term has not been dropped. Both incoming/outgoing
amplitudes obey a bounded first-order equation, although the
off-diagonal phases may oscillate arbitrarily fast at t=0. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Outer
open Complex Real Set Filter MeasureTheory
open scoped Topology
abbrev Seg:=AdS5CFT4.Gauge.ShearVolterra.Seg
abbrev clip:=AdS5CFT4.Gauge.ShearVolterra.clip
abbrev V2 := Prod ℂ ℂ
abbrev Ban := C(Seg,V2)
def osc(y:ℝ):ℂ:=Complex.exp (I*(y:ℂ))
theorem osc_norm(y:ℝ):‖osc y‖=1:=by simp [osc,Complex.norm_exp]
def Q(a R t:ℝ):ℝ:=R*(a^4*(R*t)^2-15/4)
def cBound(a R:ℝ):ℝ:=R*(a^4*R^2+4)
def G(a R t:ℝ)(v:V2):V2:=
  ((-I/2)*(Q a R t:ℂ)*(v.1+osc (-2/(R*t))*v.2),
   (I/2)*(Q a R t:ℂ)*(osc (2/(R*t))*v.1+v.2))
theorem bound_q(a:ℝ){R t:ℝ}(hr:0<R)(h0:0≤t)(h:t≤1): |Q a R t|≤cBound a R:=by
  have hh:0≤(R*t)^2:=sq_nonneg _
  have b:(R*t)^2≤R^2:=by
    apply (sq_le_sq₀ (by positivity) hr.le).mpr
    exact mul_le_of_le_one_right hr.le h
  rw [Q,cBound,abs_mul,abs_of_pos hr]
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [abs_le];constructor <;> nlinarith [pow_nonneg (sq_nonneg a) 2,
    mul_nonneg (show 0≤a^4 by positivity) hh,mul_nonneg (show 0≤a^4 by positivity) (sub_nonneg.mpr b),sq_nonneg R]
theorem bound_G(a:ℝ){R t:ℝ}(hr:0<R)(h0:0≤t)(h:t≤1)(v:V2):‖G a R t v‖≤cBound a R*‖v‖:=by
  have q:=bound_q a hr h0 h
  have pos:0≤cBound a R:=by unfold cBound; positivity
  have one:‖v.1+osc (-2/(R*t))*v.2‖≤2*‖v‖:=by
    apply (norm_add_le _ _).trans;rw [norm_mul,osc_norm,one_mul];linarith [norm_fst_le v,norm_snd_le v]
  have two:‖osc (2/(R*t))*v.1+v.2‖≤2*‖v‖:=by
    apply (norm_add_le _ _).trans;rw [norm_mul,osc_norm,one_mul];linarith [norm_fst_le v,norm_snd_le v]
  rw [norm_prod_le_iff];constructor
  · change ‖(-I/2)*(Q a R t:ℂ)*(v.1+osc (-2/(R*t))*v.2)‖≤_
    simp only [norm_mul,norm_div,norm_neg,norm_I,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
    nlinarith only [mul_le_mul (show (1/2:ℝ)*|Q a R t|≤(1/2)*cBound a R by linarith)
      one (norm_nonneg _) (by positivity)]
  · change ‖(I/2)*(Q a R t:ℂ)*(osc (2/(R*t))*v.1+v.2)‖≤_
    simp only [norm_mul,norm_div,norm_I,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
    nlinarith only [mul_le_mul (show (1/2:ℝ)*|Q a R t|≤(1/2)*cBound a R by linarith)
      two (norm_nonneg _) (by positivity)]
theorem G_sub(a R t:ℝ)(u v:V2):G a R t (u-v)=G a R t u-G a R t v:=by
  ext <;> simp [G] <;> ring
theorem G_meas(a R:ℝ)(v:ℝ→V2)(hv:Measurable v):Measurable (fun t↦G a R t (v t)) :=by
  unfold G osc Q;fun_prop
theorem G_ct(a R t:ℝ)(nz:R*t≠0)(v:ℝ→V2)(hv:ContinuousAt v t):
    ContinuousAt (fun s↦G a R s (v s)) t :=by
  unfold G osc Q;fun_prop (disch:=assumption)

#print axioms bound_G
end AdS5CFT4.Moduli.Absorb.Outer
