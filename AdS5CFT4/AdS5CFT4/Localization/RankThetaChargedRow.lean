import AdS5CFT4.Localization.RankThetaUnfold
import AdS5CFT4.Localization.RectangleThetaSelect
/-! # Actual charged Fourier transform of an arbitrary finite-rank heat row
Absolute Fubini is already established for the original rank kernel.
The common real Gaussian characteristic transform and actual periodic
unfolding give the literal Schwinger integral at any row momenta,
independently of a gauge instanton enumeration.
-/
noncomputable section
open Real MeasureTheory Set Filter Function
open scoped Topology
namespace AdS5CFT4.Localization.RankTheta
open DGWRankLattice
abbrev osc:=RectangleBorel.osc

def schwinger(n:ℕ)(p q Y:ℝ):ℝ:=
    ∫t in Ioi (0:ℝ),DGWRankPolynomial.B n t/sqrt t*exp (-Y*(p^2*t+q^2/t))

theorem heat_transform{n:ℕ}(N:2≤n){p y:ℝ}(P:0<p)(Y:0<y)(q:ℝ):
    (∫x:ℝ,osc q x*w n y (p*y) x)=sqrt y*schwinger n p q (π*y):=by
  let f:=fun x t:ℝ↦osc q x*mix n y (p*y) x t
  have A:p*y≠0:=mul_ne_zero P.ne' Y.ne'
  have I:Integrable (Function.uncurry f) (volume.prod (volume.restrict (Ioi 0))):=
    (mix_int N Y A).bdd_mul (c:=1) (f:=fun v:ℝ×ℝ↦osc q v.1)
      (by unfold osc RectangleBorel.osc;fun_prop)
      (Eventually.of_forall (fun v↦by rw [Real.norm_eq_abs];exact abs_cos_le_one _))
  have E(x:ℝ):w n y (p*y) x=∫t in Ioi (0:ℝ),mix n y (p*y) x t:=by
    unfold w rankCell mix
    rw [if_neg (positive Y A x).ne']
  simp_rw [E,←integral_const_mul]
  rw [integral_integral_swap I,schwinger,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t T
  let u:=π*t/y
  have U:0<u:=by unfold u;positivity [T.out]
  have H(x:ℝ):osc q x*mix n y (p*y) x t=
      (DGWRankPolynomial.B n t*exp (-π*y*p^2*t))*(cos (2*π*q*x)*exp (-u*x^2)):=by
    unfold osc RectangleBorel.osc mix
    rw [show -(π/y*(x^2+(p*y)^2))*t= -π*y*p^2*t+ -u*x^2 by unfold u;field_simp [Y.ne'] <;>ring,exp_add]
    ring
  change (∫x:ℝ,osc q x*mix n y (p*y) x t)=_
  simp_rw [H]
  rw [integral_const_mul,RectangleBorel.heat_transform U,show π/u=y/t by unfold u;field_simp [pi_ne_zero,Y.ne',T.out.ne'],
    sqrt_div Y.le,show -(2*π*q)^2/(4*u)= -(π*y*q^2/t) by unfold u;field_simp [pi_ne_zero,T.out.ne',Y.ne'] <;>ring,
    show -(π*y)*(p^2*t+q^2/t)= -π*y*p^2*t-π*y*q^2/t by ring,sub_eq_add_neg,exp_add]
  ring

theorem line_period(n:ℕ)(y:ℝ)(c:ℤ):Periodic (line n y c) 1:=by
  intro x
  unfold line
  rw [mul_add,mul_one]
  simpa using (period n y ((c:ℝ)*y)).int_mul c ((c:ℝ)*x)

theorem line_short(n:ℕ)(y:ℝ){c:ℤ}(C:c≠0):Periodic (line n y c) (1/(c:ℝ)):=by
  have H:(c:ℝ)≠0:=by exact_mod_cast C
  intro x
  unfold line
  rw [mul_add,mul_one_div_cancel H,period]

theorem line_mirror(n:ℕ)(y:ℝ)(c:ℤ)(x:ℝ):line n y (-c) x=line n y c x:=by
  unfold line periodize
  nth_rw 1 [←tsum_comp_neg]
  apply tsum_congr
  intro d
  unfold w
  push_cast
  congr 2 <;>ring

theorem period_weighted{n:ℕ}(N:2≤n){p y:ℝ}(P:0<p)(Y:0<y)(q:ℤ):
    (∫x:ℝ,osc q x*periodize n y (p*y) x ∂unit)=∫x:ℝ,osc q x*w n y (p*y) x:=by
  let f:=fun x:ℝ↦osc q x*w n y (p*y) x
  have I:Integrable f:=(w_int N Y (mul_ne_zero P.ne' Y.ne')).bdd_mul (c:=1) (f:=osc q)
    (by unfold osc RectangleBorel.osc;fun_prop) (Eventually.of_forall (fun t↦by rw [Real.norm_eq_abs];exact abs_cos_le_one _))
  have T (d:ℤ):Integrable (fun t:ℝ↦f (t+d)) unit:=(I.comp_add_right (d:ℝ)).integrableOn
  have V:=I.norm.hasSum_intervalIntegral_comp_add_int.summable
  have K:=I.hasSum_intervalIntegral_comp_add_int
  simp_rw [intervalIntegral.integral_of_le zero_le_one] at V K
  have L(x:ℝ):osc q x*periodize n y (p*y) x=∑'d:ℤ,f (x+d):=by
    have E(d:ℤ):f (x+d)=osc q x*w n y (p*y) (x+d):=by
      unfold f osc RectangleBorel.osc
      rw [show 2*π*(q:ℝ)*(x+d)=2*π*(q:ℝ)*x+((q*d:ℤ):ℝ)*(2*π) by push_cast;ring,Real.cos_add_int_mul_two_pi]
    simp_rw [E,tsum_mul_left]
    rfl
  simp_rw [L]
  rw [←integral_tsum_of_summable_integral_norm T V,K.tsum_eq]

theorem positive_projection{n:ℕ}(N:2≤n){y:ℝ}(Y:0<y)(p q:ℤ)(P:0<p):
    (∫x:ℝ,osc (p*q:ℤ) x*line n y p x ∂unit)=sqrt y*schwinger n p q (π*y):=by
  have P0:0 < (p:ℝ):=by exact_mod_cast P
  let f:=fun t:ℝ↦osc q t*periodize n y (p*y) t
  have gper:Periodic f 1:=by
    intro t
    unfold f osc RectangleBorel.osc
    rw [show 2*π*(q:ℝ)*(t+1)=2*π*(q:ℝ)*t+(q:ℝ)*(2*π) by ring,Real.cos_add_int_mul_two_pi,period]
  have I:Integrable f unit:=(period_i N Y (mul_ne_zero P0.ne' Y.ne')).bdd_mul (c:=1) (f:=osc q)
    (by unfold osc RectangleBorel.osc;fun_prop) (Eventually.of_forall (fun t↦by rw [Real.norm_eq_abs];exact abs_cos_le_one _))
  have J:IntervalIntegrable f volume 0 1:=(intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num: (0:ℝ)≤1)).2 I
  have K:=gper.intervalIntegral_add_zsmul_eq p 0 (gper.intervalIntegrable₀ one_ne_zero J)
  simp only [zero_add,zsmul_eq_mul,mul_one,smul_eq_mul] at K
  rw [←intervalIntegral.integral_of_le zero_le_one]
  have E(x:ℝ):osc (p*q:ℤ) x*line n y p x=f ((p:ℝ)*x):=by unfold line f osc RectangleBorel.osc;push_cast;ring_nf
  simp_rw [E]
  rw [intervalIntegral.integral_comp_mul_left _ P0.ne',mul_zero,mul_one,smul_eq_mul,K]
  rw [inv_mul_cancel_left₀ P0.ne',intervalIntegral.integral_of_le zero_le_one]
  unfold f
  rw [period_weighted N P0 Y q,heat_transform N P0 Y]

#print axioms heat_transform
#print axioms positive_projection
end AdS5CFT4.Localization.RankTheta
