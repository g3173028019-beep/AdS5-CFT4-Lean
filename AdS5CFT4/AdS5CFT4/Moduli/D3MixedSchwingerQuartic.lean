import AdS5CFT4.Moduli.D3MixedSchwingerOrbital
import AdS5CFT4.Moduli.D3MixedChiralSpin
/-! Independently measured one-loop local interaction of the
selected unit-charge W multiplet at x3=0. Use the genuine
Mehler/free/Landau orbital kernel and actual ten-dimensional
chiral spin weights from their previous leaves. The background
Gaussian determinant/ghost prescription is an explicit
physical input as in D3DoubleSchwinger. Only the small-field
quartic local density is compared, not an integrated effective
action over the position-dependent scalar background.
-/
noncomputable section
namespace AdS5CFT4.Moduli.Schwinger
open Real Filter MeasureTheory Set MixedSpin
open scoped Topology
def mixedForm(a b t:ℝ):ℝ:=
    shc ((a+b)*t/2)^2*shc ((a-b)*t/2)^2/
      (shc (a*t)*sqrt (shc (2*b*t)))
theorem mixedForm_cont(a b:ℝ):Continuous (mixedForm a b):=by
  have hs(u:ℝ):0<shc u:=zero_lt_one.trans_le (shc_bounds u).1
  unfold mixedForm
  have cn:Continuous (fun t=>shc ((a+b)*t/2)^2*shc ((a-b)*t/2)^2):=
    ((shc_cont.comp (by fun_prop)).pow 2).mul ((shc_cont.comp (by fun_prop)).pow 2)
  have cd:Continuous (fun t=>shc (a*t)*sqrt (shc (2*b*t))):=
    (shc_cont.comp (by fun_prop)).mul (shc_cont.comp (by fun_prop)).sqrt
  exact cn.div cd (fun t=>mul_ne_zero (hs _).ne' (sqrt_pos.mpr (hs _)).ne')
theorem mixedForm_zero(a b:ℝ):mixedForm a b 0=1:=by simp [mixedForm,shc_zero]
theorem mixedForm_bound(a b t:ℝ):
    0≤mixedForm a b t ∧ mixedForm a b t≤exp ((|a+b|+|a-b|)*|t|):=by
  have one(u:ℝ):1≤shc u:=(shc_bounds u).1
  have pos(u:ℝ):0<shc u:=zero_lt_one.trans_le (one u)
  have r(u:ℝ):1≤sqrt (shc u):=by
    have q:=sqrt_nonneg (shc u)
    have s:=sq_sqrt (pos u).le
    nlinarith [one u]
  have pp(u:ℝ):shc u^2≤(exp |u|)^2:=pow_le_pow_left₀ (pos u).le (shc_bounds u).2 2
  unfold mixedForm
  refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_pos (pos _) (sqrt_pos.mpr (pos _))).le,?_⟩
  calc
    _≤shc ((a+b)*t/2)^2*shc ((a-b)*t/2)^2:=
      div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le (one _) (r _))
    _≤(exp |(a+b)*t/2|)^2*(exp |(a-b)*t/2|)^2:=
      mul_le_mul (pp _) (pp _) (by positivity) (by positivity)
    _=_:=by rw [←exp_natCast_mul,←exp_natCast_mul,←exp_add];congr 2;simp [abs_mul,abs_div];ring
theorem actual_mixed_integrand(a b t:ℝ):
    mixedTrace (a*t) (b*t)/(shc (a*t)*sqrt (shc (2*b*t)))=
      (a^2-b^2)^2*t^4*mixedForm a b t:=by
  have e:cosh (a*t)-cosh (b*t)=2*sinh ((a+b)*t/2)*sinh ((a-b)*t/2):=by
    have h1:=Real.cosh_add ((a+b)*t/2) ((a-b)*t/2)
    have h2:=Real.cosh_sub ((a+b)*t/2) ((a-b)*t/2)
    rw [show (a+b)*t/2+(a-b)*t/2=a*t by ring] at h1
    rw [show (a+b)*t/2-(a-b)*t/2=b*t by ring] at h2
    rw [h1,h2];ring
  rw [actual_mixed_spin_trace,true_double_spin,e,sinh_of_shc,sinh_of_shc,mixedForm];ring
def localMixedRoot(M a b z:ℝ):ℝ:=
    ∫t in Ioi (0:ℝ),exp (-(M^2)*t)*mixedOrbital (a*z) (b*z) t*mixedTrace (a*z*t) (b*z*t)/t
theorem normalized_mixed_root {z:ℝ}(zn:z≠0)(M a b:ℝ):
    localMixedRoot M a b z/z^4=((a^2-b^2)^2/(16*π^2))*
      ∫t in Ioi (0:ℝ),t*exp (-(M^2)*t)*mixedForm a b (z*t):=by
  rw [localMixedRoot,div_eq_mul_inv,←integral_mul_const,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t tp
  have tp':0<t:=tp
  dsimp only
  rw [exact_mixed_orbital tp']
  have r:=actual_mixed_integrand a b (z*t)
  simp only [←mul_assoc] at r
  calc
    _=(exp (-(M^2)*t)/(16*π^2*t^3)/z^4)*
      (mixedTrace (a*z*t) (b*z*t)/(shc (a*z*t)*sqrt (shc (2*b*z*t)))):=by ring
    _=_:=by rw [r];field_simp [tp'.ne',zn,pi_pos.ne'] <;>ring
theorem actual_mixed_weak_quartic {M:ℝ}(Mp:0<M)(a b:ℝ):
    Tendsto (fun z=>localMixedRoot M a b z/z^4) (𝓝[≠]0)
      (𝓝 ((a^2-b^2)^2/(16*π^2*M^4))) :=by
  have L:=proper_time_limit (show 0<M^2 by positivity) (mixedForm a b)
    (mixedForm_cont a b) (mixedForm_zero a b) (mixedForm_bound a b)
  have Q:=L.const_mul ((a^2-b^2)^2/(16*π^2))
  rw [show (a^2-b^2)^2/(16*π^2)*(1/(M^2)^2)=(a^2-b^2)^2/(16*π^2*M^4) by ring] at Q
  apply Q.congr'
  filter_upwards [self_mem_nhdsWithin] with z zn
  exact (normalized_mixed_root zn M a b).symm
#print axioms actual_mixed_integrand
#print axioms actual_mixed_weak_quartic
end AdS5CFT4.Moduli.Schwinger
