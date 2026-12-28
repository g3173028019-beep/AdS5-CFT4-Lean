import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
/-! Actual radial Gaussian momentum moment and a uniform bound on
the true oscillatory sound contribution. No assumption that
cos(c p t) can be replaced by its average pointwise. -/
noncomputable section
namespace AdS5CFT4.Gauge.HydroTail
open Real MeasureTheory Filter Set
open scoped Topology
def gauss(a p:ℝ):ℝ:=exp (-a*p^2)
def moment(a:ℝ)(n:ℕ)(p:ℝ):ℝ:=p^n*gauss a p
theorem moment_L1 {a:ℝ}(ha:0<a)(n:ℕ):IntegrableOn (moment a n) (Ioi 0):=by
  change IntegrableOn (fun p:ℝ=>p^n*exp (-a*p^2)) (Ioi 0)
  simpa only [rpow_natCast] using
    (integrableOn_rpow_mul_exp_neg_mul_sq ha (s:=(n:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
theorem gauss_jet(a p:ℝ):HasDerivAt (gauss a) (-2*a*p*gauss a p) p:=by
  apply (((hasDerivAt_pow 2 p).const_mul (-a)).exp).congr_deriv
  unfold gauss;norm_num;ring
theorem work_jet(a p:ℝ):HasDerivAt (moment a 1) (gauss a p-2*a*moment a 2 p) p:=by
  have F:moment a 1=(fun x:ℝ=>x*gauss a x):=by funext x;simp [moment]
  rw [F]
  apply ((hasDerivAt_id' p).fun_mul (gauss_jet a p)).congr_deriv
  unfold moment;norm_num;ring
theorem moment_top {a:ℝ}(ha:0<a)(n:ℕ):Tendsto (moment a n) atTop (𝓝 0):=by
  have A:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) a ha
  simp only [rpow_natCast] at A
  apply squeeze_zero' _ _ A
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with p hp
    unfold moment gauss;positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with p hp
    have B:p≤p^2:=by nlinarith [sq_nonneg (p-1)]
    unfold moment gauss
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr B)]))
    positivity
theorem actual_moment2 {a:ℝ}(ha:0<a):
    (∫p in Ioi (0:ℝ),moment a 2 p)=sqrt π/(4*a*sqrt a):=by
  have E:moment a 0=gauss a:=by funext p;simp [moment]
  have I0:IntegrableOn (gauss a) (Ioi 0):=by rw [←E];exact moment_L1 ha 0
  have I2:=moment_L1 ha 2
  have D:=integral_Ioi_of_hasDerivAt_of_tendsto' (fun p _=>work_jet a p)
    (I0.sub (I2.const_mul (2*a))) (moment_top ha 1)
  rw [integral_sub I0 (I2.const_mul _),integral_const_mul] at D
  have G:(∫p in Ioi (0:ℝ),gauss a p)=sqrt π/(2*sqrt a):=by
    unfold gauss
    rw [integral_gaussian_Ioi,sqrt_div pi_pos.le];ring
  rw [G] at D
  norm_num [moment] at D
  have e:sqrt a≠0:=sqrt_ne_zero'.mpr ha
  have P:2*a≠0:=by positivity
  have W:(∫p in Ioi (0:ℝ),p^2*gauss a p)=(sqrt π/(2*sqrt a))/(2*a):=by
    apply (eq_div_iff P).mpr
    linear_combination -D
  unfold moment;rw [W]
  field_simp [ha.ne',e];ring

def osc(a k:ℝ):ℝ:=∫p in Ioi (0:ℝ),moment a 2 p*cos (k*p)
def gprime(a p:ℝ):ℝ:=2*moment a 1 p-2*a*moment a 3 p
theorem gprime_jet(a p:ℝ):HasDerivAt (moment a 2) (gprime a p) p:=by
  change HasDerivAt (fun x:ℝ=>x^2*gauss a x) (gprime a p) p
  apply ((hasDerivAt_pow 2 p).fun_mul (gauss_jet a p)).congr_deriv
  unfold gprime moment;norm_num;ring
theorem gprime_L1 {a:ℝ}(ha:0<a):IntegrableOn (gprime a) (Ioi 0):=
  ((moment_L1 ha 1).const_mul 2).sub ((moment_L1 ha 3).const_mul (2*a))
theorem osc_L1 {a:ℝ}(ha:0<a)(k:ℝ):
    IntegrableOn (fun p=>moment a 2 p*cos (k*p)) (Ioi 0):=
  (moment_L1 ha 2).mul_bdd (c:=1) (by fun_prop)
    (Eventually.of_forall fun p=>by simpa only [norm_eq_abs] using abs_cos_le_one (k*p))
theorem osc_sin_L1 {a:ℝ}(ha:0<a)(k:ℝ):
    IntegrableOn (fun p=>gprime a p*sin (k*p)) (Ioi 0):=
  (gprime_L1 ha).mul_bdd (c:=1) (by fun_prop)
    (Eventually.of_forall fun p=>by simpa only [norm_eq_abs] using abs_sin_le_one (k*p))
def oscWork(a k p:ℝ):ℝ:=moment a 2 p*sin (k*p)/k
theorem oscWork_jet(a:ℝ){k:ℝ}(hk:0<k)(p:ℝ):
    HasDerivAt (oscWork a k)
      (moment a 2 p*cos (k*p)+(gprime a p*sin (k*p))/k) p:=by
  apply (((gprime_jet a p).fun_mul (((hasDerivAt_id' p).const_mul k).sin)).div_const k).congr_deriv
  field_simp [hk.ne'];ring
theorem oscWork_top {a k:ℝ}(ha:0<a)(hk:0<k):Tendsto (oscWork a k) atTop (𝓝 0):=by
  have B:0≤(1/k):=by positivity
  have H: Tendsto (fun p=>moment a 2 p/k) atTop (𝓝 0):=by
    simpa using (moment_top ha 2).div_const k
  apply squeeze_zero_norm' _ H
  filter_upwards with p
  have P:0≤moment a 2 p:=by unfold moment gauss;exact mul_nonneg (sq_nonneg _) (exp_pos _).le
  unfold oscWork
  rw [norm_div,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg P,
     abs_of_pos hk]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right P (abs_sin_le_one _)) hk.le
theorem actual_oscIBP {a k:ℝ}(ha:0<a)(hk:0<k):
    osc a k= -(∫p in Ioi (0:ℝ),gprime a p*sin (k*p))/k:=by
  have I:=osc_L1 ha k
  have J:=osc_sin_L1 ha k
  have V:=integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun p _=>oscWork_jet a hk p) (I.add (J.div_const k)) (oscWork_top ha hk)
  rw [integral_add I (J.div_const k),integral_div] at V
  simp only [oscWork,moment,zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_div,sub_zero] at V
  unfold osc
  change _=_
  have E:(∫p in Ioi (0:ℝ),moment a 2 p*cos (k*p))+
       (∫p in Ioi (0:ℝ),gprime a p*sin (k*p))/k=0:=V
  rw [neg_div];linarith
def oscBound(a:ℝ):ℝ:=∫p in Ioi (0:ℝ),|gprime a p|
theorem oscBound_nonneg(a:ℝ):0≤oscBound a:=integral_nonneg fun p=>abs_nonneg _
theorem actual_osc_bound {a k:ℝ}(ha:0<a)(hk:0<k):
    |osc a k|≤oscBound a/k:=by
  rw [actual_oscIBP ha hk,abs_div,abs_neg,abs_of_pos hk]
  apply div_le_div_of_nonneg_right _ hk.le
  have J:=osc_sin_L1 ha k
  calc _≤∫p in Ioi (0:ℝ),|gprime a p*sin (k*p)|:=by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f:=fun p=>gprime a p*sin (k*p)) (μ:=volume.restrict (Ioi 0))
       _≤oscBound a:=by
        unfold oscBound
        apply integral_mono J.abs (gprime_L1 ha).abs
        intro p
        change |gprime a p*sin (k*p)|≤|gprime a p|
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
#print axioms actual_moment2
#print axioms actual_oscIBP
#print axioms actual_osc_bound
end AdS5CFT4.Gauge.HydroTail
