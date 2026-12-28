import AdS5CFT4.Gauge.RNScalarThresholdCoefficients
import AdS5CFT4.Gauge.RNScalarHighTAction
/-! Genuine smooth compact Dirichlet trial family for the RN 20' static
quadratic form, with explicit finite supports and positive weighted norm.
All parameter comparisons are integrated with actual derivatives and
absolutely integrable coefficients over each trial's own support. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar.Threshold
open Real Set MeasureTheory AdS5CFT4.Gauge.RNScalar
open scoped Interval Topology

structure Trial where
  l:ℝ
  r:ℝ
  l0:0<l
  lr:l<r
  r1:r<1
  Y:ℝ→ℝ
  DY:ℝ→ℝ
  yc:ContinuousOn Y (Icc l r)
  dyc:ContinuousOn DY (Icc l r)
  actual:∀x∈Ioo l r,HasDerivAt Y (DY x) x
  zeroL:Y l=0
  zeroR:Y r=0
  zeroDL:DY l=0
  zeroDR:DY r=0
  massPos:0<∫x in l..r,x*(Y x)^2

def normMass(t:Trial):ℝ:=∫x in t.l..t.r,x*(t.Y x)^2
def kinetic(t:Trial):ℝ:=∫x in t.l..t.r,neutralP x*(t.DY x)^2
def form(e:ℝ)(t:Trial):ℝ:=∫x in t.l..t.r,density e x (t.Y x) (t.DY x)
def rayleigh(e:ℝ)(t:Trial):ℝ:=form e t/normMass t
def kineticRatio(t:Trial):ℝ:=kinetic t/normMass t

theorem normMass_positive(t:Trial):0<normMass t:=t.massPos

theorem trial_range(t:Trial){x:ℝ}(hx:x∈Icc t.l t.r):x∈Ioo (0:ℝ) 1:=
  ⟨t.l0.trans_le hx.1,hx.2.trans_lt t.r1⟩

theorem trial_intervalIntegrable(t:Trial){f:ℝ→ℝ}(hc:ContinuousOn f (Icc t.l t.r)):
    IntervalIntegrable f volume t.l t.r:=by
  rw [←uIcc_of_le t.lr.le] at hc;exact hc.intervalIntegrable

theorem mass_integrable(t:Trial):IntervalIntegrable (fun x=>x*(t.Y x)^2) volume t.l t.r:=
  trial_intervalIntegrable t (continuous_id.continuousOn.mul (t.yc.pow 2))
theorem kinetic_integrable(t:Trial):IntervalIntegrable (fun x=>neutralP x*(t.DY x)^2) volume t.l t.r:=
  trial_intervalIntegrable t ((show Continuous neutralP by unfold neutralP;fun_prop).continuousOn.mul (t.dyc.pow 2))
theorem kinetic_nonnegative(t:Trial):0≤kinetic t:=by
  unfold kinetic
  apply intervalIntegral.integral_nonneg t.lr.le
  intro x hx
  have R:=trial_range t hx
  exact mul_nonneg (neutralP_nonneg ⟨R.1.le,R.2.le⟩) (sq_nonneg _)
theorem KR_nonnegative(t:Trial):0≤kineticRatio t:=
  div_nonneg (kinetic_nonnegative t) (normMass_positive t).le

theorem v_continuous_on {e:ℝ}(e0:0≤e)(e2:e<2):
    ContinuousOn (fun x=>v e (x^2)) (Icc (0:ℝ) 1):=by
  intro x hx
  have Z:x^2∈Icc (0:ℝ) 1:=⟨sq_nonneg _,by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]⟩
  have D:=den_positive e0 e2 Z
  have P:ContinuousAt (fun x:ℝ=>v e (x^2)) x:=by
    unfold v den
    fun_prop (disch:=exact D.ne')
  exact P.continuousWithinAt

theorem form_integrable {e:ℝ}(e0:0≤e)(e2:e<2)(t:Trial):
    IntervalIntegrable (fun x=>density e x (t.Y x) (t.DY x)) volume t.l t.r:=by
  have P:Continuous (p e):=by unfold p blackWeight;fun_prop
  have V:= (v_continuous_on e0 e2).mono (fun x hx=>⟨(trial_range t hx).1.le,(trial_range t hx).2.le⟩)
  apply trial_intervalIntegrable t
  unfold density
  exact (P.continuousOn.mul (t.dyc.pow 2)).add ((continuous_id.continuousOn.mul V).mul (t.yc.pow 2))

theorem form_eq_original {e:ℝ}(e0:0≤e)(e2:e<2)(t:Trial):
    form e t=∫x in t.l..t.r,chargeDensity e diagonalCharge x (t.Y x) (t.DY x):=by
  unfold form
  apply intervalIntegral.integral_congr_Ioo_of_le t.lr.le
  intro x hx
  exact (physical_density_all e0 e2 (trial_range t ⟨hx.1.le,hx.2.le⟩) _ _).symm

theorem trial_mono {e1 e2:ℝ}(e10:0≤e1)(he:e1≤e2)(e22:e2<2)(t:Trial):
    (e2-e1)/2 ≤ rayleigh e1 t-rayleigh e2 t:=by
  have I1:=form_integrable e10 (he.trans_lt e22) t
  have I2:=form_integrable (e10.trans he) e22 t
  have M:=mass_integrable t
  have K:=intervalIntegral.integral_mono_on t.lr.le (M.const_mul ((e2-e1)/2)) (I1.sub I2)
    (fun x hx=>by
      have X:=trial_range t hx
      simpa [mul_assoc] using density_monotone e10 he e22 ⟨X.1.le,X.2.le⟩ (t.Y x) (t.DY x))
  rw [intervalIntegral.integral_sub I1 I2,intervalIntegral.integral_const_mul] at K
  unfold rayleigh
  have E:((e2-e1)/2)*normMass t≤form e1 t-form e2 t:=K
  rw [←sub_div]
  exact (le_div_iff₀ (normMass_positive t)).mpr E

theorem trial_lipschitz {E e1 e2:ℝ}(e10:0≤e1)(he:e1≤e2)(e2E:e2≤E)(E2:E<2)(t:Trial):
    rayleigh e1 t-rayleigh e2 t≤(e2-e1)*(kineticRatio t/2+boundConstant E):=by
  have I1:=form_integrable e10 ((he.trans e2E).trans_lt E2) t
  have I2:=form_integrable (e10.trans he) (e2E.trans_lt E2) t
  have I:=kinetic_integrable t
  have M:=mass_integrable t
  have U:IntervalIntegrable (fun x=>(e2-e1)*(neutralP x*(t.DY x)^2/2+boundConstant E*(x*(t.Y x)^2))) volume t.l t.r:=by
    apply ((I.div_const 2).add (M.const_mul (boundConstant E))).const_mul (e2-e1)
  have K:=intervalIntegral.integral_mono_on t.lr.le (I1.sub I2) U
    (fun x hx=>by
      have X:=trial_range t hx
      simpa only [mul_assoc] using density_Lipschitz e10 he e2E E2 ⟨X.1.le,X.2.le⟩ (t.Y x) (t.DY x))
  rw [intervalIntegral.integral_sub I1 I2,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (I.div_const 2) (M.const_mul (boundConstant E)),
    intervalIntegral.integral_div,intervalIntegral.integral_const_mul] at K
  have W:form e1 t-form e2 t≤(e2-e1)*(kinetic t/2+boundConstant E*normMass t):=K
  unfold rayleigh kineticRatio
  rw [←sub_div]
  apply (div_le_iff₀ (normMass_positive t)).mpr
  rw [show (e2-e1)*(kinetic t/normMass t/2+boundConstant E)*normMass t=
      (e2-e1)*(kinetic t/2+boundConstant E*normMass t) by
        field_simp [(normMass_positive t).ne'] <;>ring]
  exact W

theorem trial_lower {E e:ℝ}(e0:0≤e)(eE:e≤E)(E2:E<2)(t:Trial):
    gap E*kineticRatio t-2*boundConstant E≤rayleigh e t:=by
  have I:=kinetic_integrable t
  have M:=mass_integrable t
  have F:=form_integrable e0 (eE.trans_lt E2) t
  have K:=intervalIntegral.integral_mono_on t.lr.le
    ((I.const_mul (gap E)).sub (M.const_mul (2*boundConstant E))) F
    (fun x hx=>by
      have X:=trial_range t hx
      simpa [mul_assoc] using density_lower e0 eE E2 ⟨X.1.le,X.2.le⟩ (t.Y x) (t.DY x))
  rw [intervalIntegral.integral_sub (I.const_mul (gap E)) (M.const_mul (2*boundConstant E)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at K
  have W:gap E*kinetic t-2*boundConstant E*normMass t≤form e t:=K
  unfold kineticRatio rayleigh
  apply (le_div_iff₀ (normMass_positive t)).mpr
  rw [show (gap E*(kinetic t/normMass t)-2*boundConstant E)*normMass t=
      gap E*kinetic t-2*boundConstant E*normMass t by field_simp [(normMass_positive t).ne'] <;>ring]
  exact W

theorem highT_rayleigh {e:ℝ}(e0:0≤e)(e8:e≤1/8)(t:Trial):17/56≤rayleigh e t:=by
  have B:=charged_coercive (q:=diagonalCharge) e0 (by linarith : e<1) t.l0 t.lr.le t.r1
      t.zeroL t.zeroR t.yc t.dyc t.actual
  have M:=mul_le_mul_of_nonneg_right (highT_uniform_margin e0 e8) (normMass_positive t).le
  have E:(17/56)*normMass t≤form e t:=by
    rw [form_eq_original e0 (by linarith)]
    exact M.trans B
  exact (le_div_iff₀ (normMass_positive t)).mpr E

def bump(x:ℝ):ℝ:=(x-1/4)^2*(3/4-x)^2
def bumpD(x:ℝ):ℝ:=2*(x-1/4)*(3/4-x)^2-2*(x-1/4)^2*(3/4-x)
theorem bump_cont:Continuous bump:=by unfold bump;fun_prop
theorem bumpD_cont:Continuous bumpD:=by unfold bumpD;fun_prop
theorem bump_jet(x:ℝ):HasDerivAt bump (bumpD x) x:=by
  unfold bump bumpD
  apply ((((hasDerivAt_id' x).sub_const (1/4)).pow 2).fun_mul
    (((hasDerivAt_id' x).const_sub (3/4)).pow 2)).congr_deriv
  simp only [Pi.pow_apply];ring
theorem bump_mass:0<∫x in (1/4:ℝ)..3/4,x*(bump x)^2:=
  positive_mass_norm (by norm_num) (by norm_num) bump_cont.continuousOn
    ⟨1/2,by norm_num,by norm_num [bump]⟩
def trial0:Trial where
  l:=1/4
  r:=3/4
  l0:=by norm_num
  lr:=by norm_num
  r1:=by norm_num
  Y:=bump
  DY:=bumpD
  yc:=bump_cont.continuousOn
  dyc:=bumpD_cont.continuousOn
  actual:=fun x _=>bump_jet x
  zeroL:=by norm_num [bump]
  zeroR:=by norm_num [bump]
  zeroDL:=by norm_num [bumpD]
  zeroDR:=by norm_num [bumpD]
  massPos:=bump_mass

#print axioms trial_mono
#print axioms trial_lipschitz
#print axioms trial_lower
#print axioms highT_rayleigh
#print axioms trial0
end AdS5CFT4.Gauge.RNScalar.Threshold
