import AdS5CFT4.Moduli.BFMixedLogCompare
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Exact finite logarithmic coefficient of the true regular K₀ mode,
with an independent elementary integral for the additive constant.
The conventional identity of this constant with log 2−EulerGamma is
not needed for the tachyon scale. The error actually vanishes with p. -/
noncomputable section
namespace AdS5CFT4.Moduli.BFMixed
open Real MeasureTheory Set Filter
open scoped Topology Interval

def expIntegral(a:ℝ):ℝ:=∫u in Ioi a,exp (-u)/u
def regLog(u:ℝ):ℝ:=(exp (-u)-1)/u
def logConstant:ℝ:=log 2+(∫u in Ioc (0:ℝ) 1,regLog u)+expIntegral 1

theorem expIntegral_integrable {a:ℝ}(ap:0<a):IntegrableOn (fun u=>exp (-u)/u) (Ioi a):=by
  have m:Measurable (fun u:ℝ=>exp (-u)/u):=by fun_prop
  apply ((integrableOn_exp_neg_Ioi a).div_const a).mono' m.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
  have up:0<u:=ap.trans hu
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (exp_nonneg _) ap hu.le

theorem regLog_bound {u:ℝ}(up:0<u):|regLog u|≤1:=by
  unfold regLog
  rw [abs_div,abs_of_pos up,abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr up.le))),div_le_one up]
  linarith [Real.add_one_le_exp (-u)]

theorem regLog_integrable {a:ℝ}(ap:0≤a):IntegrableOn regLog (Ioc 0 a):=by
  have m:Measurable regLog:=by unfold regLog;fun_prop
  have i:IntegrableOn (fun _:ℝ=>(1:ℝ)) (Ioc 0 a):=(integrableOn_const (by simp))
  apply i.mono' m.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with u hu
  exact regLog_bound hu.1

theorem actual_exponential_substitution {p:ℝ}(pp:0<p):A p=expIntegral (p/2):=by
  let f:=fun u:ℝ=>exp (-p/2*u)/u
  have hp:0<p/2:=half_pos pp
  calc
    A p = ∫t in Ioi (0:ℝ),exp t*f (exp t) := by
      unfold A
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      unfold f simpleKernel
      field_simp [(exp_pos t).ne']
      <;>ring
    _ = ∫u in Ioi (1:ℝ),f u := by simpa [smul_eq_mul] using integral_comp_exp_Ioi f 0
    _ = (p/2)*(∫u in Ioi (1:ℝ),exp (-(p/2)*u)/((p/2)*u)) := by
      rw [←integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have up:0<u:=zero_lt_one.trans hu
      unfold f
      field_simp [hp.ne',up.ne']
      <;>ring
    _ = expIntegral (p/2) := by
      simpa [expIntegral,smul_eq_mul] using integral_comp_mul_left_Ioi' (fun u:ℝ=>exp (-u)/u) 1 hp

theorem exact_E1_cutoff {a:ℝ}(ap:0<a)(ah:a≤1):
    expIntegral a+log a=(∫u in Ioc a 1,regLog u)+expIntegral 1:=by
  have e:Ioi a=Ioc a 1∪Ioi 1:=by
    ext u;simp
    constructor
    · intro h
      rcases lt_or_ge 1 u with k|k
      · exact Or.inr k
      · exact Or.inl ⟨h,k⟩
    · rintro (h|h)
      · exact h.1
      · exact ah.trans_lt h
  have disj:Disjoint (Ioc a 1) (Ioi 1):=by rw [Set.disjoint_left];intro u h k;exact (not_lt_of_ge h.2) k
  have low:IntegrableOn (fun u=>exp (-u)/u) (Ioc a 1):=(expIntegral_integrable ap).mono_set Ioc_subset_Ioi_self
  have reg:IntegrableOn regLog (Ioc a 1):=(regLog_integrable zero_le_one).mono_set (Ioc_subset_Ioc_left ap.le)
  have inv:IntervalIntegrable (fun u:ℝ=>u⁻¹) volume a 1:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ah]
    exact continuousOn_id.inv₀ (fun u hu=> (ap.trans_le hu.1).ne')
  have inv':IntegrableOn (fun u:ℝ=>u⁻¹) (Ioc a 1):=inv.1
  have eq:(∫u in Ioc a 1,exp (-u)/u)= (∫u in Ioc a 1,regLog u)+(∫u in Ioc a 1,u⁻¹):=by
    rw [←integral_add reg inv']
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    unfold regLog
    ring
  have invread:(∫u in Ioc a 1,u⁻¹)= -log a:=by
    rw [←intervalIntegral.integral_of_le ah,integral_inv_of_pos ap zero_lt_one,log_div zero_lt_one.ne' ap.ne',log_one,zero_sub]
  unfold expIntegral
  rw [e,setIntegral_union disj measurableSet_Ioi low (expIntegral_integrable zero_lt_one),eq,invread]
  ring

theorem reg_missing_bound {a:ℝ}(ap:0<a)(ah:a≤1):
    |(∫u in Ioc a 1,regLog u)-(∫u in Ioc 0 1,regLog u)|≤a:=by
  have e:Ioc 0 (1:ℝ)=Ioc 0 a∪Ioc a 1:=by
    ext u;simp
    constructor
    · intro h;rcases lt_or_ge a u with k|k
      · exact Or.inr ⟨k,h.2⟩
      · exact Or.inl ⟨h.1,k⟩
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans ah⟩
      · exact ⟨ap.trans h.1,h.2⟩
  have disj:Disjoint (Ioc 0 a) (Ioc a 1):=by rw [Set.disjoint_left];intro u h k;exact (not_lt_of_ge h.2) k.1
  have reg:IntegrableOn regLog (Ioc a 1):=(regLog_integrable zero_le_one).mono_set (Ioc_subset_Ioc_left ap.le)
  rw [e,setIntegral_union disj measurableSet_Ioc (regLog_integrable ap.le) reg,
    show (∫u in Ioc a 1,regLog u)-((∫u in Ioc 0 a,regLog u)+(∫u in Ioc a 1,regLog u))= -(∫u in Ioc 0 a,regLog u) by ring,abs_neg]
  calc _≤∫u in Ioc (0:ℝ) a,|regLog u|:=by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=volume.restrict (Ioc (0:ℝ) a)) regLog
    _≤∫u in Ioc (0:ℝ) a,(1:ℝ):=setIntegral_mono_on (regLog_integrable ap.le).abs (integrableOn_const (by simp)) measurableSet_Ioc (fun u hu=>regLog_bound hu.1)
    _=_:=by simp [ap.le]

theorem actual_log_constant_error {p:ℝ}(pp:0<p)(ph:p≤2):|K0 p+log p-logConstant|≤p:=by
  have a:=actual_log_error pp
  have b:=reg_missing_bound (half_pos pp) (by linarith)
  have e: A p +log p-logConstant=(∫u in Ioc (p/2) 1,regLog u)-(∫u in Ioc 0 1,regLog u):=by
    rw [actual_exponential_substitution pp]
    have h:=exact_E1_cutoff (half_pos pp) (by linarith)
    rw [log_div pp.ne' (by norm_num)] at h
    unfold logConstant
    linarith
  calc _=|(K0 p-A p)+(A p+log p-logConstant)|:=by congr 1;ring
    _≤|K0 p-A p|+|A p+log p-logConstant|:=abs_add_le _ _
    _≤p:=by rw [abs_of_nonpos (by linarith [a.1]),e];linarith [a.2,b]

theorem actual_log_constant_limit:Tendsto (fun p=>K0 p+log p) (𝓝[>] 0) (𝓝 logConstant):=by
  have h:Tendsto (fun p=>K0 p+log p-logConstant) (𝓝[>] 0) (𝓝 0):=by
    apply squeeze_zero_norm' _ (show Tendsto (fun p:ℝ=>p) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num:0<(2:ℝ))).filter_mono nhdsWithin_le_nhds] with p hp ph
    exact actual_log_constant_error hp ph.le
  simpa using h.add_const logConstant
#print axioms actual_exponential_substitution
#print axioms exact_E1_cutoff
#print axioms actual_log_constant_limit
end AdS5CFT4.Moduli.BFMixed
