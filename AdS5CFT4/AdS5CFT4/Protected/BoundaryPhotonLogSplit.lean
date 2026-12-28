import AdS5CFT4.Protected.BoundaryPhotonReciprocal

/-! Exact UV logarithm decomposition of the original K₀-like
moment. No analytic continuation of a divergent power, and no
assumed special-function asymptotic. The finite constant here
is represented by actual absolutely convergent integrals. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryPhoton
open Real MeasureTheory Set Filter
open scoped Topology

def reg(s:ℝ):ℝ:=(exp (-s)-1)/s
def tail(s:ℝ):ℝ:=exp (-s)/s
def regW(a s:ℝ):ℝ:=reg s*exp (-a/s)
def tailW(a s:ℝ):ℝ:=tail s*exp (-a/s)
def pureSmall(a s:ℝ):ℝ:=exp (-a/s)/s
abbrev unitRay:Measure ℝ:=volume.restrict (Ioo 0 1)
abbrev farRay:Measure ℝ:=volume.restrict (Ioi 1)
lemma reg_bound{s:ℝ}(hs:0<s):‖reg s‖≤1:=by
  rw [Real.norm_eq_abs,abs_le]
  unfold reg
  constructor
  · apply (le_div_iff₀ hs).mpr;linarith [Real.add_one_le_exp (-s)]
  · have H:exp (-s)≤1:=by rw [←exp_zero];exact exp_le_exp.mpr (by linarith)
    apply (div_le_iff₀ hs).mpr;linarith
lemma damp_le_one{a s:ℝ}(ha:0≤a)(hs:0<s):exp (-a/s)≤1:=by rw [←exp_zero];exact exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hs.le)
lemma regW_bound{a s:ℝ}(ha:0≤a)(hs:0<s):‖regW a s‖≤1:=by
  unfold regW;rw [norm_mul,Real.norm_eq_abs (exp _),abs_of_nonneg (exp_pos _).le]
  exact mul_le_one₀ (reg_bound hs) (exp_pos _).le (damp_le_one ha hs)
lemma tailW_bound{a s:ℝ}(ha:0≤a)(hs:1<s):‖tailW a s‖≤exp (-s):=by
  have D:0<s:=by linarith
  unfold tailW tail
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have H:exp (-s)/s≤exp (-s):=(div_le_iff₀ D).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (exp_pos (-s)).le])
  calc _≤exp (-s)*1:=mul_le_mul H (damp_le_one ha D) (exp_pos _).le (exp_pos _).le
       _=_:=by ring
lemma regW_meas(a:ℝ):Measurable (regW a):=by unfold regW reg;fun_prop
lemma tailW_meas(a:ℝ):Measurable (tailW a):=by unfold tailW tail;fun_prop
lemma regW_L1{a:ℝ}(ha:0≤a):Integrable (regW a) unitRay:=by
  apply (integrable_const (1:ℝ)).mono'
  · exact (regW_meas a).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with s hs using regW_bound ha hs.1
lemma tailW_L1{a:ℝ}(ha:0≤a):Integrable (tailW a) farRay:=by
  apply (integrableOn_exp_neg_Ioi 1).mono'
  · exact (tailW_meas a).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs using tailW_bound ha hs
lemma regW_zero:regW 0=reg:=by ext s;simp [regW,one_mul]
lemma tailW_zero:tailW 0=tail:=by ext s;simp [tailW,one_mul]
lemma reg_L1:Integrable reg unitRay:=by rw [←regW_zero];exact regW_L1 le_rfl
lemma tail_L1:Integrable tail farRay:=by rw [←tailW_zero];exact tailW_L1 le_rfl
lemma density_split(a s:ℝ):density 1 a s=regW a s+pureSmall a s:=by
  unfold density regW reg pureSmall
  rw [pow_one,sub_eq_add_neg,exp_add]
  ring
lemma density_tail(a s:ℝ):density 1 a s=tailW a s:=by
  unfold density tailW tail;rw [pow_one,sub_eq_add_neg,exp_add];ring
lemma pureSmall_L1{a:ℝ}(ha:0<a):Integrable (pureSmall a) unitRay:=by
  have I:IntegrableOn (density 1 a) (Ioo 0 1):=(show IntegrableOn (density 1 a) (Ioi (0:ℝ)) volume from actual_moment_L1 1 ha).mono_set Ioo_subset_Ioi_self
  have J:IntegrableOn (fun s=>density 1 a s-regW a s) (Ioo 0 1):=I.sub (regW_L1 ha.le)
  have E:(fun s=>density 1 a s-regW a s)=pureSmall a:=by funext s;rw [density_split];ring
  rw [E] at J
  exact J
lemma pureSmall_change(a:ℝ)(ha:0<a):(∫s,pureSmall a s ∂unitRay)=∫s in Ioi a,tail s:=by
  rw [actual_small_reciprocal a ha tail]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with s hs
  have S:0<s:=hs.1
  unfold pureSmall tail
  field_simp [ha.ne',S.ne'] <;>ring
lemma split_1(a:ℝ)(ha:0<a):moment 1 a=(∫s,regW a s ∂unitRay)+(∫s,tailW a s ∂farRay)+(∫s in Ioi a,tail s):=by
  unfold moment
  change (∫ s in Ioi (0:ℝ),density 1 a s)=_
  have I:IntegrableOn (density 1 a) (Ioi (0:ℝ)):=actual_moment_L1 1 ha
  rw [←Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (I.mono_set Ioc_subset_Ioi_self) (I.mono_set (Ioi_subset_Ioi (by norm_num))),integral_Ioc_eq_integral_Ioo]
  have F:(∫s in Ioo (0:ℝ) 1,density 1 a s)=(∫s,regW a s ∂unitRay)+(∫s,pureSmall a s ∂unitRay):=by
    simp_rw [density_split];exact integral_add (regW_L1 ha.le) (pureSmall_L1 ha)
  rw [F,pureSmall_change a ha]
  simp_rw [density_tail];ring
lemma tail_cut_L1{a:ℝ}(ha:0<a):IntegrableOn tail (Ioi a):=by
  apply ((integrableOn_exp_neg_Ioi a).const_mul a⁻¹).mono'
  · unfold tail;apply Measurable.aestronglyMeasurable;fun_prop
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    have S:0<s:=lt_trans ha hs
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold tail;positivity)]
    unfold tail
    have H: s⁻¹≤a⁻¹:=inv_le_inv₀ S ha |>.2 hs.le
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left H (exp_pos _).le).trans_eq (mul_comm _ _)
lemma tail_regular(s:ℝ):tail s=reg s+s⁻¹:=by unfold tail reg;ring
lemma cut_tail_log(a:ℝ)(ha:0<a)(ha1:a<1):
    (∫s in Ioi a,tail s)+log a=(∫s in Ioo a 1,reg s)+(∫s,tail s ∂farRay):=by
  have I:=tail_cut_L1 ha
  rw [←Ioc_union_Ioi_eq_Ioi ha1.le,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (I.mono_set Ioc_subset_Ioi_self) (I.mono_set (Ioi_subset_Ioi ha1.le)),integral_Ioc_eq_integral_Ioo]
  have R:IntegrableOn reg (Ioo a 1):=(show IntegrableOn reg (Ioo (0:ℝ) 1) volume from reg_L1).mono_set (Ioo_subset_Ioo ha.le le_rfl)
  have V:IntegrableOn (fun s:ℝ=>s⁻¹) (Ioo a 1):=by
    have X:=I.mono_set (show Ioo a 1⊆Ioi a from fun _ h=>h.1)
    have E:tail-reg=fun s=>s⁻¹:=by funext s;change tail s-reg s=s⁻¹;rw [tail_regular];ring
    have J:=X.sub R
    rw [E] at J;exact J
  have J:(∫s in Ioo a 1,tail s)=(∫s in Ioo a 1,reg s)+(∫s in Ioo a 1,s⁻¹):=by simp_rw [tail_regular];exact integral_add R V
  rw [J,←integral_Ioc_eq_integral_Ioo (f:=fun s:ℝ=>s⁻¹),←intervalIntegral.integral_of_le ha1.le,integral_inv_of_pos ha zero_lt_one,Real.log_div (by norm_num) ha.ne',log_one]
  ring

theorem actual_log_split(a:ℝ)(ha:0<a)(ha1:a<1):
    moment 1 a+log a=(∫s,regW a s ∂unitRay)+(∫s,tailW a s ∂farRay)+(∫s in Ioo a 1,reg s)+(∫s,tail s ∂farRay):=by
  rw [split_1 a ha]
  rw [show (∫s,regW a s ∂unitRay)+(∫s,tailW a s ∂farRay)+(∫s in Ioi a,tail s)+log a=
    (∫s,regW a s ∂unitRay)+(∫s,tailW a s ∂farRay)+((∫s in Ioi a,tail s)+log a) by ring,
    cut_tail_log a ha ha1];ring
#print axioms actual_log_split
end AdS5CFT4.Protected.BoundaryPhoton
