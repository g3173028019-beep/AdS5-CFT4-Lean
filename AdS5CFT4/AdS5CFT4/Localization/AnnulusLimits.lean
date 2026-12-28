import AdS5CFT4.Localization.AnnulusSaddle
import AdS5CFT4.Localization.VacuumStripMath
/-! # True integrable turning kernel, compact span function, and annulus area
Both the half-separation and the exact rationalized UV residual
are dominated uniformly on the *entire* turning chart by twice the
independently verified strip kernel u²/sqrt(1−u⁴). Hence the
parameter may approach either endpoint without falsely treating a
turning singularity as a bounded continuous integrand. Actual
maximal separation follows by compactness. The area numerator at
s=0 uses only the common strip integral/calibration math; no 4/3
matter, RT entropy or physical width is imported.
-/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.AnnulusLimits
open AnnulusSaddle
abbrev m:Measure ℝ:=volume.restrict (Ioo 0 1)
theorem A_closed {s u:ℝ}(S:s∈Icc (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1):0 < A s u:=by
  have C:0≤s*u:=mul_nonneg S.1 U.1.le
  have D:s*u<1:=(mul_le_of_le_one_left U.1.le S.2).trans_lt U.2
  unfold A;nlinarith [mul_pos (sub_pos.mpr D) (show 0<1+s*u by linarith)]
theorem B_closed {s u:ℝ}(S:s∈Icc (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1):0 < B s u:=by
  have H:0≤1-s^2:=by nlinarith [mul_nonneg S.1 (sub_nonneg.mpr S.2)]
  have J:0<1-u^2:=sub_pos.mpr (pow_lt_one₀ U.1.le U.2 (by decide))
  unfold B;positivity
theorem sqrt_B_lower {s u:ℝ}(S:s∈Icc (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1):
    sqrt (1-u^2)≤sqrt (B s u):=by
  apply sqrt_le_sqrt
  have H:0≤1-s^2:=by nlinarith [mul_nonneg S.1 (sub_nonneg.mpr S.2)]
  have J:0≤1-u^2:=(sub_pos.mpr (pow_lt_one₀ U.1.le U.2 (by decide : 2≠0))).le
  unfold B
  nlinarith [mul_nonneg J (mul_nonneg H (sq_nonneg u))]
def dom(u:ℝ):ℝ:=2*VacuumStripMath.turnSlope u
theorem dom_i:Integrable dom m:=VacuumStripMath.slope_integrable.const_mul _
theorem dom_bound {s u:ℝ}(S:s∈Icc (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1):
    u^2/sqrt (B s u)≤dom u:=by
  have P:=sqrt_pos.2 (B_closed S U)
  have Q:=sqrt_pos.2 (VacuumStripMath.turnPositive U)
  have H:sqrt (1-u^4)≤2*sqrt (B s u):=by
    have D:sqrt (1-u^4)≤2*sqrt (1-u^2):=by
      apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
      have U2:0≤1-u^2:=(sub_pos.mpr (pow_lt_one₀ U.1.le U.2 (by decide : 2≠0))).le
      rw [sq_sqrt (VacuumStripMath.turnPositive U).le,mul_pow,sq_sqrt U2]
      nlinarith [sq_nonneg (1-u^2)]
    exact D.trans (mul_le_mul_of_nonneg_left (sqrt_B_lower S U) (by norm_num))
  unfold dom VacuumStripMath.turnSlope
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ P Q).2
  nlinarith [mul_le_mul_of_nonneg_left H (sq_nonneg u)]
theorem y_bound {s u:ℝ}(S:s∈Icc (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1):
    0≤yvel s u ∧ yvel s u≤dom u:=by
  have P:=sqrt_pos.2 (A_closed S U)
  have Q:=sqrt_pos.2 (B_closed S U)
  have H:0≤1-s^2:=by nlinarith [mul_nonneg S.1 (sub_nonneg.mpr S.2)]
  have D:s*sqrt (1-s^2)≤sqrt (A s u):=by
    calc _≤sqrt (1-s^2):=mul_le_of_le_one_left (sqrt_nonneg _) S.2
         _≤_:=by apply sqrt_le_sqrt;unfold A;nlinarith [mul_nonneg (sq_nonneg s) (show 0≤1-u^2 by nlinarith [U.1,U.2])]
  refine ⟨by unfold yvel;exact div_nonneg (mul_nonneg (mul_nonneg S.1 (sqrt_nonneg _)) (sq_nonneg _)) (mul_pos P Q).le,?_⟩
  apply le_trans _ (dom_bound S U)
  unfold yvel
  apply (div_le_div_iff₀ (mul_pos P Q) Q).2
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right D Q.le) (sq_nonneg u)]
theorem y_i {s:ℝ}(S:s∈Icc (0:ℝ) 1):Integrable (yvel s) m:=by
  apply dom_i.mono' (by apply Measurable.aestronglyMeasurable;unfold yvel A B;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u U
  rw [Real.norm_eq_abs,abs_of_nonneg (y_bound S U).1];exact (y_bound S U).2
theorem span_chart(s:ℝ):halfSpan s=∫u in Ioo (0:ℝ) 1,yvel s u:=by
  unfold halfSpan yarc;rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
theorem span_cont:ContinuousOn halfSpan (Icc (0:ℝ) 1):=by
  rw [show halfSpan=(fun s ↦∫u in Ioo (0:ℝ) 1,yvel s u) by funext s;exact span_chart s]
  apply continuousOn_of_dominated (bound:=dom)
  · intro s S;apply Measurable.aestronglyMeasurable;unfold yvel A B;fun_prop
  · intro s S;filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u U
    rw [Real.norm_eq_abs,abs_of_nonneg (y_bound S U).1];exact (y_bound S U).2
  · exact dom_i
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u U
    intro s S
    have P:=sqrt_pos.2 (A_closed S U)
    have Q:=sqrt_pos.2 (B_closed S U)
    apply ContinuousAt.continuousWithinAt
    unfold yvel A B
    fun_prop (disch:=exact mul_ne_zero P.ne' Q.ne')
theorem span_ends:halfSpan 0=0∧halfSpan 1=0:=by simp [halfSpan,yarc,yvel]
theorem span_positive {s:ℝ}(S:s∈Ioo (0:ℝ) 1):0 < halfSpan s:=by
  have H:∀u∈Ioo (0:ℝ) 1,0 < yvel s u:=by
    intro u U
    have P:=sqrt_pos.2 (A_closed (Ioo_subset_Icc_self S) U)
    have Q:=sqrt_pos.2 (B_closed (Ioo_subset_Icc_self S) U)
    have T:=sub_pos.mpr (pow_lt_one₀ S.1.le S.2 (by decide : 2≠0))
    unfold yvel;exact div_pos (mul_pos (mul_pos S.1 (sqrt_pos.2 T)) (sq_pos_of_pos U.1)) (mul_pos P Q)
  rw [span_chart]
  apply (integral_pos_iff_support_of_nonneg_ae (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u U using (H u U).le) (y_i (Ioo_subset_Icc_self S))).2
  have A:0<m (Ioo (0:ℝ) 1):=by simp [m,Measure.restrict_apply measurableSet_Ioo]
  exact A.trans_le (measure_mono (fun u U ↦(H u U).ne'))
theorem maximal_span:∃s:ℝ,s∈Ioo (0:ℝ) 1 ∧ 0 < halfSpan s ∧ ∀t∈Icc (0:ℝ) 1,halfSpan t≤halfSpan s:=by
  obtain ⟨s,S,H⟩:=isCompact_Icc.exists_isMaxOn (⟨(1/2:ℝ),by norm_num⟩ : (Icc (0:ℝ) 1).Nonempty) span_cont
  have P:0 < halfSpan s:=(span_positive (show (1/2:ℝ)∈Ioo 0 1 by norm_num)).trans_le (H (by norm_num : (1/2:ℝ)∈Icc 0 1))
  have G:s∈Ioo (0:ℝ) 1:=by
    rcases S.1.eq_or_lt with Z|Z
    · exfalso;rw [←Z,span_ends.1] at P;linarith
    · rcases S.2.eq_or_lt with Z'|Z'
      · exfalso;rw [Z',span_ends.2] at P;linarith
      · exact ⟨Z,Z'⟩
  exact ⟨s,G,P,fun t T ↦H T⟩
def residual(s u:ℝ):ℝ:=(1-s^2)*u^2/(sqrt (B s u)*(sqrt (A s u)+sqrt (B s u)))
def ren(s:ℝ):ℝ:=(∫u in Ioo (0:ℝ) 1,residual s u)-1
def halfArea(s:ℝ):ℝ:=ren s/s
theorem residual_bound {s u:ℝ}(S:s∈Icc (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1):
    0≤residual s u ∧ residual s u≤dom u:=by
  have P:=sqrt_pos.2 (A_closed S U)
  have Q:=sqrt_pos.2 (B_closed S U)
  have H:0≤1-s^2:=by nlinarith [mul_nonneg S.1 (sub_nonneg.mpr S.2)]
  have D:1-s^2≤sqrt (A s u):=by
    calc _≤sqrt (1-s^2):=(le_sqrt H H).2 (by nlinarith [mul_nonneg H (sq_nonneg s)])
         _≤_:=by apply sqrt_le_sqrt;unfold A;nlinarith [mul_nonneg (sq_nonneg s) (show 0≤1-u^2 by nlinarith [U.1,U.2])]
  refine ⟨by unfold residual;positivity,?_⟩
  apply le_trans _ (dom_bound S U)
  unfold residual
  apply (div_le_div_iff₀ (mul_pos Q (add_pos P Q)) Q).2
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (D.trans (le_add_of_nonneg_right Q.le)) Q.le) (sq_nonneg u)]
theorem residual_i {s:ℝ}(S:s∈Icc (0:ℝ) 1):Integrable (residual s) m:=by
  apply dom_i.mono' (by apply Measurable.aestronglyMeasurable;unfold residual A B;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u U
  rw [Real.norm_eq_abs,abs_of_nonneg (residual_bound S U).1];exact (residual_bound S U).2
theorem ren_cont:ContinuousOn ren (Icc (0:ℝ) 1):=by
  unfold ren
  apply ContinuousOn.sub _ continuousOn_const
  apply continuousOn_of_dominated (bound:=dom)
  · intro s S;apply Measurable.aestronglyMeasurable;unfold residual A B;fun_prop
  · intro s S;filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u U
    rw [Real.norm_eq_abs,abs_of_nonneg (residual_bound S U).1];exact (residual_bound S U).2
  · exact dom_i
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u U
    intro s S
    have P:=sqrt_pos.2 (A_closed S U)
    have Q:=sqrt_pos.2 (B_closed S U)
    apply ContinuousAt.continuousWithinAt
    unfold residual A B
    fun_prop (disch:=exact mul_ne_zero Q.ne' (add_pos P Q).ne')
theorem ren_one:ren 1= -1:=by simp [ren,residual]
theorem residual_zero_eq {u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    residual 0 u=VacuumStripMath.counterDensity u (VacuumStripMath.turnSlope u):=by
  have P:=sqrt_pos.2 (VacuumStripMath.turnPositive U)
  rw [←VacuumStripMath.calibration_saturates U]
  unfold residual A B VacuumStripMath.calibrationDensity VacuumStripMath.turnSlope
  norm_num
  rw [show (1-u^2)*(1+u^2)=1-u^4 by ring]
  field_simp [P.ne',show 1+sqrt (1-u^4)≠0 by positivity] <;>ring
theorem ren_zero:ren 0= -VacuumStripMath.widthConstant:=by
  unfold ren
  rw [setIntegral_congr_fun measurableSet_Ioo (fun u U ↦residual_zero_eq U)]
  change VacuumStripMath.branchArea VacuumStripMath.turnSlope-1=_
  rw [VacuumStripMath.exact_branch_area];ring
theorem halfArea_one:halfArea 1= -1:=by simp [halfArea,ren_one]
theorem halfArea_cont:ContinuousOn halfArea (Ioo (0:ℝ) 1):=
  (ren_cont.mono Ioo_subset_Icc_self).div continuous_id.continuousOn (fun s S ↦S.1.ne')
#print axioms maximal_span
#print axioms ren_cont
#print axioms ren_zero
#print axioms halfArea_one
end AdS5CFT4.Localization.AnnulusLimits
