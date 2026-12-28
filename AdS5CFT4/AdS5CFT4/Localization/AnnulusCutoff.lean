import AdS5CFT4.Localization.AnnulusLimits
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # Literal finite UV counterterm for the rotational annulus
At u=e the true local regulated perimeter divided by the cutoff
height is r/z=sqrt(A)/(s e). The difference from 1/(s e)
is rationalized to a continuous vanishing term. The renormalized
half-area is therefore the actual signed limit of finite integrals
using the induced boundary circumference, not an assumed subtraction
after the divergent integrals have already been separated.
The disconnected disk normalization is checked independently.
-/
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.AnnulusCutoff
open AnnulusSaddle AnnulusLimits AnnulusGeometry
theorem residual_identity {s u:ℝ}(S:s∈Ioo (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1):
    s*area s u-1/u^2=AnnulusLimits.residual s u:=by
  have P:=sqrt_pos.2 (A_closed (Ioo_subset_Icc_self S) U)
  have Q:=sqrt_pos.2 (B_closed (Ioo_subset_Icc_self S) U)
  have Z:sqrt (A s u)+sqrt (B s u)≠0:=(add_pos P Q).ne'
  have H:(sqrt (A s u)-sqrt (B s u))*(sqrt (A s u)+sqrt (B s u))=(1-s^2)*u^4:=by
    rw [show (sqrt (A s u)-sqrt (B s u))*(sqrt (A s u)+sqrt (B s u))=
       (sqrt (A s u))^2-(sqrt (B s u))^2 by ring,sq_sqrt (A_closed (Ioo_subset_Icc_self S) U).le,sq_sqrt (B_closed (Ioo_subset_Icc_self S) U).le]
    linarith only [identity s u]
  unfold area AnnulusLimits.residual
  field_simp [S.1.ne',U.1.ne',Q.ne',Z]
  linear_combination H
theorem invsq_integral {e:ℝ}(P:0 < e)(E:e<1):(∫u in e..1,1/u^2)=1/e-1:=by
  have D(u:ℝ)(U:u∈Icc e 1):HasDerivAt (fun u:ℝ ↦ -u⁻¹) (1/u^2) u:=by
    have Q:(u:ℝ)≠0:=(P.trans_le U.1).ne'
    apply (((hasDerivAt_id' u).inv Q).neg).congr_deriv
    field_simp [Q] <;>ring
  have C:ContinuousOn (fun u:ℝ ↦1/u^2) (Icc e 1):=by
    apply continuousOn_const.div (continuousOn_id.pow 2)
    intro u U;exact pow_ne_zero _ (P.trans_le U.1).ne'
  have I:IntervalIntegrable (fun u:ℝ ↦1/u^2) volume e 1:=ContinuousOn.intervalIntegrable_of_Icc E.le C
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le E.le
    (fun u U ↦(D u U).continuousAt.continuousWithinAt)
    (fun u U ↦D u ⟨U.1.le,U.2.le⟩) I
  simpa [one_div,sub_eq_add_neg,add_comm] using H
theorem residual_full {s:ℝ}(S:s∈Icc (0:ℝ) 1):IntervalIntegrable (AnnulusLimits.residual s) volume 0 1:=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (residual_i S)
def cutoff(s e:ℝ):ℝ:=(∫u in e..1,area s u)-1/(s*e)
theorem cutoff_exact {s e:ℝ}(S:s∈Ioo (0:ℝ) 1)(E:e∈Ioo (0:ℝ) 1):
    cutoff s e=((∫u in e..1,AnnulusLimits.residual s u)-1)/s:=by
  have C:ContinuousOn (fun u:ℝ ↦1/u^2) (Icc e 1):=by
    apply continuousOn_const.div (continuousOn_id.pow 2)
    intro u U
    exact pow_ne_zero _ (E.1.trans_le U.1).ne'
  have I:IntervalIntegrable (fun u:ℝ ↦1/u^2) volume e 1:=ContinuousOn.intervalIntegrable_of_Icc E.2.le C
  have R:IntervalIntegrable (AnnulusLimits.residual s) volume e 1:=(residual_full (Ioo_subset_Icc_self S)).mono_set (by
    rw [uIcc_of_le E.2.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc E.1.le le_rfl)
  have H:(∫u in e..1,area s u)=((∫u in e..1,AnnulusLimits.residual s u)+(∫u in e..1,1/u^2))/s:=by
    rw [←intervalIntegral.integral_add R I,←intervalIntegral.integral_div]
    simp only [intervalIntegral.integral_of_le E.2.le,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo;intro u U
    have J:=residual_identity S (Ioo_subset_Ioo_left E.1.le U)
    change area s u=(AnnulusLimits.residual s u+1/u^2)/s
    apply (eq_div_iff S.1.ne').2
    linear_combination J
  unfold cutoff
  rw [H,invsq_integral E.1 E.2]
  field_simp [S.1.ne',E.1.ne'] <;>ring
theorem residual_at_zero(s:ℝ):ContinuousAt (AnnulusLimits.residual s) 0:=by unfold AnnulusLimits.residual A B;fun_prop (disch:=norm_num)
theorem residual_left {s:ℝ}(S:s∈Icc (0:ℝ) 1):
    Tendsto (fun e ↦∫u in e..1,AnnulusLimits.residual s u) (𝓝[>] (0:ℝ)) (𝓝 (∫u in Ioo (0:ℝ) 1,AnnulusLimits.residual s u)):=by
  have H:StronglyMeasurable (AnnulusLimits.residual s):=by apply Measurable.stronglyMeasurable;unfold AnnulusLimits.residual A B;fun_prop
  have D:=intervalIntegral.integral_hasDerivAt_left (residual_full S) H.stronglyMeasurableAtFilter (residual_at_zero s)
  have E:=D.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simpa only [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] using E
theorem cutoff_limit {s:ℝ}(S:s∈Ioo (0:ℝ) 1):
    Tendsto (cutoff s) (𝓝[>] (0:ℝ)) (𝓝 (halfArea s)):=by
  unfold halfArea ren
  apply (((residual_left (Ioo_subset_Icc_self S)).sub_const 1).div_const s).congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with e E U
  exact (cutoff_exact S ⟨E.out,U⟩).symm
def localCutoff(s e:ℝ):ℝ:=(∫u in e..1,area s u)-sqrt (A s e)/(s*e)
def localResidual(s e:ℝ):ℝ:=s*e/(sqrt (A s e)+1)
theorem local_difference {s e:ℝ}(S:s∈Ioo (0:ℝ) 1)(E:e∈Ioo (0:ℝ) 1):
    localCutoff s e=cutoff s e+localResidual s e:=by
  have P:=A_closed (Ioo_subset_Icc_self S) E
  have H:((sqrt (A s e)-1)*(sqrt (A s e)+1))= -(s^2*e^2):=by
    calc _=(sqrt (A s e))^2-1:=by ring
         _=_:=by rw [sq_sqrt P.le];unfold A;ring
  unfold localCutoff cutoff localResidual
  field_simp [S.1.ne',E.1.ne',show sqrt (A s e)+1≠0 by positivity]
  nlinarith only [H]
theorem local_limit {s:ℝ}(S:s∈Ioo (0:ℝ) 1):
    Tendsto (localCutoff s) (𝓝[>] (0:ℝ)) (𝓝 (halfArea s)):=by
  have C:ContinuousAt (localResidual s) 0:=by unfold localResidual A;fun_prop (disch:=norm_num)
  have H:Tendsto (localResidual s) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [localResidual] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have E:=(cutoff_limit S).add H
  rw [add_zero] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with e E U
  exact (local_difference S ⟨E.out,U⟩).symm
def diskCut(a:ℝ):ℝ:=(∫t in a..(π/2),f t)-cos a/sin a
theorem disk_exact {a:ℝ}(P:0 < a)(Q:a<π/2):
    diskCut a=sin a/(1+cos a)-1:=by
  have D(t:ℝ)(T:t∈Icc a (π/2)):HasDerivAt (fun t:ℝ ↦ -(sin t)⁻¹) (f t) t:=by
    have S:sin t≠0:=(sin_pos_of_pos_of_lt_pi (P.trans_le T.1) (by linarith [pi_pos,T.2])).ne'
    apply ((Real.hasDerivAt_sin t).inv S).neg.congr_deriv
    unfold f;field_simp [S] <;>ring
  have C:ContinuousOn f (Icc a (π/2)):=by
    unfold f;apply continuous_cos.continuousOn.div (continuous_sin.continuousOn.pow 2)
    intro t T;exact pow_ne_zero _ (sin_pos_of_pos_of_lt_pi (P.trans_le T.1) (by linarith [pi_pos,T.2])).ne'
  have I:IntervalIntegrable f volume a (π/2):=ContinuousOn.intervalIntegrable_of_Icc Q.le C
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Q.le
    (fun t T ↦(D t T).continuousAt.continuousWithinAt) (fun t T ↦D t ⟨T.1.le,T.2.le⟩) I
  unfold diskCut;rw [E,sin_pi_div_two,inv_one]
  have S:sin a≠0:=(sin_pos_of_pos_of_lt_pi P (by linarith [pi_pos])).ne'
  have K:1+cos a≠0:=by have :=cos_pos_of_mem_Ioo (show a∈Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],Q⟩);positivity
  field_simp [S,K]
  nlinarith [sin_sq_add_cos_sq a]
theorem disk_limit:Tendsto diskCut (𝓝[>] (0:ℝ)) (𝓝 (-1)):=by
  have C:ContinuousAt (fun a:ℝ ↦sin a/(1+cos a)-1) 0:=by fun_prop (disch:=norm_num)
  have H:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  norm_num at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<π/2 by positivity)).filter_mono nhdsWithin_le_nhds] with a A P
  exact (disk_exact A.out P).symm
#print axioms cutoff_exact
#print axioms local_limit
#print axioms disk_limit
end AdS5CFT4.Localization.AnnulusCutoff
