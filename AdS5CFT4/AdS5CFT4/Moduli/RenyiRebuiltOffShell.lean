import AdS5CFT4.Moduli.RenyiRebuiltCartan
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Reconstructed nonlinear Cartan-action response lemma. It concerns
the original undisturbed metric and a real bounded profile whose
measured weighted L² norm is finite. No smooth nonlinear hairy branch
or integration of gravitational backreaction is assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real Filter Set MeasureTheory
open scoped Topology
def defect(s:ℝ):ℝ:=if s=0 then -2 else (physicalV s-physicalV 0)/s^2
private theorem doublecosh(s:ℝ):cosh s-1=2*(sinh (s/2))^2:=by
  rw [show cosh s=cosh (2*(s/2)) by congr 1 <;>ring,cosh_two_mul]
  nlinarith only [cosh_sq_sub_sinh_sq (s/2)]
theorem defect_limit:Tendsto defect (𝓝 0) (𝓝 (-2)):=by
  have h:HasDerivAt sinh 1 0:=by simpa using hasDerivAt_sinh 0
  have j:Tendsto (fun s:ℝ=>sinh s/s) (𝓝[≠] 0) (𝓝 1):=by
    have e:slope sinh 0=(fun s:ℝ=>sinh s/s):=by funext s;rw [slope_def_field,sinh_zero,sub_zero,sub_zero]
    rw [←e];exact h.tendsto_slope
  have cj:Tendsto (fun s:ℝ=>s/2) (𝓝[≠] 0) (𝓝[≠] 0):=by
    apply tendsto_nhdsWithin_iff.mpr;constructor
    · simpa using ((tendsto_id : Tendsto (fun s:ℝ=>s) (𝓝 0) (𝓝 0)).div_const 2).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs:s≠0);exact div_ne_zero hs (by norm_num)
  have e:ContinuousAt (fun s:ℝ=>2*cosh s-6) 0:=by fun_prop
  have k:=(((j.comp cj).pow 2).div_const 2).mul (e.tendsto.mono_left nhdsWithin_le_nhds)
  norm_num at k
  have punct:Tendsto defect (𝓝[≠] 0) (𝓝 (-2)):=by
    apply k.congr';filter_upwards [self_mem_nhdsWithin] with s (sn:s≠0)
    have p:physicalV s-physicalV 0=(cosh s-1)*(2*cosh s-6):=by rw [physical_potential,physical_potential];norm_num;ring
    rw [defect,if_neg sn,p,doublecosh]
    change ((sinh (s/2)/(s/2))^2/2)*(2*cosh s-6)=_
    field_simp [sn] <;>ring
  have p:Tendsto defect (𝓝[≠] (0:ℝ)) (𝓝 (defect 0)):=by rw [show defect 0=(-2:ℝ) by simp [defect]];exact punct
  have c:ContinuousAt defect 0:=continuousAt_iff_punctured_nhds.mpr p
  convert c.tendsto using 1 <;>simp [defect]
theorem exact_defect(t s:ℝ):physicalV (t*s)-physicalV 0=t^2*s^2*defect (t*s):=by
  by_cases e:t*s=0
  · rw [e,sub_self,defect,if_pos rfl]
    rw [←mul_pow,e];norm_num
  · rw [defect,if_neg e]
    rw [←mul_pow];field_simp [pow_ne_zero 2 e,left_ne_zero_of_mul e,right_ne_zero_of_mul e] <;>ring
def fullChange {X:Type*}[MeasurableSpace X](μ:Measure X)(w ψ:X→ℝ)(K t:ℝ):ℝ:=
  K*t^2/2+∫x,w x*(physicalV (t*ψ x)-physicalV 0) ∂μ
theorem action_response {X:Type*}[MeasurableSpace X](μ:Measure X)(w ψ:X→ℝ)
    (wm:Measurable w)(pm:Measurable ψ)(M K:ℝ)(bound:∀x,|ψ x|≤M)(pos:∀x,0≤w x)
    (integrable:Integrable (fun x=>w x*ψ x^2) μ):
    Tendsto (fun t:ℝ=>fullChange μ w ψ K t/t^2) (𝓝[≠] 0)
      (𝓝 (K/2-2*∫x,w x*ψ x^2 ∂μ)):=by
  let W:=fun x=>w x*ψ x^2
  have dm:Measurable defect:=by
    have C:Continuous physicalV:=by rw [funext physical_potential];fun_prop
    have e:defect=({0}:Set ℝ).piecewise (fun _=> -2) (fun s=>(physicalV s-physicalV 0)/s^2):=by
      funext s;by_cases h:s=0 <;>simp [defect,Set.piecewise,h]
    rw [e];exact measurable_const.piecewise (measurableSet_singleton (0:ℝ)) ((C.measurable.sub_const _).div (show Measurable (fun s:ℝ=>s^2) from (continuous_id.pow 2).measurable))
  have mpos:∀x,0≤W x:=fun x=>mul_nonneg (pos x) (sq_nonneg _)
  obtain ⟨δ,δp,δb⟩:=Metric.mem_nhds_iff.mp (defect_limit (Ioo_mem_nhds (show (-3:ℝ)< -2 by norm_num) (show (-2:ℝ)<3 by norm_num)))
  have small:∀ᶠ t:ℝ in 𝓝[≠] 0,|t|<δ/(|M|+1):=
    ((continuous_abs.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa using (show 0<δ/(|M|+1) by positivity))
  have h:=tendsto_integral_filter_of_dominated_convergence (l:=𝓝[≠] (0:ℝ)) (μ:=μ)
    (F:=fun t x=>W x*defect (t*ψ x)) (f:=fun x=>W x*(-2)) (fun x=>3*W x)
    (.of_forall fun t=>(integrable.aestronglyMeasurable.mul (dm.comp (pm.const_mul t)).aestronglyMeasurable))
    (small.mono fun t ht=>.of_forall fun x=>by
      have b:|t*ψ x|<δ:=by
        rw [abs_mul];apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((bound x).trans (le_abs_self M)) (abs_nonneg t))
        have k:|t| *(|M|+1)<δ:=(lt_div_iff₀ (by positivity)).mp ht
        nlinarith [abs_nonneg t]
      have hx:defect (t*ψ x)∈Ioo (-3:ℝ) 3:=δb (show t*ψ x∈Metric.ball 0 δ from Metric.mem_ball.mpr (by simpa [Real.dist_eq] using b))
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mpos x)]
      have p:|defect (t*ψ x)|≤3:=abs_le.mpr ⟨hx.1.le,hx.2.le⟩
      simpa [mul_comm] using mul_le_mul_of_nonneg_left p (mpos x))
    (integrable.const_mul 3)
    (.of_forall fun x=>by
      have t:Tendsto (fun t:ℝ=>t*ψ x) (𝓝[≠] 0) (𝓝 0):=by
        simpa using ((tendsto_id : Tendsto (fun t:ℝ=>t) (𝓝 (0:ℝ)) (𝓝 0)).mul_const (ψ x)).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
      exact (defect_limit.comp t).const_mul (W x))
  rw [integral_mul_const] at h
  have j:=h.const_add (K/2)
  have eq:K/2+(∫x,W x ∂μ)*(-2)=K/2-2*(∫x,w x*ψ x^2 ∂μ):=by unfold W;ring
  rw [eq] at j
  apply j.congr'
  filter_upwards [self_mem_nhdsWithin] with t (tn:t≠0)
  have eqn:(∫x,w x*(physicalV (t*ψ x)-physicalV 0) ∂μ)=t^2*(∫x,W x*defect (t*ψ x) ∂μ):=by
    rw [←integral_const_mul]
    apply integral_congr_ae;exact .of_forall fun x=>by
      change w x*(physicalV (t*ψ x)-physicalV 0)=t^2*(W x*defect (t*ψ x))
      rw [exact_defect];unfold W;ring
  rw [fullChange,eqn];field_simp [tn] <;>ring
theorem actual_action_decreases {X:Type*}[MeasurableSpace X](μ:Measure X)(w ψ:X→ℝ)
    (wm:Measurable w)(pm:Measurable ψ)(M K:ℝ)(bound:∀x,|ψ x|≤M)(pos:∀x,0≤w x)
    (integrable:Integrable (fun x=>w x*ψ x^2) μ)(negative:K/2-2*(∫x,w x*ψ x^2 ∂μ)<0):
    ∀ᶠ t in 𝓝[≠] (0:ℝ),fullChange μ w ψ K t<0:=by
  have h:=action_response μ w ψ wm pm M K bound pos integrable
  filter_upwards [self_mem_nhdsWithin,h.eventually_lt_const negative] with t (tn:t≠0) q
  simpa using (div_lt_iff₀ (sq_pos_of_ne_zero tn)).mp q
#print axioms defect_limit
#print axioms action_response
#print axioms actual_action_decreases
end AdS5CFT4.Moduli.RenyiRebuilt
