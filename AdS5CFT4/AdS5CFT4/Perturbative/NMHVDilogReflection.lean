import AdS5CFT4.Perturbative.NMHVDilogIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.MeanValue
/-! # Euler reflection derived from the real logarithmic period.
No imported Li₂ functional identity: the derivative of the actual
integral comes from FTC, and the integration constant from its
absolutely convergent endpoint value. The logarithmic boundary
product is controlled by the derivative of log(1-x) at zero. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NMHV.Dilog
open Real Set Filter
open scoped Topology
def reflection (x:ℝ):ℝ:=D x+D (1-x)+log x*log (1-x)
theorem reflection_deriv {x:ℝ} (A:0<x) (B:x<1):HasDerivAt reflection 0 x:=by
  have H:0<1-x:=sub_pos.mpr B
  have J:1-x<1:=by linarith
  have E:HasDerivAt D (kernel x) x:=D_deriv A B
  have F:= (D_deriv H J).comp x ((hasDerivAt_id' x).const_sub 1)
  have L:=Real.hasDerivAt_log A.ne'
  have M:=((hasDerivAt_id' x).const_sub 1).log H.ne'
  unfold reflection
  apply ((E.add F).add (L.mul M)).congr_deriv
  unfold kernel
  simp only [sub_sub_cancel,mul_neg,mul_one]
  field_simp [A.ne',H.ne']
  ring
theorem log_product_zero:
    Tendsto (fun x:ℝ=>log x*log (1-x)) (𝓝[>] 0) (𝓝 0):=by
  have L:HasDerivAt (fun x:ℝ=>log (1-x)) (-1) 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_sub 1).log (by norm_num: (1:ℝ)-0≠0)
  have E:slope (fun x:ℝ=>log (1-x)) 0=(fun x=>log (1-x)/x):=by
    funext x
    rw [slope_def_field]
    simp
  have P:Tendsto (fun x:ℝ=>log (1-x)/x) (𝓝[>] 0) (𝓝 (-1)):=by
    rw [←E]
    exact L.tendsto_slope.mono_left (nhdsWithin_mono _ (fun x X=>X.ne'))
  have Q:Tendsto (fun x:ℝ=>log x*x) (𝓝[>] 0) (𝓝 0):=by
    simpa only [rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero (r:=1) zero_lt_one
  have H:=Q.mul P
  rw [zero_mul] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with x X
  have N:x≠0:=ne_of_gt X
  field_simp [N]
theorem nhdsGT_zero_le_Icc:𝓝[>] (0:ℝ)≤𝓝[Icc 0 1] 0:=by
  rw [nhdsWithin]
  apply le_inf nhdsWithin_le_nhds
  exact Filter.le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT (by norm_num:0<(1:ℝ))) Ioo_subset_Icc_self)
theorem D_zero_limit:Tendsto D (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have H:=D_cont 0 (show (0:ℝ)∈Icc 0 1 by norm_num)
  change Tendsto D (𝓝[Icc 0 1] 0) (𝓝 (D 0)) at H
  rw [D_zero] at H
  exact H.mono_left nhdsGT_zero_le_Icc
theorem D_one_limit:Tendsto (fun x:ℝ=>D (1-x)) (𝓝[>] 0) (𝓝 (π^2/6)):=by
  have P:ContinuousOn (fun x:ℝ=>D (1-x)) (Icc 0 1):=
    D_cont.comp ((continuous_const.sub continuous_id).continuousOn) (fun x X=>⟨by linarith [X.2],by linarith [X.1]⟩)
  have H:=P 0 (show (0:ℝ)∈Icc 0 1 by norm_num)
  change Tendsto (fun x:ℝ=>D (1-x)) (𝓝[Icc 0 1] 0) (𝓝 (D (1-0))) at H
  rw [sub_zero,D_one] at H
  exact H.mono_left nhdsGT_zero_le_Icc
theorem reflection_limit:Tendsto reflection (𝓝[>] (0:ℝ)) (𝓝 (π^2/6)):=by
  change Tendsto (fun x:ℝ=>D x+D (1-x)+log x*log (1-x)) (𝓝[>] 0) (𝓝 (π^2/6))
  simpa only [zero_add,add_zero] using (D_zero_limit.add D_one_limit).add log_product_zero
theorem actual_Euler_reflection {x:ℝ} (A:0<x) (B:x<1):
    D x+D (1-x)+log x*log (1-x)=π^2/6:=by
  have d:∀x∈Ioo (0:ℝ) 1,HasDerivAt reflection 0 x:=fun x X=>reflection_deriv X.1 X.2
  obtain ⟨c,C⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo (0:ℝ) 1).isPreconnected
    (fun x X=>(d x X).differentiableAt.differentiableWithinAt) (fun x X=>(d x X).deriv)
  have E:reflection=ᶠ[𝓝[>] (0:ℝ)](fun _=>c):=by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num:0<(1:ℝ))] with y Y
    exact C y Y
  have M:Tendsto reflection (𝓝[>] (0:ℝ)) (𝓝 c):=tendsto_const_nhds.congr' E.symm
  have F:c=π^2/6:=tendsto_nhds_unique M reflection_limit
  exact (C x ⟨A,B⟩).trans F
end AdS5CFT4.Perturbative.NMHV.Dilog
#print axioms AdS5CFT4.Perturbative.NMHV.Dilog.actual_Euler_reflection
