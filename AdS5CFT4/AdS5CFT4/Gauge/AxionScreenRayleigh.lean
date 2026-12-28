import AdS5CFT4.Gauge.AxionScreenFiniteCutoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Remove the two interior cutoffs using actual integrable physical
quadratic-form densities and true one-sided regularity. The universal lower
bound is not just a test-vector estimate. The upper bound uses the actual
trial profile in the same form domain. Spectral identification is separate. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionScreen
open Real Set Filter MeasureTheory
open scoped Topology Interval

theorem ε_limit:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds

theorem left_of_one:Tendsto (fun t:ℝ=>1-t) (𝓝[>] 0) (𝓝[<] (1:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using ε_limit.const_sub 1
  · filter_upwards [self_mem_nhdsWithin] with t (h:0<t);change 1-t<1;linarith

theorem small_cutoff:∀ᶠ t:ℝ in 𝓝[>] 0,0<t ∧ t<1/2:=by
  have H:∀ᶠ t:ℝ in 𝓝[>] 0,t<1/2:= nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))
  filter_upwards [self_mem_nhdsWithin,H] with t (h:0<t) j
  exact ⟨h,j⟩

theorem cutoff_limit {f:ℝ→ℝ}(I:IntegrableOn f domain):
    Tendsto (fun t=>∫u in t..1-t,f u) (𝓝[>] (0:ℝ)) (𝓝 (∫u in domain,f u)):=by
  let g:=domain.indicator f
  have G:Integrable g:=(integrable_indicator_iff measurableSet_Ioo).mpr I
  let F:=fun t:ℝ=>∫u in (0:ℝ)..t,g u
  have C:Continuous F:=G.continuous_primitive 0
  have F0:F 0=0:=by simp [F]
  have F1:F 1=∫u in domain,f u:=by
    unfold F g domain
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo]
    rw [show Ioo (0:ℝ) 1∩Ioc 0 1=Ioo 0 1 from Set.inter_eq_left.mpr Ioo_subset_Ioc_self]
  have A: Tendsto (fun t:ℝ=>F (1-t)) (𝓝[>] (0:ℝ)) (𝓝 (F 1)):=
    C.continuousAt.tendsto.comp (left_of_one.mono_right nhdsWithin_le_nhds)
  have B:Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F 0)):=C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have T:=A.sub B
  rw [F0,sub_zero,F1] at T
  apply T.congr'
  filter_upwards [small_cutoff] with t ht
  have ab:t≤1-t:=by linarith [ht.2]
  have E:(∫u in t..1-t,g u)=∫u in t..1-t,f u:=by
    apply intervalIntegral.integral_congr
    intro u hu
    have U:u∈Icc t (1-t):=by simpa [uIcc_of_le ab] using hu
    change domain.indicator f u=f u
    exact indicator_of_mem (show u∈domain from ⟨ht.1.trans_le U.1,U.2.trans_lt (by linarith [ht.1])⟩) f
  have W:=intervalIntegral.integral_add_adjacent_intervals (G.intervalIntegrable (a:=0) (b:=t))
    (G.intervalIntegrable (a:=t) (b:=1-t))
  change F (1-t)-F t=∫u in t..1-t,f u
  unfold F
  rw [←E]
  linarith

theorem universal_form_lower {f d:ℝ→ℝ}(R:Regular f d):
    (23/2)*(∫u in domain,normDensity f u)≤∫u in domain,energy f d u:=by
  obtain ⟨c,U⟩:=R.uv; obtain ⟨h,V⟩:=R.horizon
  have A:=work_lower_limit U
  have B:= (work_upper_limit V).comp left_of_one
  have C:=((cutoff_limit R.finite_norm).const_mul (23/2)).add B |>.sub A
  have L:Tendsto (fun t=>(23/2)*(∫u in t..1-t,normDensity f u)+boundaryWork f (1-t)-boundaryWork f t)
      (𝓝[>] (0:ℝ)) (𝓝 ((23/2)*(∫u in domain,normDensity f u))):=by simpa [Function.comp_def] using C
  apply le_of_tendsto_of_tendsto L (cutoff_limit R.finite_energy)
  filter_upwards [small_cutoff] with t ht
  exact cutoff_lower R ht.1 (by linarith [ht.2]) (by linarith [ht.1])

def rayleigh(f d:ℝ→ℝ):ℝ:=(∫u in domain,energy f d u)/(∫u in domain,normDensity f u)
theorem rayleigh_lower {f d:ℝ→ℝ}(R:Regular f d):23/2≤rayleigh f d:=
  (le_div_iff₀ R.positive_norm).mpr (universal_form_lower R)

theorem trial_reg:Regular G DG:=by
  refine ⟨fun u _=>G_jet u,?_,?_,?_,?_,?_,?_⟩
  · exact (show Continuous DG by unfold DG H P DP;fun_prop).continuousOn
  · have C:Continuous P:=by unfold P;fun_prop
    have T:=C.continuousAt.tendsto.comp (ε_limit.pow 2)
    refine ⟨1,?_⟩
    have U:Tendsto (fun u=>P (u^2)) (𝓝[>] (0:ℝ)) (𝓝 1):=by simpa [Function.comp_def,P] using T
    apply U.congr'
    filter_upwards [self_mem_nhdsWithin] with u (h:0<u)
    unfold G;field_simp [h.ne']
  · refine ⟨G 1,?_⟩
    exact (show Continuous G by unfold G P;fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · apply ((show Continuous numPoly by unfold numPoly H P DP;fun_prop).integrableOn_Icc).mono_set Ioo_subset_Icc_self |>.congr_fun (fun u hu=>(energy_exact hu.1).symm) measurableSet_Ioo
  · apply ((show Continuous denPoly by unfold denPoly P;fun_prop).integrableOn_Icc).mono_set Ioo_subset_Icc_self |>.congr_fun (fun u hu=>(norm_exact hu.1).symm) measurableSet_Ioo
  · unfold normDensity domain
    rw [setIntegral_congr_fun measurableSet_Ioo (fun u hu=>norm_exact hu.1),←integral_Ioc_eq_integral_Ioo,
      ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),measured_den]
    norm_num

def RayleighValues:Set ℝ:={v|∃f d:ℝ→ℝ,Regular f d ∧ rayleigh f d=v}
def infimum:ℝ:=sInf RayleighValues

theorem trial_value:rayleigh G DG=2932716804/253087781:=trial_rayleigh

theorem exact_bounds:23/2 ≤ infimum ∧ infimum≤2932716804/253087781:=by
  have M:rayleigh G DG∈RayleighValues:=⟨G,DG,trial_reg,rfl⟩
  have B:BddBelow RayleighValues:=⟨23/2,fun v ⟨f,d,R,E⟩=>E ▸ rayleigh_lower R⟩
  exact ⟨le_csInf ⟨_,M⟩ (fun v ⟨f,d,R,E⟩=>E ▸ rayleigh_lower R),trial_value ▸ csInf_le B M⟩
#print axioms universal_form_lower
#print axioms exact_bounds
end AdS5CFT4.Gauge.AxionScreen
