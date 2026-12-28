import AdS5CFT4.Gauge.RVectorScreenGround
/-! Genuine trial profile t(u)=u²(1-u²/3): source-free and finite
regular horizon, original vector weights. Exact compact form Rayleigh
upper bound, distinct from a numerical eigenvalue or assumed spectrum.
Use the previously proved arbitrary polynomial measure integral. -/
noncomputable section
namespace AdS5CFT4.Gauge.RVectorScreen
open Real Set Filter MeasureTheory
open scoped Topology Interval

def trial(u:ℝ):ℝ:=u^2*(1-u^2/3)
def trialD(u:ℝ):ℝ:=2*u-4*u^3/3

theorem trial_jet (u:ℝ):HasDerivAt trial (trialD u) u:=by
  unfold trial trialD
  convert (hasDerivAt_pow 2 u).mul (((hasDerivAt_pow 2 u).div_const 3).const_sub 1) using 1
  norm_num
  ring

def numPoly(u:ℝ):ℝ:=u*(1-u^4)*(2-4*u^2/3)^2
def denPoly(u:ℝ):ℝ:=u^3*(1-u^2/3)^2
theorem num_exact {u:ℝ}(hu:0<u):energy trial trialD u=numPoly u:=by
  unfold energy trialD p numPoly
  field_simp [hu.ne'] <;>ring
theorem den_exact {u:ℝ}(hu:0<u):normDensity trial u=denPoly u:=by
  unfold normDensity w trial denPoly
  field_simp [hu.ne'] <;>ring

def numCoeff:Fin 5→ℝ:=![4,-16/3,-20/9,16/3,-16/9]
def denCoeff:Fin 3→ℝ:=![1,-2/3,1/9]
theorem num_expansion (u:ℝ):numPoly u=∑i:Fin 5,numCoeff i*u^(2*i.val+1):=by
  norm_num [numPoly,numCoeff,Fin.sum_univ_succ];ring
theorem den_expansion (u:ℝ):denPoly u=∑i:Fin 3,denCoeff i*u^(2*i.val+3):=by
  norm_num [denPoly,denCoeff,Fin.sum_univ_succ];ring

theorem num_integral:(∫u in domain,energy trial trialD u)=106/135:=by
  change (∫u in Ioo (0:ℝ) 1,energy trial trialD u)=106/135
  rw [setIntegral_congr_fun measurableSet_Ioo (fun u hu=>num_exact hu.1),
    ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  simp_rw [num_expansion]
  rw [AxionScreen.integral_poly]
  norm_num [numCoeff,Fin.sum_univ_succ]
theorem den_integral:(∫u in domain,normDensity trial u)=11/72:=by
  change (∫u in Ioo (0:ℝ) 1,normDensity trial u)=11/72
  rw [setIntegral_congr_fun measurableSet_Ioo (fun u hu=>den_exact hu.1),
    ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  simp_rw [den_expansion]
  rw [AxionScreen.integral_poly]
  norm_num [denCoeff,Fin.sum_univ_succ]

theorem trial_reg:Regular trial trialD:=by
  refine ⟨fun u _=>trial_jet u,?_,?_,?_,?_,?_,?_⟩
  · exact (show Continuous trialD by unfold trialD;fun_prop).continuousOn
  · refine ⟨1,?_⟩
    have T:Tendsto (fun u:ℝ=>1-u^2/3) (𝓝[>] 0) (𝓝 1):=by
      simpa using ((AxionScreen.ε_limit.pow 2).div_const 3).const_sub 1
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin] with u (h:0<u)
    unfold trial
    field_simp [h.ne'] <;>ring
  · refine ⟨trial 1,?_⟩
    exact (show Continuous trial by unfold trial;fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · apply ((show Continuous numPoly by unfold numPoly;fun_prop).integrableOn_Icc).mono_set Ioo_subset_Icc_self |>.congr_fun (fun u hu=>(num_exact hu.1).symm) measurableSet_Ioo
  · apply ((show Continuous denPoly by unfold denPoly;fun_prop).integrableOn_Icc).mono_set Ioo_subset_Icc_self |>.congr_fun (fun u hu=>(den_exact hu.1).symm) measurableSet_Ioo
  · rw [den_integral];norm_num

def rayleigh(f d:ℝ→ℝ):ℝ:=(∫u in domain,energy f d u)/(∫u in domain,normDensity f u)

theorem rayleigh_lower {f d:ℝ→ℝ}(R:Regular f d):4≤rayleigh f d:=
  (le_div_iff₀ R.positive_norm).mpr (universal_lower R)
theorem trial_value:rayleigh trial trialD=848/165:=by
  unfold rayleigh;rw [num_integral,den_integral];norm_num

def RayleighValues:Set ℝ:={v|∃f d:ℝ→ℝ,Regular f d ∧ rayleigh f d=v}
def infimum:ℝ:=sInf RayleighValues

theorem exact_bounds:(4:ℝ) ≤ infimum ∧ infimum ≤ 848/165:=by
  have M:rayleigh trial trialD∈RayleighValues:=⟨trial,trialD,trial_reg,rfl⟩
  have B:BddBelow RayleighValues:=⟨4,fun v ⟨f,d,R,E⟩=>E ▸ rayleigh_lower R⟩
  exact ⟨le_csInf ⟨_,M⟩ (fun v ⟨f,d,R,E⟩=>E ▸ rayleigh_lower R),trial_value ▸ csInf_le B M⟩
#print axioms num_integral
#print axioms den_integral
#print axioms trial_reg
#print axioms exact_bounds
end AdS5CFT4.Gauge.RVectorScreen
