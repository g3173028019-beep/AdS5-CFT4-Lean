import AdS5CFT4.Protected.ScalarKLDensity
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The Δ↓1 scalar spectral endpoint is a true massless
measure concentration, not the substitution Δ=1 in a singular
continuum density. Weak convergence shown for every measurable
test on a fixed compact positive mass interval [0,R] with a
one-sided Lipschitz modulus at zero; in particular all
bounded-Lipschitz compactly supported tests. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open Real MeasureTheory Set Filter
open scoped Topology

def nearMass(β μ:ℝ):ℝ:=β*μ^(β-1)
lemma nearMass_L1(β R:ℝ)(hβ:0<β)(hR:0<R):
    IntegrableOn (nearMass β) (Ioc 0 R):=by
  have I:=intervalIntegral.intervalIntegrable_rpow' (r:=β-1) (a:=0) (b:=R) (by linarith)
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp I).const_mul β
lemma nearMass_total(β R:ℝ)(hβ:0<β)(hR:0<R):
    (∫μ:ℝ in Ioc 0 R,nearMass β μ)=R^β:=by
  unfold nearMass
  rw [integral_const_mul,←intervalIntegral.integral_of_le hR.le,integral_rpow (Or.inl (by linarith:-1<β-1)),
    show β-1+1=β by ring,Real.zero_rpow hβ.ne',sub_zero]
  field_simp [hβ.ne']
lemma nearMoment_L1(β R:ℝ)(hβ:0<β)(hR:0<R):
    IntegrableOn (fun μ=>nearMass β μ*μ) (Ioc 0 R):=by
  have I:=intervalIntegral.intervalIntegrable_rpow' (r:=β) (a:=0) (b:=R) (by linarith)
  refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp I).const_mul β).congr ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with μ hμ
  have H:0<μ:=hμ.1
  change β*μ^β=β*μ^(β-1)*μ
  rw [show β*μ^(β-1)*μ=β*(μ^(β-1)*μ^(1:ℝ)) by rw [Real.rpow_one];ring,←Real.rpow_add H,show β-1+1=β by ring]
lemma nearMass_moment(β R:ℝ)(hβ:0<β)(hR:0<R):
    (∫μ:ℝ in Ioc 0 R,nearMass β μ*μ)=β*R^(β+1)/(β+1):=by
  have H(μ:ℝ)(hμ:μ∈Ioc (0:ℝ) R):nearMass β μ*μ=β*μ^β:=by
    unfold nearMass
    rw [show β*μ^(β-1)*μ=β*(μ^(β-1)*μ^(1:ℝ)) by rw [Real.rpow_one];ring,
      ←Real.rpow_add hμ.1,show β-1+1=β by ring]
  rw [setIntegral_congr_fun measurableSet_Ioc H,integral_const_mul,←intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl (by linarith:-1<β)),Real.zero_rpow (by linarith:β+1≠0),sub_zero]
  ring
lemma density_factor(β:ℝ)(hβ:0<β):
    rhoFactor (1+β)=β*(16*π^2/(4^(1+β:ℝ)*Real.Gamma (1+β)^2)):=by
  unfold rhoFactor
  have E:1+β-1=β:=by ring
  rw [E]
  have G:Real.Gamma (1+β)=β*Real.Gamma β:=by simpa [add_comm] using Real.Gamma_add_one hβ.ne'
  have A:Real.Gamma β≠0:=(Gamma_pos_of_pos hβ).ne'
  have B:Real.Gamma (1+β)≠0:=(Gamma_pos_of_pos (by positivity)).ne'
  rw [pow_two,G]
  field_simp [A,hβ.ne',show (4:ℝ)^(1+β:ℝ)≠0 by positivity] <;>ring
def normalizedScalarFactor(β:ℝ):ℝ:=16*π^2/(4^(1+β:ℝ)*Real.Gamma (1+β)^2)
lemma scalarFactor_limit:Tendsto normalizedScalarFactor (𝓝[>] (0:ℝ)) (𝓝 (4*π^2)):=by
  have G:ContinuousAt Real.Gamma 1:=(Real.hasDerivAt_Gamma_of_pos one_pos).continuousAt
  have H:ContinuousAt normalizedScalarFactor 0:=by
    unfold normalizedScalarFactor
    have D:ContinuousAt (fun β:ℝ=>Real.Gamma (1+β)) 0:=by
      apply G.comp_of_eq (continuous_const.add continuous_id).continuousAt;norm_num
    have E:ContinuousAt (fun β:ℝ=>(4:ℝ)^(1+β:ℝ)) 0:=(Real.continuous_const_rpow (by norm_num:(4:ℝ)≠0)).continuousAt.comp (continuous_const.add continuous_id).continuousAt
    apply continuousAt_const.div (E.mul (D.pow 2))
    change (4:ℝ)^(1+0:ℝ)*Real.Gamma (1+0)^2≠0
    rw [add_zero,Real.rpow_one,Real.Gamma_one]
    norm_num
  have J:=H.continuousWithinAt.tendsto (s:=Ioi 0)
  have V:normalizedScalarFactor 0=4*π^2:=by unfold normalizedScalarFactor;rw [add_zero,Real.rpow_one,Real.Gamma_one];ring
  rw [V] at J;exact J
def weakRead(β R:ℝ)(f:ℝ→ℝ):ℝ:=∫μ:ℝ in Ioc 0 R,nearMass β μ*f μ
lemma weak_error_bound(β R M:ℝ)(hβ:0<β)(hR:0<R)(hM:0≤M)(f:ℝ→ℝ)(hf:Measurable f)
    (hLip:∀ μ∈Ioc (0:ℝ) R,|f μ-f 0|≤M*μ):
    |weakRead β R f-R^β*f 0|≤M*β*R^(β+1)/(β+1):=by
  have A:=nearMass_L1 β R hβ hR
  have B:=nearMoment_L1 β R hβ hR
  have C:IntegrableOn (fun μ=>nearMass β μ*(f μ-f 0)) (Ioc 0 R):=by
    refine (B.const_mul M).mono' (by unfold nearMass;fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with μ hμ
    have T:0≤nearMass β μ:=mul_nonneg hβ.le (Real.rpow_nonneg hμ.1.le _)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg T]
    calc _≤nearMass β μ*(M*μ):=mul_le_mul_of_nonneg_left (hLip μ hμ) T
         _=_:=by ring
  have D:IntegrableOn (fun μ=>nearMass β μ*f μ) (Ioc 0 R):=by
    refine (C.add (A.mul_const (f 0))).congr ?_
    exact Filter.Eventually.of_forall (fun μ=>by change nearMass β μ*(f μ-f 0)+nearMass β μ*f 0=_;ring)
  have E:weakRead β R f-R^β*f 0=∫μ:ℝ in Ioc 0 R,nearMass β μ*(f μ-f 0):=by
    unfold weakRead
    simp_rw [mul_sub]
    rw [integral_sub D (A.mul_const _),integral_mul_const,nearMass_total β R hβ hR]
  rw [E]
  calc _≤∫μ:ℝ in Ioc 0 R,‖nearMass β μ*(f μ-f 0)‖:=by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=volume.restrict (Ioc 0 R)) (fun μ=>nearMass β μ*(f μ-f 0)))
       _≤∫μ:ℝ in Ioc 0 R,M*(nearMass β μ*μ):=by
         apply integral_mono_ae C.norm (B.const_mul _)
         filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with μ hμ
         have T:0≤nearMass β μ:=mul_nonneg hβ.le (Real.rpow_nonneg hμ.1.le _)
         rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg T]
         calc _≤nearMass β μ*(M*μ):=mul_le_mul_of_nonneg_left (hLip μ hμ) T
              _=_:=by ring
       _=_:=by rw [integral_const_mul,nearMass_moment β R hβ hR];ring
theorem weak_delta_unit(R M:ℝ)(hR:0<R)(hM:0≤M)(f:ℝ→ℝ)(hf:Measurable f)
    (hLip:∀ μ∈Ioc (0:ℝ) R,|f μ-f 0|≤M*μ):
    Tendsto (fun β=>weakRead β R f) (𝓝[>] (0:ℝ)) (𝓝 (f 0)):=by
  have A0:ContinuousAt (fun β:ℝ=>R^β) 0:=(Real.continuous_const_rpow hR.ne').continuousAt
  have A:Tendsto (fun β:ℝ=>R^β) (𝓝[>] 0) (𝓝 (1:ℝ)):=by
    simpa using A0.continuousWithinAt.tendsto (s:=Ioi 0)
  have B:Tendsto (fun β:ℝ=>M*β*R^(β+1)/(β+1)) (𝓝[>] 0) (𝓝 0):=by
    have C:ContinuousAt (fun β:ℝ=>M*β*R^(β+1)/(β+1)) 0:=by fun_prop (disch:=norm_num [hR.ne'])
    simpa using C.continuousWithinAt.tendsto (s:=Ioi 0)
  have C:Tendsto (fun β=>weakRead β R f-R^β*f 0) (𝓝[>] 0) (𝓝 0):=by
    apply squeeze_zero_norm' _ B
    filter_upwards [self_mem_nhdsWithin] with β hβ
    rw [Real.norm_eq_abs]
    exact weak_error_bound β R M hβ hR hM f hf hLip
  have D:=C.add (A.mul_const (f 0))
  convert D using 1 <;>first | simp | funext β;ring
theorem true_singleton_weak_limit(R M:ℝ)(hR:0<R)(hM:0≤M)(f:ℝ→ℝ)(hf:Measurable f)
    (hLip:∀ μ∈Ioc (0:ℝ) R,|f μ-f 0|≤M*μ):
    Tendsto (fun β=>∫μ:ℝ in Ioc 0 R,density (1+β) μ*f μ) (𝓝[>] (0:ℝ)) (𝓝 (4*π^2*f 0)):=by
  have E:=scalarFactor_limit.mul (weak_delta_unit R M hR hM f hf hLip)
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with β hβ
  unfold normalizedScalarFactor weakRead
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with μ hm
  unfold density nearMass
  rw [density_factor β hβ,show 1+β-2=β-1 by ring]
  ring
#print axioms weak_error_bound
#print axioms true_singleton_weak_limit
end AdS5CFT4.Protected.ScalarKL
