import AdS5CFT4.Protected.RS5SourceMass
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Even/odd spin-vector numerator source recovery as genuine
bounded continuous boundary test integrals on the original E⁴.
At the positive source chirality sign, the minus Γ0 factor acts
as identity. This is a source normalization, before specifying
the IIB quadratic kinetic coefficient or boundary variational term. -/
noncomputable section
namespace AdS5CFT4.Protected.RS5.Source
open AdS5CFT4.Protected.Witten MeasureTheory Filter
open scoped Topology
lemma general_dilation_continuity {p:E4→ℝ}(hp:Integrable p)(x:E4){f:E4→ℝ}(hf:Continuous f)
    {M:ℝ}(bd:∀u,‖f u‖≤M):Continuous (fun z:ℝ=>∫v:E4,p v*f (x-z • v)):=by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply continuousAt_of_dominated (bound:=fun v=>‖p v‖*M)
  · exact Eventually.of_forall fun t=>hp.aestronglyMeasurable.mul (hf.comp (by fun_prop:Continuous (fun v:E4=>x-t • v))).aestronglyMeasurable
  · exact Eventually.of_forall fun t=>Eventually.of_forall fun v=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left (bd _) (norm_nonneg _)
  · exact hp.norm.mul_const M
  · exact Eventually.of_forall fun v=>by fun_prop
lemma convolve {p:E4→ℝ}{z:ℝ}(hz:0<z)(x:E4)(f:E4→ℝ):
    (∫a:E4,z⁻¹^4*p (z⁻¹ • (x-a))*f a)=∫v:E4,p v*f (x-z • v):=by
  let F:=fun v:E4=>p v*f (x-z • v)
  have E(a:E4):z⁻¹^4*p (z⁻¹ • (x-a))*f a=z⁻¹^4*F (z⁻¹ • (x-a)):=by
    unfold F;rw [smul_smul,mul_inv_cancel₀ hz.ne',one_smul,sub_sub_cancel];ring
  simp_rw [E]
  rw [integral_const_mul,integral_sub_left_eq_self (fun v=>F (z⁻¹ • v)) volume x,
    Measure.integral_comp_inv_smul_of_nonneg volume F hz.le,show Module.finrank ℝ E4=4 by simp [E4,AdS5CFT4.Protected.Witten.E],smul_eq_mul]
  field_simp [hz.ne'] <;>rfl
theorem true_source_limit {p:E4→ℝ}(hp:Integrable p)(x:E4){f:E4→ℝ}(hf:Continuous f)
    {M:ℝ}(bd:∀u,‖f u‖≤M):
    Tendsto (fun z:ℝ=>∫a:E4,z⁻¹^4*p (z⁻¹ • (x-a))*f a) (𝓝[>] 0)
       (𝓝 ((∫u:E4,p u)*f x)):=by
  have V:(∫v:E4,p v*f (x-(0:ℝ) • v))=(∫u:E4,p u)*f x:=by
    simp only [zero_smul,sub_zero,integral_mul_const]
  rw [←V]
  apply ((general_dilation_continuity hp x hf bd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (convolve (p:=p) hz x f).symm
theorem even_source_limit(i j:Fin 4)(x:E4){f:E4→ℝ}(hf:Continuous f){M:ℝ}(bd:∀u,‖f u‖≤M):
    Tendsto (fun z:ℝ=>∫a:E4,z⁻¹^4*(normalizer*even i j (z⁻¹ • (x-a)))*f a) (𝓝[>] 0)
       (𝓝 (MaxwellSource.eta i j*f x)):=by
  have H:=true_source_limit ((even_L1 i j).const_mul normalizer) x hf bd
  rw [even_mass] at H;exact H
theorem odd_source_limit(k i j:Fin 4)(x:E4){f:E4→ℝ}(hf:Continuous f){M:ℝ}(bd:∀u,‖f u‖≤M):
    Tendsto (fun z:ℝ=>∫a:E4,z⁻¹^4*(normalizer*odd k i j (z⁻¹ • (x-a)))*f a) (𝓝[>] 0) (𝓝 0):=by
  have H:=true_source_limit ((odd_L1 k i j).const_mul normalizer) x hf bd
  simpa only [integral_const_mul,odd_mass,mul_zero,zero_mul] using H
#print axioms even_source_limit
#print axioms odd_source_limit
end AdS5CFT4.Protected.RS5.Source
