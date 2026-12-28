import AdS5CFT4.Protected.RS5BoundaryProfile

/-! Genuine finite spinor matrix boundary distribution. For arbitrary
bounded continuous real test sources, each matrix entry has exactly
the radial-chirality projector action −Γ0 times the identity vector
matrix. Applying to negative radial chirality gives the original
Dirichlet source, not a fitted coefficient from a correlator. -/
noncomputable section
namespace AdS5CFT4.Protected.RS5.Source
open AdS5CFT4.Protected.Witten AdS5CFT4.SUSY.SchurKK Matrix Finset Filter MeasureTheory
open scoped BigOperators Topology
def scaledShape(i j:Fin 4)(m n:Spin)(u:E4):ℂ:=
    -(Γ 0 m n)*((normalizer*even i j u:ℝ):ℂ)-
      ∑k:Fin 4,Γ k.succ m n*((normalizer*odd k i j u:ℝ):ℂ)
lemma shape_integrable(i j:Fin 4)(m n:Spin):Integrable (scaledShape i j m n):=by
  have A:Integrable (fun u:E4=>-(Γ 0 m n)*((normalizer*even i j u:ℝ):ℂ)):=((even_L1 i j).const_mul normalizer).ofReal.const_mul _
  have B(k:Fin 4):Integrable (fun u:E4=>Γ k.succ m n*((normalizer*odd k i j u:ℝ):ℂ)):=((odd_L1 k i j).const_mul normalizer).ofReal.const_mul _
  exact A.sub (integrable_finsetSum Finset.univ (fun k _=>B k))
theorem shape_mass(i j:Fin 4)(m n:Spin):(∫u:E4,scaledShape i j m n u)=-Γ 0 m n*(MaxwellSource.eta i j:ℂ):=by
  have A:Integrable (fun u:E4=>-(Γ 0 m n)*((normalizer*even i j u:ℝ):ℂ)):=((even_L1 i j).const_mul normalizer).ofReal.const_mul _
  have B(k:Fin 4):Integrable (fun u:E4=>Γ k.succ m n*((normalizer*odd k i j u:ℝ):ℂ)):=((odd_L1 k i j).const_mul normalizer).ofReal.const_mul _
  unfold scaledShape
  rw [integral_sub A (integrable_finsetSum Finset.univ (fun k _=>B k)),integral_finsetSum _ (fun k _=>B k),integral_const_mul]
  have E:(∫u:E4,((normalizer*even i j u:ℝ):ℂ))=(MaxwellSource.eta i j:ℂ):=by rw [integral_complex_ofReal,even_mass]
  have F(k:Fin 4):(∫u:E4,Γ k.succ m n*((normalizer*odd k i j u:ℝ):ℂ))=0:=by
    rw [integral_const_mul,integral_complex_ofReal,integral_const_mul,odd_mass,mul_zero,Complex.ofReal_zero,mul_zero]
  rw [E];simp only [F,sum_const_zero,sub_zero]
lemma actual_shape(z:ℝ)(hz:0<z)(u:E4)(i j:Fin 4)(m n:Spin):
    ((z^(-(1/2:ℝ)):ℝ):ℂ)*profileEntry z u i j m n=((z⁻¹^4:ℝ):ℂ)*scaledShape i j m n (z⁻¹ • u):=by
  rw [original_dilation z hz]
  unfold scaledShape
  push_cast
  have E:(∑k:Fin 4,Γ k.succ m n*((normalizer:ℂ)*(odd k i j (z⁻¹ • u):ℂ)))=
      (normalizer:ℂ)*∑k:Fin 4,Γ k.succ m n*(odd k i j (z⁻¹ • u):ℂ):=by
    rw [mul_sum];apply sum_congr rfl;intro k hk;ring
  rw [E];ring
lemma original_convolve {p:E4→ℂ}{z:ℝ}(hz:0<z)(x:E4)(f:E4→ℝ):
    (∫a:E4,((z⁻¹^4:ℝ):ℂ)*p (z⁻¹ • (x-a))*(f a:ℂ))=∫v:E4,p v*(f (x-z • v):ℂ):=by
  let F:=fun v:E4=>p v*(f (x-z • v):ℂ)
  have E(a:E4):((z⁻¹^4:ℝ):ℂ)*p (z⁻¹ • (x-a))*(f a:ℂ)=((z⁻¹^4:ℝ):ℂ)*F (z⁻¹ • (x-a)):=by
    unfold F;rw [smul_smul,mul_inv_cancel₀ hz.ne',one_smul,sub_sub_cancel];ring
  simp_rw [E]
  rw [integral_const_mul,integral_sub_left_eq_self (fun v=>F (z⁻¹ • v)) volume x,
    Measure.integral_comp_inv_smul_of_nonneg volume F hz.le,show Module.finrank ℝ E4=4 by simp [E4,AdS5CFT4.Protected.Witten.E],Complex.real_smul]
  push_cast
  have Z:(z:ℂ)≠0:=by exact_mod_cast hz.ne'
  field_simp [Z] <;>rfl
theorem actual_weak_source(i j:Fin 4)(m n:Spin)(x:E4){f:E4→ℝ}(hf:Continuous f){M:ℝ}(bd:∀u,‖f u‖≤M):
    Tendsto (fun z:ℝ=>∫a:E4,((z^(-(1/2:ℝ)):ℝ):ℂ)*profileEntry z (x-a) i j m n*(f a:ℂ)) (𝓝[>] 0)
       (𝓝 (-Γ 0 m n*(MaxwellSource.eta i j:ℂ)*(f x:ℂ))):=by
  let p:=scaledShape i j m n
  have hp:Integrable p:=shape_integrable i j m n
  have C:Continuous (fun z:ℝ=>∫v:E4,p v*(f (x-z • v):ℂ)):=by
    apply continuous_iff_continuousAt.mpr;intro z
    apply continuousAt_of_dominated (bound:=fun v=>‖p v‖*M)
    · exact Eventually.of_forall fun t=>hp.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp (hf.comp (by fun_prop:Continuous (fun v:E4=>x-t • v)))).aestronglyMeasurable
    · exact Eventually.of_forall fun t=>Eventually.of_forall fun v=>by rw [norm_mul,Complex.norm_real];exact mul_le_mul_of_nonneg_left (bd _) (norm_nonneg _)
    · exact hp.norm.mul_const M
    · exact Eventually.of_forall fun v=>by fun_prop
  have V:(∫v:E4,p v*(f (x-(0:ℝ) • v):ℂ))=-Γ 0 m n*(MaxwellSource.eta i j:ℂ)*(f x:ℂ):=by
    simp only [zero_smul,sub_zero,integral_mul_const,p,shape_mass]
  rw [←V]
  apply (C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp_rw [actual_shape z hz]
  exact (original_convolve hz x f).symm
lemma source_chirality_identity(i:Fin 4)(w:VS)(hc:∀a,Γ 0 *ᵥw a= -w a):
    ∑j:Fin 4,-(MaxwellSource.eta i j:ℂ) • (Γ 0 *ᵥw j.succ)=w i.succ:=by
  simp_rw [hc,smul_neg,neg_smul,neg_neg]
  rw [sum_eq_single i]
  · simp [MaxwellSource.eta]
  · intro j hj h;simp [MaxwellSource.eta,Ne.symm h]
  · simp
#print axioms shape_mass
#print axioms actual_weak_source
#print axioms source_chirality_identity
end AdS5CFT4.Protected.RS5.Source
