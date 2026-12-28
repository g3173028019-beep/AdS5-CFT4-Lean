import AdS5CFT4.Protected.RS5BoundaryDistribution

/-! True Dirichlet source matrix weight for the entire integer
n=Δ+1/2≥4 tower. The spinor slash has no RS inversion tensor;
use the independent radial mass and genuine odd measure parity. -/
noncomputable section
namespace AdS5CFT4.Protected.Dilatino
open AdS5CFT4.Protected.Witten AdS5CFT4.SUSY.SchurKK MeasureTheory Finset Real Filter
open scoped BigOperators Topology
def Cn(n:ℕ):ℝ:=((n:ℝ)-1)*((n:ℝ)-2)/π^2
def oddRadial(n:ℕ)(a:Fin 4)(u:E4):ℝ:=u a*MaxwellSource.scalar n u
lemma odd_L1 {n:ℕ}(hn:3<(n:ℝ))(a:Fin 4):Integrable (oddRadial n a):=by
  have hnat:3<n:=by exact_mod_cast hn
  have h:2<((n-1:ℕ):ℝ):=by rw [Nat.cast_sub (by omega : 1≤n)];push_cast;linarith
  apply (MaxwellSource.scalarL1 (n-1) h).mono' (by apply Measurable.aestronglyMeasurable;unfold oddRadial MaxwellSource.scalar;fun_prop)
  filter_upwards with u
  have H:0<1+‖u‖^2:=by positivity
  have K:|u a|≤‖u‖:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u a
  have E:|u a|≤1+‖u‖^2:=by nlinarith only [K,sq_nonneg (‖u‖-1/2)]
  unfold oddRadial MaxwellSource.scalar
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤((1+‖u‖^2)^n)⁻¹)]
  calc _≤(1+‖u‖^2)*((1+‖u‖^2)^n)⁻¹:=mul_le_mul_of_nonneg_right E (by positivity)
       _=_:=by rw [show (1+‖u‖^2)^n=(1+‖u‖^2)^(n-1)*(1+‖u‖^2) by rw [←pow_succ,Nat.sub_add_cancel (by omega)]];field_simp [H.ne',pow_ne_zero _ H.ne'] <;>ring
lemma odd_mass(n:ℕ)(a:Fin 4):(∫u:E4,oddRadial n a u)=0:=by
  let J:E4≃ₗᵢ[ℝ] E4:=LinearIsometryEquiv.neg ℝ
  have H:=J.measurePreserving.integral_comp J.toHomeomorph.measurableEmbedding (oddRadial n a)
  change (∫u:E4,oddRadial n a (-u))=∫u:E4,oddRadial n a u at H
  have E(u:E4):oddRadial n a (-u)= -oddRadial n a u:=by unfold oddRadial MaxwellSource.scalar;simp [PiLp.neg_apply]
  simp_rw [E,integral_neg] at H;linarith
lemma even_mass {n:ℕ}(hn:3<(n:ℝ)):(∫u:E4,Cn n*MaxwellSource.scalar n u)=1:=by
  rw [integral_const_mul,MaxwellSource.radial_mass n (by linarith)]
  unfold Cn
  field_simp [pi_ne_zero,show (n:ℝ)-1≠0 by linarith,show (n:ℝ)-2≠0 by linarith] <;>ring
def shape(n:ℕ)(s:ℂ)(m j:Spin)(u:E4):ℂ:=s*(Γ 0 m j*((Cn n*MaxwellSource.scalar n u:ℝ):ℂ)+
    ∑k:Fin 4,Γ k.succ m j*((Cn n*oddRadial n k u:ℝ):ℂ))
lemma shape_L1{n:ℕ}(hn:3<(n:ℝ))(s:ℂ)(m j:Spin):Integrable (shape n s m j):=by
  have A:Integrable (fun u:E4=>Γ 0 m j*((Cn n*MaxwellSource.scalar n u:ℝ):ℂ)):=((MaxwellSource.scalarL1 n (by linarith)).const_mul _).ofReal.const_mul _
  have B(k:Fin 4):Integrable (fun u:E4=>Γ k.succ m j*((Cn n*oddRadial n k u:ℝ):ℂ)):=((odd_L1 hn k).const_mul _).ofReal.const_mul _
  exact (A.add (integrable_finsetSum Finset.univ (fun k _=>B k))).const_mul _
theorem actual_shape_mass {n:ℕ}(hn:3<(n:ℝ))(s:ℂ)(m j:Spin):(∫u:E4,shape n s m j u)=s*Γ 0 m j:=by
  have A:Integrable (fun u:E4=>Γ 0 m j*((Cn n*MaxwellSource.scalar n u:ℝ):ℂ)):=((MaxwellSource.scalarL1 n (by linarith)).const_mul _).ofReal.const_mul _
  have B(k:Fin 4):Integrable (fun u:E4=>Γ k.succ m j*((Cn n*oddRadial n k u:ℝ):ℂ)):=((odd_L1 hn k).const_mul _).ofReal.const_mul _
  unfold shape
  rw [integral_const_mul,integral_add A (integrable_finsetSum _ (fun k _=>B k)),integral_finsetSum _ (fun k _=>B k),integral_const_mul]
  have E:(∫u:E4,((Cn n*MaxwellSource.scalar n u:ℝ):ℂ))=1:=by rw [integral_complex_ofReal,even_mass hn,Complex.ofReal_one]
  have F(k:Fin 4):(∫u:E4,Γ k.succ m j*((Cn n*oddRadial n k u:ℝ):ℂ))=0:=by
    rw [integral_const_mul,integral_complex_ofReal,integral_const_mul,odd_mass,mul_zero,Complex.ofReal_zero,mul_zero]
  rw [E]
  simp only [F,sum_const_zero,mul_one,add_zero]
/-- Generic complex matrix shape approximate identity, with the
same actual dilated and translated Lebesgue measure as the
independent RS calculation. -/
theorem complex_shape_source {p:E4→ℂ}(hp:Integrable p)(x:E4){f:E4→ℝ}(hf:Continuous f){M:ℝ}(bd:∀u,‖f u‖≤M):
    Tendsto (fun z:ℝ=>∫a:E4,((z⁻¹^4:ℝ):ℂ)*p (z⁻¹ • (x-a))*(f a:ℂ)) (𝓝[>] 0)
       (𝓝 ((∫u:E4,p u)*(f x:ℂ))):=by
  have C:Continuous (fun z:ℝ=>∫v:E4,p v*(f (x-z • v):ℂ)):=by
    apply continuous_iff_continuousAt.mpr;intro z
    apply continuousAt_of_dominated (bound:=fun v=>‖p v‖*M)
    · exact Eventually.of_forall fun t=>hp.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp (hf.comp (by fun_prop:Continuous (fun v:E4=>x-t • v)))).aestronglyMeasurable
    · exact Eventually.of_forall fun t=>Eventually.of_forall fun v=>by rw [norm_mul,Complex.norm_real];exact mul_le_mul_of_nonneg_left (bd _) (norm_nonneg _)
    · exact hp.norm.mul_const M
    · exact Eventually.of_forall fun v=>by fun_prop
  have V:(∫v:E4,p v*(f (x-(0:ℝ) • v):ℂ))=(∫u:E4,p u)*(f x:ℂ):=by simp only [zero_smul,sub_zero,integral_mul_const]
  rw [←V]
  apply (C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (AdS5CFT4.Protected.RS5.Source.original_convolve hz x f).symm
#print axioms actual_shape_mass
#print axioms complex_shape_source
end AdS5CFT4.Protected.Dilatino
