import AdS5CFT4.Localization.DefectTopOPE
import AdS5CFT4.Localization.Semicircle
/-! # Actual linear polynomial functionals at independent insertion scale
The planar topological defect localization measure is the original
compact sinh density. Keeping the real insertion scale independent of
the coupling lets us use the same finite Gram construction for weak
(2y) and strong (sqrt L y) operator bases. -/
open Real Set MeasureTheory Polynomial Filter
open scoped Topology NNReal
noncomputable section
namespace AdS5CFT4.Localization.DefectTopFunctional
open DefectTopMoment DefectTopSaddle

def read(L t:ℝ)(p:ℝ[X]):ℝ:=(∫y:ℝ,p.eval (t*y)*weight L y)/J L 0

theorem read_add (L t:ℝ)(p q:ℝ[X]):read L t (p+q)=read L t p+read L t q:=by
  unfold read
  simp only [eval_add,add_mul]
  rw [integral_add (actual_L1 L (by fun_prop)) (actual_L1 L (by fun_prop)),add_div]
theorem read_smul(L t r:ℝ)(p:ℝ[X]):read L t (r•p)=r*read L t p:=by
  unfold read
  simp only [Polynomial.smul_eq_C_mul,eval_mul,eval_C,mul_assoc,integral_const_mul]
  ring

def E(L t:ℝ):ℝ[X] →ₗ[ℝ]ℝ where
  toFun:=read L t
  map_add':=read_add L t
  map_smul':=fun r p↦read_smul L t r p

@[simp] theorem E_apply(L t:ℝ)(p:ℝ[X]):E L t p=read L t p:=rfl

theorem E_one{L:ℝ}(H:0<L)(t:ℝ):E L t 1=1:=by
  rw [E_apply]
  unfold read
  simp only [eval_one,one_mul]
  have Z:J L 0=∫y:ℝ,weight L y:=by simp [J]
  rw [←Z];exact div_self (Jpos H).ne'

theorem nonzero_eval{t:ℝ}(H:0<t){p:ℝ[X]}(P:p≠0):
    ∃y∈Ioo (-1:ℝ) 1,p.eval (t*y)≠0:=by
  by_contra! N
  have S:Ioo (-t) t ⊆ {x:ℝ|p.IsRoot x}:=by
    intro x X
    have Y:x/t∈Ioo (-1:ℝ) 1:=by
      constructor
      · exact (lt_div_iff₀ H).mpr (by simpa using X.1)
      · exact (div_lt_iff₀ H).mpr (by simpa using X.2)
    have K:=N (x/t) Y
    change p.eval x=0
    convert K using 2 <;>field_simp [H.ne']
  exact P (Polynomial.eq_zero_of_infinite_isRoot p ((Ioo_infinite (by linarith : -t<t)).mono S))

theorem E_positive{L t:ℝ}(H:0<L)(T:0<t){p:ℝ[X]}(P:p≠0):0<E L t (p^2):=by
  rw [E_apply];unfold read
  apply div_pos _ (Jpos H)
  let f:ℝ→ℝ:=fun y↦(p.eval (t*y))^2*weight L y
  have D: (fun y:ℝ↦(p^2).eval (t*y)*weight L y)=f:=by funext y;simp [f]
  rw [D]
  have C:Continuous f:=by unfold f weight;fun_prop
  have I:Integrable f:=actual_L1 L (by fun_prop)
  apply (integral_pos_iff_support_of_nonneg (fun y↦mul_nonneg (sq_nonneg _) (sinh_nonneg_iff.mpr (mul_nonneg H.le (sqrt_nonneg _)))) I).mpr
  obtain ⟨y,Y,V⟩:=nonzero_eval T P
  exact (isOpen_ne_fun C continuous_const).measure_pos (μ:=volume)
    ⟨y,(mul_pos (sq_pos_of_ne_zero V) (DefectTopOPE.weight_pos H Y)).ne'⟩

def gaussian:ℝ[X] →ₗ[ℝ]ℝ where
  toFun:=fun p↦gaussianPoly p 0
  map_add':=fun p q↦gaussianPoly_add p q _
  map_smul':=fun r p↦by
    unfold gaussianPoly
    simp only [Polynomial.smul_eq_C_mul,eval_C,eval_mul,mul_assoc,integral_const_mul,smul_eq_mul,RingHom.id_apply]

theorem gaussian_positive{p:ℝ[X]}(P:p≠0):0<gaussian (p^2):=by
  change 0<gaussianPoly (p^2) 0
  unfold gaussianPoly
  simp only [eval_pow,zero_mul,exp_zero,mul_one]
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num:(1:ℝ≥0)≠0)]
  let f:ℝ→ℝ:=fun y↦ProbabilityTheory.gaussianPDFReal 0 1 y*(p.eval y)^2
  change 0<∫y,f y
  have I:Integrable f:=by
    unfold f ProbabilityTheory.gaussianPDFReal
    simp only [NNReal.coe_one,mul_one,sub_zero,mul_zero,zero_mul,exp_zero]
    have A:=DefectTopSaddle.gaussL1
    -- Polynomial-Gaussian integrability follows by its actual monomial expansion.
    have J:Integrable (fun y:ℝ↦(p^2).eval y*exp (-y^2/2)):=by
      induction p^2 using Polynomial.induction_on' with
      | monomial n c =>
        simpa only [eval_monomial,mul_assoc] using (A n).const_mul c
      | add z q ih jq =>
        simpa only [eval_add,add_mul,Pi.add_def] using ih.add jq
    refine (J.const_mul ((sqrt (2*π))⁻¹)).congr (Eventually.of_forall (fun y↦?_))
    simp only [eval_pow];ring
  have C:Continuous f:=by unfold f ProbabilityTheory.gaussianPDFReal;fun_prop
  have D:∀y:ℝ,0<ProbabilityTheory.gaussianPDFReal 0 1 y:=by
    intro y;unfold ProbabilityTheory.gaussianPDFReal;positivity
  apply (integral_pos_iff_support_of_nonneg (fun y↦mul_nonneg (D y).le (sq_nonneg _)) I).mpr
  obtain ⟨y,Y,V⟩:=nonzero_eval (t:=1) (by norm_num) P
  simp only [one_mul] at V
  exact (isOpen_ne_fun C continuous_const).measure_pos (μ:=volume)
    ⟨y,(mul_pos (D y) (sq_pos_of_ne_zero V)).ne'⟩

theorem strong_functional(p:ℝ[X]):
    Filter.Tendsto (fun L:ℝ↦E L (sqrt L) p) Filter.atTop (𝓝 (gaussian p)):=
  polynomial_limit p

#print axioms E_positive
#print axioms gaussian_positive
#print axioms strong_functional
end AdS5CFT4.Localization.DefectTopFunctional
