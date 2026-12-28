import AdS5CFT4.Localization.DefectResponse
import AdS5CFT4.Localization.InstantonRadial
/-! # The minimal magnetic circular line, directly on the rank-one Cartan
Use the localized round-sphere boundary conditions with a minuscule
coweight (+1/2,-1/2), not the dual Wilson formula as a definition.
At zero mass the singular Cartan root shifts by i/2. Its product with
the conjugate root is 4a²+1/4, not the vacuum 4a². The constant Weyl
orbit multiplicity cancels against normalized trace/orbit conventions.
The independent electric observable is the trace-free Gaussian Mehta
insertion. For genuine lines the magnetic global form is not SU(2). -/
open Real MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace AdS5CFT4.Localization.MagneticCircle

def shiftedRoot (a : ℝ) := (2*(a:ℂ)+Complex.I/2)
theorem magnetic_weight (a : ℝ) : Complex.normSq (shiftedRoot a)=4*a^2+1/4 := by
  simp [Complex.normSq_apply,shiftedRoot,Complex.div_ofNat_re,Complex.div_ofNat_im];ring

def classical (χ y a : ℝ) := exp (π*(χ^2+y^2)/(4*y)-4*π*y*(a+χ/(4*y))^2)
def vacuum (y : ℝ) := ∫a : ℝ,exp (-(4*π*y)*a^2)*(4*a^2)
def magnetic (χ y : ℝ) := (∫a : ℝ,classical χ y a*Complex.normSq (shiftedRoot a))/vacuum y
def u (χ y : ℝ) := π*(χ^2+y^2)/y
def v (y : ℝ) : ℝ≥0 := ⟨1/(8*π*|y|),by positivity⟩

theorem gaussian {y : ℝ} (hy : 0<y) (h : ℝ) (f : ℝ→ℝ) :
    (∫a:ℝ,exp (-(4*π*y)*(a+h)^2)*f a)=
      sqrt (2*π*(v y:ℝ))*∫a:ℝ,f a ∂gaussianReal (-h) (v y) := by
  have V : (v y:ℝ)=1/(8*π*y) := by change 1/(8*π*|y|)=_;rw [abs_of_pos hy]
  have vp : 0<(v y:ℝ) := by rw [V];positivity
  have p := sqrt_pos.2 (mul_pos (mul_pos (by norm_num : 0<(2:ℝ)) pi_pos) vp)
  rw [integral_gaussianReal_eq_integral_smul (NNReal.coe_ne_zero.mp vp.ne'),←integral_const_mul]
  apply integral_congr_ae;filter_upwards with a
  simp only [gaussianPDFReal,smul_eq_mul,sub_neg_eq_add]
  rw [show -((a+h)^2)/(2*(v y:ℝ))= -(4*π*y)*(a+h)^2 by rw [V];field_simp [pi_ne_zero,hy.ne'] <;>ring]
  field_simp [p.ne']

theorem gaussian_moment (μ : ℝ) (w : ℝ≥0) : (∫a:ℝ,a^2 ∂gaussianReal μ w)=(w:ℝ)+μ^2 := by
  have P := variance_eq_sub (memLp_id_gaussianReal' (μ:=μ) (v:=w) 2 (by norm_num))
  change variance (fun a : ℝ ↦a) (gaussianReal μ w)=(∫a:ℝ,a^2 ∂gaussianReal μ w)-(∫a:ℝ,a ∂gaussianReal μ w)^2 at P
  rw [variance_fun_id_gaussianReal,integral_id_gaussianReal] at P;linarith

theorem vacuum_value {y : ℝ} (hy : 0<y) : vacuum y=sqrt (2*π*(v y:ℝ))*(4*(v y:ℝ)) := by
  unfold vacuum
  have H := gaussian hy 0 (fun a : ℝ ↦4*a^2)
  simp only [add_zero,neg_zero] at H;rw [H,integral_const_mul,gaussian_moment];ring

/-- Both the classical shift and the north/south root shift are necessary
for the θ-dependent polynomial multiplying the semiclassical saddle. -/
theorem exact {y : ℝ} (hy : 0<y) (χ : ℝ) : magnetic χ y=exp (u χ y/4)*(1+u χ y/2) := by
  let h := χ/(4*y)
  have V : (v y:ℝ)=1/(8*π*y) := by change 1/(8*π*|y|)=_;rw [abs_of_pos hy]
  have vp : 0<(v y:ℝ) := by rw [V];positivity
  have sp := sqrt_pos.2 (mul_pos (mul_pos (by norm_num : 0<(2:ℝ)) pi_pos) vp)
  have E (a : ℝ) : classical χ y a*Complex.normSq (shiftedRoot a)=
      exp (u χ y/4)*(exp (-(4*π*y)*(a+h)^2)*(4*a^2+1/4)) := by
    rw [magnetic_weight,classical];unfold u h;rw [sub_eq_add_neg,exp_add]
    rw [show π*(χ^2+y^2)/(4*y)=π*(χ^2+y^2)/y/4 by ring,neg_mul];ring
  have I : Integrable (fun a : ℝ ↦4*a^2) (gaussianReal (-h) (v y)) :=
    ((memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq).const_mul _
  rw [magnetic,vacuum_value hy];simp_rw [E];rw [integral_const_mul,gaussian hy h,integral_add I (integrable_const _),
    integral_const_mul,gaussian_moment,integral_const];simp only [probReal_univ,one_smul]
  have cancel (a b c d : ℝ) (hc : c≠0) (hd : d≠0) : a*(c*b)/(c*d)=a*(b/d) := by field_simp
  rw [cancel _ _ _ _ sp.ne' (by positivity)];apply congrArg (fun z : ℝ ↦exp (u χ y/4)*z)
  rw [V];unfold u h;field_simp [pi_ne_zero,hy.ne'] <;>ring

theorem su2_electric {z : ℝ} (hz : 0≤z) :
    circleSU 2 (8*z)=exp (z/4)*(1+z/2) := by
  rw [circleSU_eq (by decide) _ (by positivity)]
  have R : 8*z/(4*(2:ℝ))=z := by ring
  simp only [Nat.cast_ofNat,R,sourceLoop]
  have A : associatedAtNeg 2 z=2+z := by norm_num [associatedAtNeg,Finset.sum_range_succ]
  rw [A];rw [show exp (-z/(2*2))*(exp (z/2)*(2+z)/2)=exp (-z/(2*2)+z/2)*((2+z)/2) by rw [exp_add];ring,
    show -z/(2*2)+z/2=z/4 by ring];ring

#print axioms exact
#print axioms su2_electric
end AdS5CFT4.Localization.MagneticCircle
