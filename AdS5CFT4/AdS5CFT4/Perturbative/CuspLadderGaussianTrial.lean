import AdS5CFT4.Perturbative.CuspLadderVariational

/-! Literal differentiable Gaussian variational trial at every
positive localization scale, with exact derivative and true
Lebesgue scaling of its normalization and potential expectation.
The trial is not identified with the actual ground eigenfunction. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open Real Set MeasureTheory Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def gauss(a x:ℝ):ℝ:=exp (-(a*x)^2/2)
def gaussV(a x:ℝ):ℝ:=-a^2*x*gauss a x
def gaussDensity(x:ℝ):ℝ:=exp (-x^2)
def gaussMoment:ℝ:=∫x:ℝ,x^2*gaussDensity x

theorem gauss_jet(a x:ℝ):HasDerivAt (gauss a) (gaussV a x) x:=by
  unfold gaussV gauss
  apply ((((hasDerivAt_id x).const_mul a).pow 2).neg.div_const 2).exp.congr_deriv
  simp
  ring

theorem gauss_sq(a x:ℝ):(gauss a x)^2=gaussDensity (a*x):=by
  unfold gauss gaussDensity
  rw [pow_two,←exp_add]
  congr 1
  ring

theorem gauss_vsq(a x:ℝ):(gaussV a x)^2=a^2*((a*x)^2*gaussDensity (a*x)):=by
  unfold gaussV
  rw [mul_pow,gauss_sq]
  ring

theorem gaussDensity_L1:Integrable gaussDensity:=by
  change Integrable (fun x:ℝ=>exp (-x^2))
  simpa using integrable_exp_neg_mul_sq (by norm_num:0<(1:ℝ))

theorem gaussMoment_L1:Integrable (fun x:ℝ=>x^2*gaussDensity x):=by
  have E:=integrable_rpow_mul_exp_neg_mul_sq (b:=1) (s:=2) (by norm_num) (by norm_num)
  simpa [gaussDensity,Real.rpow_two] using E

theorem gaussDensity_mass:(∫x:ℝ,gaussDensity x)=sqrt π:=by
  simpa [gaussDensity] using integral_gaussian 1

theorem gauss_mass {a:ℝ}(A:0<a):(∫x:ℝ,gauss a x^2)=sqrt π/a:=by
  simp_rw [gauss_sq]
  rw [Measure.integral_comp_mul_left gaussDensity a,abs_of_pos (inv_pos.mpr A),gaussDensity_mass,smul_eq_mul]
  ring

theorem gauss_vmass {a:ℝ}(A:0<a):(∫x:ℝ,gaussV a x^2)=a*gaussMoment:=by
  simp_rw [gauss_vsq]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun y:ℝ=>y^2*gaussDensity y) a,
    abs_of_pos (inv_pos.mpr A),smul_eq_mul]
  unfold gaussMoment
  field_simp [A.ne'] <;>ring

def gaussianTrial {a:ℝ}(A:0<a):Trial where
  f:=gauss a
  v:=gaussV a
  jet:=gauss_jet a
  norm_L1:=by
    simp_rw [gauss_sq]
    exact (integrable_comp_mul_left_iff gaussDensity A.ne').mpr gaussDensity_L1
  kinetic_L1:=by
    simp_rw [gauss_vsq]
    exact ((integrable_comp_mul_left_iff (fun y:ℝ=>y^2*gaussDensity y) A.ne').mpr gaussMoment_L1).const_mul _
  norm_pos:=by rw [gauss_mass A];positivity [pi_pos]

theorem gaussian_kinetic {a:ℝ}(A:0<a):kinetic (gaussianTrial A)=a^2*gaussMoment/sqrt π:=by
  unfold kinetic trialNorm gaussianTrial
  rw [gauss_mass A,gauss_vmass A]
  field_simp [A.ne',(sqrt_pos.mpr pi_pos).ne'] <;>ring

def localPotential(φ r:ℝ):ℝ:=(∫x:ℝ,shape φ (r*x)*gaussDensity x)/sqrt π
theorem gaussian_potential {a:ℝ}(A:0<a)(φ:ℝ):potential φ (gaussianTrial A)=localPotential φ a⁻¹:=by
  unfold potential trialNorm gaussianTrial localPotential
  rw [gauss_mass A]
  simp_rw [gauss_sq]
  let h:ℝ→ℝ:=fun y=>shape φ (a⁻¹*y)*gaussDensity y
  have E:(fun x:ℝ=>shape φ x*gaussDensity (a*x))=fun x=>h (a*x):=by
    funext x
    unfold h
    rw [←mul_assoc,inv_mul_cancel₀ A.ne',one_mul]
  rw [E,Measure.integral_comp_mul_left h a,abs_of_pos (inv_pos.mpr A),smul_eq_mul]
  unfold h
  field_simp [A.ne',(sqrt_pos.mpr pi_pos).ne'] <;>ring

theorem localPotential_cont {φ:ℝ}(P:-1<cos φ):Continuous (localPotential φ):=by
  unfold localPotential
  apply Continuous.div_const
  apply continuous_of_dominated (bound:=fun x:ℝ=>peak φ*gaussDensity x)
  · intro r
    exact (((shape_cont P).comp (continuous_const.mul continuous_id)).mul
      (show Continuous gaussDensity by unfold gaussDensity;fun_prop)).aestronglyMeasurable
  · intro r
    apply ae_of_all
    intro x
    have N:0≤gaussDensity x:=by unfold gaussDensity;positivity
    rw [Real.norm_of_nonneg (mul_nonneg (shape_bound P _).1 N)]
    exact mul_le_mul_of_nonneg_right (shape_bound P _).2 N
  · exact gaussDensity_L1.const_mul _
  · apply ae_of_all
    intro x
    exact ((shape_cont P).comp (continuous_id.mul continuous_const)).mul continuous_const

theorem localPotential_zero(φ:ℝ):localPotential φ 0=peak φ:=by
  unfold localPotential
  simp only [zero_mul,shape_zero]
  rw [integral_const_mul,gaussDensity_mass]
  exact mul_div_cancel_right₀ _ (sqrt_pos.mpr pi_pos).ne'

#print axioms gaussian_kinetic
#print axioms gaussian_potential
#print axioms localPotential_cont
end AdS5CFT4.Perturbative.CuspLadder
