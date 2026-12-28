import AdS5CFT4.Perturbative.CuspLadderWeakExp

/-! An actual smooth exponential trial on every positive weak scale,
not the nondifferentiable formal |x| exponential. The physical
kinetic density after scaling is computed before taking the limit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open Real Filter Set MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def softExp(a x:ℝ):ℝ:=exp (-a*sqrt (1+x^2))
def softExpV(a x:ℝ):ℝ:=(-a*x/sqrt (1+x^2))*softExp a x
def softScaled(a y:ℝ):ℝ:=exp (-2*sqrt (a^2+y^2))
def softGradScaled(a y:ℝ):ℝ:=(y^2/(a^2+y^2))*softScaled a y
def softMass(a:ℝ):ℝ:=∫y:ℝ,softScaled a y
def softGradMass(a:ℝ):ℝ:=∫y:ℝ,softGradScaled a y
def softPotMass(φ a:ℝ):ℝ:=∫x:ℝ,shape φ x*(softExp a x)^2

theorem softExp_jet(a x:ℝ):HasDerivAt (softExp a) (softExpV a x) x:=by
  have S:0<1+x^2:=by positivity
  unfold softExp softExpV
  have D:=((((hasDerivAt_id x).pow 2).const_add 1).sqrt S.ne').const_mul (-a)
  apply D.exp.congr_deriv
  simp only [id_eq,Pi.pow_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one,softExp]
  field_simp [(sqrt_pos.2 S).ne'] <;>ring

theorem soft_scale_root{a:ℝ}(A:0<a)(x:ℝ):
    sqrt (a^2+(a*x)^2)=a*sqrt (1+x^2):=by
  rw [show a^2+(a*x)^2=a^2*(1+x^2) by ring,sqrt_mul (sq_nonneg a),sqrt_sq A.le]

theorem softExp_sq{a:ℝ}(A:0<a)(x:ℝ):
    (softExp a x)^2=softScaled a (a*x):=by
  unfold softExp softScaled
  rw [pow_two,←exp_add,soft_scale_root A]
  congr 1;ring

theorem softExpV_sq{a:ℝ}(A:0<a)(x:ℝ):
    (softExpV a x)^2=a^2*softGradScaled a (a*x):=by
  have S:0<1+x^2:=by positivity
  unfold softExpV softGradScaled
  rw [mul_pow,softExp_sq A,div_pow,sq_sqrt S.le]
  field_simp [A.ne',S.ne',show a^2+(a*x)^2≠0 by positivity] <;>ring

theorem softScaled_bounds(a y:ℝ):0≤ softScaled a y ∧ softScaled a y≤exp (-2*|y|):=by
  have H:|y|≤ sqrt (a^2+y^2):=by
    apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
    rw [sq_abs,sq_sqrt (by positivity)]
    nlinarith [sq_nonneg a]
  unfold softScaled
  exact ⟨by positivity,exp_le_exp.mpr (by linarith)⟩

theorem softGrad_bounds(a y:ℝ):0≤ softGradScaled a y ∧ softGradScaled a y≤exp (-2*|y|):=by
  have H:0≤y^2/(a^2+y^2) ∧ y^2/(a^2+y^2)≤1:=by
    constructor
    · positivity
    · by_cases E:a^2+y^2=0
      · simp [E]
      · exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm E))).mpr (by nlinarith [sq_nonneg a])
  unfold softGradScaled
  exact ⟨mul_nonneg H.1 (softScaled_bounds a y).1,
    (mul_le_of_le_one_left (softScaled_bounds a y).1 H.2).trans (softScaled_bounds a y).2⟩

theorem softScaled_cont (a:ℝ):Continuous (softScaled a):=by unfold softScaled;fun_prop

theorem softMass_L1(a:ℝ):Integrable (softScaled a):=by
  apply ((exp_abs_L1_mass (a:=2) (by norm_num)).1).mono' (softScaled_cont a).aestronglyMeasurable
  exact ae_of_all _ (fun y=>by rw [Real.norm_of_nonneg (softScaled_bounds a y).1];exact (softScaled_bounds a y).2)

theorem softGrad_L1(a:ℝ):Integrable (softGradScaled a):=by
  have M:Measurable (softGradScaled a):=by unfold softGradScaled softScaled;fun_prop
  apply ((exp_abs_L1_mass (a:=2) (by norm_num)).1).mono' M.aestronglyMeasurable
  exact ae_of_all _ (fun y=>by rw [Real.norm_of_nonneg (softGrad_bounds a y).1];exact (softGrad_bounds a y).2)

theorem softMass_pos(a:ℝ):0<softMass a:=by
  unfold softMass
  apply (integral_pos_iff_support_of_nonneg (fun y=>(softScaled_bounds a y).1) (softMass_L1 a)).mpr
  have E:Function.support (softScaled a)=univ:=by ext y;simp [softScaled,exp_ne_zero]
  rw [E];simp

theorem softExp_mass{a:ℝ}(A:0<a):(∫x:ℝ,(softExp a x)^2)=softMass a/a:=by
  simp_rw [softExp_sq A]
  rw [Measure.integral_comp_mul_left (softScaled a) a,abs_of_pos (inv_pos.mpr A),smul_eq_mul]
  unfold softMass;ring

theorem softExpV_mass{a:ℝ}(A:0<a):(∫x:ℝ,(softExpV a x)^2)=a*softGradMass a:=by
  simp_rw [softExpV_sq A]
  rw [integral_const_mul,Measure.integral_comp_mul_left (softGradScaled a) a,
    abs_of_pos (inv_pos.mpr A),smul_eq_mul]
  unfold softGradMass;field_simp [A.ne'] <;> ring

def softTrial{a:ℝ}(A:0<a):Trial where
  f:=softExp a
  v:=softExpV a
  jet:=softExp_jet a
  norm_L1:=by
    simp_rw [softExp_sq A]
    exact (softMass_L1 a).comp_mul_left' A.ne'
  kinetic_L1:=by
    simp_rw [softExpV_sq A]
    exact ((softGrad_L1 a).comp_mul_left' A.ne').const_mul _
  norm_pos:=by rw [softExp_mass A];exact div_pos (softMass_pos a) A

theorem softTrial_rayleigh{κ φ a:ℝ}(A:0<a):
    rayleigh κ φ (softTrial A)=a^2*softGradMass a/softMass a-κ*a*softPotMass φ a/softMass a:=by
  unfold rayleigh kinetic potential trialNorm
  change (∫x:ℝ,(softExpV a x)^2)/(∫x:ℝ,(softExp a x)^2)-
    κ*(softPotMass φ a/(∫x:ℝ,(softExp a x)^2))=_
  rw [softExp_mass A,softExpV_mass A]
  field_simp [A.ne',(softMass_pos a).ne'] <;> ring

#print axioms softExp_jet
#print axioms softTrial_rayleigh
end AdS5CFT4.Perturbative.CuspLadder
