import AdS5CFT4.Perturbative.CuspLadderGaussianTrial

/-! Arbitrary positive ladder coupling has strictly negative
variational ground energy, via a real broad Gaussian with measured
kinetic O(a²) and attractive potential at least linear in a.
This checks the physical bound-state threshold without stipulating
existence or completeness of individual normalizable eigenmodes. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open Real Set MeasureTheory Filter
set_option backward.isDefEq.respectTransparency false

def broadConst(φ:ℝ):ℝ:=2*shape φ 1*exp (-1)/sqrt π
def kinConst:ℝ:=gaussMoment/sqrt π

theorem broadConst_pos {φ:ℝ}(P:-1<cos φ):0 < broadConst φ:=by
  unfold broadConst
  positivity [shape_pos P 1,pi_pos]

theorem kinConst_nonneg:0≤ kinConst:=by
  unfold kinConst gaussMoment
  exact div_nonneg (integral_nonneg (fun x=>mul_nonneg (sq_nonneg _) (by unfold gaussDensity;positivity))) (sqrt_nonneg _)

theorem shape_interval_lower {φ x:ℝ}(P:-1<cos φ)(X:|x|≤1):
    shape φ 1≤ shape φ x:=by
  unfold shape kernel
  simp only [sub_zero]
  apply div_le_div_of_nonneg_left one_pos.le
    (mul_pos (by norm_num) (cylinder_den_pos φ x P))
  have H:cosh x≤cosh (1:ℝ):=cosh_le_cosh.mpr (by simpa only [abs_one] using X)
  linarith

theorem gaussian_broad_density {a x:ℝ}(A:0<a)(B:a≤1)(X:|x|≤1):
    exp (-1)≤gaussDensity (a*x):=by
  unfold gaussDensity
  apply exp_le_exp.mpr
  have L:|a*x|≤1:=by rw [abs_mul,abs_of_pos A];nlinarith [mul_le_mul B X (abs_nonneg x) (by norm_num:0≤(1:ℝ))]
  have S:(a*x)^2≤1:=by rw [←sq_abs];exact (pow_le_pow_left₀ (abs_nonneg _) L 2).trans_eq (by norm_num)
  linarith

theorem gaussian_broad_potential {φ:ℝ}(P:-1<cos φ){a:ℝ}(A:0<a)(B:a≤1):
    a*broadConst φ≤ potential φ (gaussianTrial A):=by
  have H:Integrable (fun x:ℝ=>shape φ x*gaussDensity (a*x)):=by
    have J:=actual_potential_L1 P (gaussianTrial A)
    change Integrable (fun x:ℝ=>shape φ x*gauss a x^2) at J
    simpa only [gauss_sq] using J
  have L:(∫x in Icc (-1:ℝ) 1,shape φ 1*exp (-1))≤
      ∫x in Icc (-1:ℝ) 1,shape φ x*gaussDensity (a*x):=by
    apply setIntegral_mono_on (integrable_const _) H.integrableOn measurableSet_Icc
    intro x X
    have V:|x|≤1:=abs_le.mpr X
    exact mul_le_mul (shape_interval_lower P V) (gaussian_broad_density A B V)
      (exp_pos _).le (shape_pos P x).le
  have U:(∫x in Icc (-1:ℝ) 1,shape φ x*gaussDensity (a*x))≤
      ∫x:ℝ,shape φ x*gaussDensity (a*x):=
    setIntegral_le_integral H (ae_of_all _ (fun x=>mul_nonneg (shape_bound P x).1
      (by unfold gaussDensity;positivity)))
  have J:=L.trans U
  rw [integral_const,measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,show (1:ℝ)-(-1)=2 by norm_num,
    ENNReal.toReal_ofReal (by norm_num:0≤(2:ℝ)),smul_eq_mul] at J
  unfold potential trialNorm gaussianTrial broadConst
  rw [gauss_mass A]
  simp_rw [gauss_sq]
  apply (le_div_iff₀ (div_pos (sqrt_pos.mpr pi_pos) A)).2
  convert J using 1
  field_simp [A.ne',(sqrt_pos.mpr pi_pos).ne'] <;>ring

theorem arbitrary_ladder_negative {κ φ:ℝ}(K:0<κ)(P:-1<cos φ):groundEnergy κ φ<0:=by
  let a:=min 1 (κ*broadConst φ/(2*(kinConst+1)))
  have A:0<a:=lt_min (by norm_num)
    (div_pos (mul_pos K (broadConst_pos P)) (by positivity [kinConst_nonneg]))
  have B:a≤1:=min_le_left _ _
  have X:a≤κ*broadConst φ/(2*(kinConst+1)):=min_le_right _ _
  have Z:2*a*(kinConst+1)≤κ*broadConst φ:=by
    have J:0<2*(kinConst+1):=by positivity [kinConst_nonneg]
    have E: a*(2*(kinConst+1))≤κ*broadConst φ:=(le_div_iff₀ J).mp X
    linarith
  have W:a*kinConst<κ*broadConst φ:=by
    nlinarith [mul_nonneg A.le kinConst_nonneg]
  apply (ground_upper K.le P (gaussianTrial A)).trans_lt
  unfold rayleigh
  have Y:=mul_le_mul_of_nonneg_left (gaussian_broad_potential P A B) K.le
  rw [gaussian_kinetic A]
  have C:a^2*gaussMoment/sqrt π=a*(a*kinConst):=by unfold kinConst;ring
  rw [C]
  nlinarith [mul_lt_mul_of_pos_left W A]

#print axioms gaussian_broad_potential
#print axioms arbitrary_ladder_negative
end AdS5CFT4.Perturbative.CuspLadder
