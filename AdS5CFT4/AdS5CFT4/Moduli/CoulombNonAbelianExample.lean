import AdS5CFT4.Moduli.CoulombBlockOperators
import AdS5CFT4.Gauge.RealForm
/-! A deliberately non-stationary constant two-scalar U(2) block
in the original theory, facing a U(1) block. The W ghost/orbital
mass operator is positive, but the actual vector/scalar spin
curvature can reverse an internal Hessian eigenvalue. This is an
off-shell classical illustration, not a dynamical instability of
a commuting vacuum or a claim of a fuzzy-sphere SYM solution. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombBlock.NonAbelian
open Matrix Gauge Complex Finset
open scoped Matrix BigOperators
/-- Genuine constant-field subalgebra of the continuum chart. -/
def constants:Chart ℂ where
  partialD:=fun _=>0
  one':=by simp
  leibniz:=by simp
  commute':=by simp

theorem constant_chart_is_restriction(μ:Space)(z:ℂ):continuum.partialD μ (algebraMap ℂ Smooth z)=
    algebraMap ℂ Smooth (constants.partialD μ z):=by simp [constants,d_constant]

def X(a:ℝ):Colour 2 ℂ:=!![0,-I*(a:ℂ);-I*(a:ℂ),0]
def Y(a:ℝ):Colour 2 ℂ:=!![0,-(a:ℂ);(a:ℂ),0]
def stack(a:ℝ):Bosons 2 ℂ:=fun j=>if j=.inr 0 then X a else if j=.inr 1 then Y a else 0
def single:Bosons 1 ℂ:=fun _=>0

def mode:Label→Rect 2 1 ℂ:=fun j p q=>if p=0 then if j=.inr 0 then 1 else if j=.inr 1 then I else 0 else 0
theorem actual_stack_compact(a:ℝ)(j:Label):(stack a j)ᴴ= -stack a j:=by
  by_cases h:j=.inr 0
  · subst j;ext i k;fin_cases i <;>fin_cases k <;>simp [stack,X,Matrix.conjTranspose_apply]
  · by_cases h':j=.inr 1
    · subst j;ext i k;fin_cases i <;>fin_cases k <;>simp [stack,Y,Matrix.conjTranspose_apply]
    · simp [stack,h,h']
theorem constant_der(p:Rect 2 1 ℂ)(j:Label):rectBaseD constants j p=0:=by cases j <;>ext i k <;>rfl

theorem actual_const_coupled(a:ℝ)(j:Label)(Z:Rect 2 1 ℂ):
    rectCoupled constants (stack a) single j Z=stack a j*Z:=by
  rw [rectCoupled,constant_der,zero_add,rectAdj];simp [single]
theorem constant_curvature(a:ℝ)(i j:Label):tensor constants (stack a) i j=bracket (stack a i) (stack a j):=by
  have d(k:Label)(P:Colour 2 ℂ):slotD constants k P=0:=by cases k <;>ext i j <;>rfl
  simp [tensor,d]
theorem single_curvature(i j:Label):tensor constants single i j=0:=by simp [tensor,single,bracket]

set_option maxHeartbeats 500000 in
/-- Genuine numerical orbital mass squared 2a² on this selected
constant noncommuting block; the spin term is independent. -/
theorem actual_orbital(a:ℝ)(Z:Rect 2 1 ℂ):rectLap constants (stack a) single Z= -(2*(a:ℂ)^2) • Z:=by
  unfold rectLap
  simp_rw [actual_const_coupled]
  ext i j
  fin_cases i <;>fin_cases j <;>
    norm_num [Fintype.sum_sum_type,Fin.sum_univ_succ,stack,X,Y,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul] <;>
    ring_nf <;>norm_num [Complex.I_sq] <;>ring
set_option maxHeartbeats 500000 in
theorem actual_background_gauge_slice(a:ℝ):
    (∑j,rectCoupled constants (stack a) single j (mode j))=0:=by
  simp_rw [actual_const_coupled]
  ext i j
  fin_cases i <;>fin_cases j <;>
    norm_num [Fintype.sum_sum_type,Fin.sum_univ_succ,stack,X,Y,mode,Matrix.mul_apply] <;>ring
set_option maxHeartbeats 500000 in
theorem actual_negative_spin_direction(a:ℝ)(j:Label):
    rectSpinBox constants (stack a) single mode j=(2*(a:ℂ)^2) • mode j:=by
  unfold rectSpinBox
  simp_rw [actual_const_coupled,constant_curvature,single_curvature,rectAdj,Matrix.mul_zero,sub_zero,bracket]
  cases j <;> rename_i j <;>fin_cases j <;>
    ext i k <;>fin_cases i <;>fin_cases k <;>
    norm_num [Fintype.sum_sum_type,Fin.sum_univ_succ,stack,X,Y,mode,Matrix.mul_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,two_smul,Matrix.add_apply] <;>ring_nf <;>norm_num [Complex.I_sq] <;>ring

theorem mode_nonzero:mode (.inr 0) ≠0:=by
  intro h
  have q:=congrArg (fun X:Rect 2 1 ℂ=>X 0 0) h
  norm_num [mode] at q
/-- The transverse negative off-shell direction is not an
infinitesimal block gauge transformation at a≠0. -/
theorem not_pure_gauge {a:ℝ}(an:a≠0):¬∃ω:Rect 2 1 ℂ,∀j,mode j=rectCoupled constants (stack a) single j ω:=by
  rintro ⟨ω,H⟩
  have Z:=actual_background_gauge_slice a
  simp_rw [H] at Z
  change rectLap constants (stack a) single ω=0 at Z
  rw [actual_orbital] at Z
  have nz:-(2*(a:ℂ)^2)≠0:=by exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr an)))
  have h:ω=0:=(smul_eq_zero.mp Z).resolve_left nz
  apply mode_nonzero
  rw [H,h,actual_const_coupled,Matrix.mul_zero]
#print axioms constant_chart_is_restriction
#print axioms actual_stack_compact
#print axioms actual_orbital
#print axioms actual_background_gauge_slice
#print axioms actual_negative_spin_direction
#print axioms not_pure_gauge
end AdS5CFT4.Moduli.CoulombBlock.NonAbelian
