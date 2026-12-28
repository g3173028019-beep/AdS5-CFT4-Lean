import AdS5CFT4.Gauge.SO6MatrixFields
/-! Actual SO(6) off-diagonal vector root between two different R planes
of the equal-three-charge Cartan direction. The real skew two-quadrature
root is distinct from the symmetric traceless 20′ scalar. It anticommutes
with the original three-plane complex structure, with charge exactly 2.
All source norms and contractions use the original six-dimensional trace. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNOffCartan
open Matrix
open scoped BigOperators
open AdS5CFT4.Gauge.SO6 (Mat bracket)
def J:Mat:=!![0,1,0,0,0,0; -1,0,0,0,0,0; 0,0,0,1,0,0; 0,0,-1,0,0,0; 0,0,0,0,0,1; 0,0,0,0,-1,0]
def mode(s t:ℝ):Mat:=!![0,0,s,-t,0,0; 0,0,-t,-s,0,0; -s,t,0,0,0,0; t,s,0,0,0,0; 0,0,0,0,0,0; 0,0,0,0,0,0]
theorem mode_zero:mode 0 0=0:=by ext i j;fin_cases i <;> fin_cases j <;> simp [mode]
theorem mode_skew(s t:ℝ):(mode s t)ᵀ= -mode s t:=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [mode,Matrix.transpose_apply]
theorem mode_smul(c s t:ℝ):c•mode s t=mode (c*s) (c*t):=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [mode,Matrix.smul_apply] <;>ring
theorem mode_neg(s t:ℝ): -mode s t=mode (-s) (-t):=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [mode,Matrix.neg_apply]
theorem J_skew:Jᵀ= -J:=by ext i j;fin_cases i <;>fin_cases j <;>norm_num [J,Matrix.transpose_apply]
theorem J_sq:J*J= -1:=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [J,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
theorem actual_root_anti(s t:ℝ):J*mode s t+mode s t*J=0:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [J,mode,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring
theorem actual_root_charge(s t:ℝ):bracket J (mode s t)=mode (-2*t) (2*s):=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [bracket,J,mode,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring
theorem mode_trace_pair(s t x y:ℝ):
    (mode s t*mode x y).trace= -4*(s*x+t*y):=by
  norm_num [mode,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ] <;>ring
theorem J_trace_root(s t:ℝ):(J*mode s t).trace=0:=by
  norm_num [J,mode,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ]
theorem actual_root_kinetic(s t:ℝ):
    AdS5CFT4.Gauge.SO6.gaugeDensity (1:Mat) (mode s t)= -(s^2+t^2)/2:=by
  unfold AdS5CFT4.Gauge.SO6.gaugeDensity AdS5CFT4.Gauge.SO6.quadratic
  rw [inv_one,one_mul,mul_one,mode_trace_pair]
  ring

/-- If an arbitrary linearized curvature is in this root plane, the
first variation of the original gauge stress has zero inner trace and
the scalar matrix source has no anticommutator with the electric
Cartan background. These are actual full finite matrix statements. -/
theorem offroot_background_decoupling(b s t:ℝ):
    ((b•J)*mode s t).trace=0∧(b•J)*mode s t+mode s t*(b•J)=0:=by
  constructor
  · rw [Matrix.smul_mul,Matrix.trace_smul,J_trace_root,smul_zero]
  · rw [Matrix.smul_mul,Matrix.mul_smul,←smul_add,actual_root_anti,smul_zero]
#print axioms actual_root_charge
#print axioms actual_root_kinetic
#print axioms offroot_background_decoupling
end AdS5CFT4.Gauge.RNOffCartan
