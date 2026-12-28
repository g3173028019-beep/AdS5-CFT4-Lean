import AdS5CFT4.SUSY.SchurS5Slash
import Mathlib.Analysis.Calculus.Deriv.Mul
/-! Round-sphere extrinsic spin trivialization. c_x(v)=γ(x)γ(v) is
the intrinsic skew Clifford action on tangent v; Ω(v)=c_x(v)/2 is the
unit-sphere spin connection correction. The geometry checked uses a
global redundant frame with total norm square 5. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SphereSpin
def c(x v:Vec):Mat6:=slash x*slash v
def Ω(x v:Vec):Mat6:=(1/2:ℂ) • c x v
lemma normal_square(x:Vec)(h:inner x x=1):slash x*slash x=1:=by
 rw [square_symbol,h,one_smul]
lemma tangent_anti(x v:Vec)(h:inner x v=0):slash v*slash x= -(slash x*slash v):=by
 have E:=cliff_symbol x v
 rw [h,mul_zero,zero_smul] at E
 exact eq_neg_of_add_eq_zero_right E
lemma inner_symm(u v:Vec):inner u v=inner v u:=by simp [inner,mul_comm]
theorem intrinsic_square(x v:Vec)(h:inner x x=1)(hv:inner x v=0):
 c x v*c x v= -(inner v v • (1:Mat6)):=by
 unfold c
 calc
  (slash x*slash v)*(slash x*slash v)=slash x*(slash v*slash x)*slash v:=by noncomm_ring
  _=-(slash x*slash x)*(slash v*slash v):=by rw [tangent_anti x v hv];noncomm_ring
  _= -(inner v v • (1:Mat6)):=by rw [normal_square x h,square_symbol];simp
theorem normal_parallel(x v:Vec)(h:inner x x=1)(hv:inner x v=0):
 slash v+Ω x v*slash x-slash x*Ω x v=0:=by
 have A:slash x*slash v*slash x= -slash v:=by
  rw [mul_assoc,tangent_anti x v hv, mul_neg,←mul_assoc,normal_square x h,one_mul]
 have B:slash x*(slash x*slash v)=slash v:=by rw [←mul_assoc,normal_square x h,one_mul]
 unfold Ω c
 rw [smul_mul_assoc,mul_smul_comm,A,B]
 module
lemma slash_real_path(x v:Vec)(t:ℝ):slash (x+(t:ℂ) • v)=slash x+(t:ℂ) • slash v:=by rw [slash_add,slash_smul]
theorem normal_derivative(x v:Vec)(a b:Spin6):
 HasDerivAt (fun t:ℝ=>slash (x+(t:ℂ) • v) a b) (slash v a b) 0:=by
 simp_rw [slash_real_path,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
 simpa using ((Complex.ofRealCLM.hasDerivAt (x:=0)).mul_const (slash v a b)).const_add (slash x a b)
theorem correction_sum(x:Vec)(h:inner x x=1):
 ∑i,c x (tangent x i)*Ω x (tangent x i)=(-5/2:ℂ) • (1:Mat6):=by
 have E (i:Fin 6): c x (tangent x i)*Ω x (tangent x i)=
    (-(1/2:ℂ)*inner (tangent x i) (tangent x i)) • (1:Mat6):=by
  unfold Ω
  rw [mul_smul_comm,intrinsic_square x _ h (by rw [inner_symm];exact tangent_orthogonal x i h)]
  simp [smul_smul,smul_neg]
 simp_rw [E]
 rw [←Finset.sum_smul,←Finset.mul_sum,tangent_trace x h]
 norm_num
#print axioms normal_parallel
#print axioms normal_derivative
#print axioms correction_sum
end AdS5CFT4.SUSY.SphereSpin
