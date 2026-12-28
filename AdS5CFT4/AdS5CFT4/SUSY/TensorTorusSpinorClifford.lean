import AdS5CFT4.SUSY.Lorentz
import Mathlib.LinearAlgebra.Matrix.Block
/-! Actual six-dimensional chiral spinor Clifford realization
in (-+++++) signature adapted to reduction into a 4d Pauli
block and two real spatial torus momenta. Source Cheung--
O'Connell arXiv:0902.0981 Appendix A, arXiv:1010.0494 §II;
we choose a Weyl basis reordering and explicitly verify the
skew bispinor Pfaffian and physical Clifford sign. No
extra spacetime direction in the original four-dimensional
momentum; these are the genuine two compact directions of
the independent free six-dimensional construction. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.TensorSpin
open AdS5CFT4.SUSY
abbrev M4:=Matrix (Fin 4) (Fin 4) ℂ
abbrev M8:=Matrix (Fin 4⊕Fin 4) (Fin 4⊕Fin 4) ℂ
def skew(a b c d e f:ℂ):M4:=
 !![0,a,b,c;-a,0,d,e;-b,-d,0,f;-c,-e,-f,0]
def pf(Z:M4):ℂ:=Z 0 1*Z 2 3-Z 0 2*Z 1 3+Z 0 3*Z 1 2
def dual(Z:M4):M4:=skew (Z 2 3) (-Z 1 3) (Z 1 2) (Z 0 3) (-Z 0 2) (Z 0 1)
theorem actual_skew_pf(a b c d e f:ℂ):pf (skew a b c d e f)=a*f-b*e+c*d:=by
 simp [pf,skew]
theorem actual_skew_dual(a b c d e f:ℂ):
 skew a b c d e f*dual (skew a b c d e f)= -(a*f-b*e+c*d) • (1:M4):=by
 ext i j
 fin_cases i <;>fin_cases j <;>simp [skew,dual,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;>ring
theorem actual_dual_skew(a b c d e f:ℂ):
 dual (skew a b c d e f)*skew a b c d e f= -(a*f-b*e+c*d) • (1:M4):=by
 ext i j
 fin_cases i <;>fin_cases j <;>simp [skew,dual,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;>ring
structure Momentum6 where
 p:FourMomentum
 u:ℝ
 v:ℝ
def eta(p:Momentum6):ℂ:=(p.u:ℂ)+Complex.I*(p.v:ℂ)
def etaBar(p:Momentum6):ℂ:=(p.u:ℂ)-Complex.I*(p.v:ℂ)
def z6(p:Momentum6):M4:=skew (eta p) (pauli p.p 0 0) (pauli p.p 0 1)
 (pauli p.p 1 0) (pauli p.p 1 1) (etaBar p)
def sq6(p:Momentum6):ℝ:=p.p.square+p.u^2+p.v^2
theorem actual_pf6(p:Momentum6):pf (z6 p)=(sq6 p:ℂ):=by
 rw [z6,actual_skew_pf]
 have H:=pauli_det p.p
 rw [Matrix.det_fin_two] at H
 unfold sq6 eta etaBar
 push_cast
 have E:((p.u:ℂ)+Complex.I*(p.v:ℂ))*((p.u:ℂ)-Complex.I*(p.v:ℂ))=(p.u:ℂ)^2+(p.v:ℂ)^2:=by
  ring_nf;rw [Complex.I_sq];ring
 rw [E]
 have HH : -(pauli p.p 0 0 * pauli p.p 1 1 - pauli p.p 0 1 * pauli p.p 1 0) = (p.p.square:ℂ) := by rw [H,neg_neg]
 rw [←HH];ring
theorem actual_zdual(p:Momentum6):z6 p*dual (z6 p)= -(sq6 p:ℂ) • (1:M4):=by
 rw [z6,actual_skew_dual,←actual_skew_pf,←z6,actual_pf6]
theorem actual_dualz(p:Momentum6):dual (z6 p)*z6 p= -(sq6 p:ℂ) • (1:M4):=by
 rw [z6,actual_dual_skew,←actual_skew_pf,←z6,actual_pf6]
def gamma6(p:Momentum6):M8:=Matrix.fromBlocks 0 (z6 p) (-dual (z6 p)) 0
theorem actual_gamma_square(p:Momentum6):gamma6 p*gamma6 p=(sq6 p:ℂ) • (1:M8):=by
 unfold gamma6
 rw [Matrix.fromBlocks_multiply]
 simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,mul_neg,neg_mul,actual_zdual,actual_dualz,neg_smul,neg_neg,←Matrix.fromBlocks_one,
  Matrix.fromBlocks_smul,smul_zero,neg_zero,add_zero]
theorem actual_six_null_kk(p:Momentum6)(h:sq6 p=0):
 p.p.square= -(p.u^2+p.v^2):=by unfold sq6 at h;linarith
#print axioms actual_pf6
#print axioms actual_zdual
#print axioms actual_gamma_square
#print axioms actual_six_null_kk
end AdS5CFT4.SUSY.TensorSpin
