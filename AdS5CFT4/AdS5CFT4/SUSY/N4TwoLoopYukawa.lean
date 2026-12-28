import AdS5CFT4.SUSY.N4TwoLoopYukawaColor
import AdS5CFT4.SUSY.ScalarRotor
/-! Original chiral Yukawa tensor for the six real scalar directions
and four Weyl adjoint fermions. Six actual unit axes of the
previously calibrated reality/Clifford six map into antisymmetric
4×4 chiral matrices. Tensor with the measured antisymmetric colour
generator: the complete Yukawa matrix is symmetric in the two
combined fermion indices, as required by the original Weyl
contraction -1/2 Y^a ψζψ φ_a + h.c. -/
noncomputable section
namespace AdS5CFT4.SUSY.TwoLoop
open Matrix BigOperators AdS5CFT4.SUSY.Scalar
open AdS5CFT4.Perturbative.QuarticAdjoint AdS5CFT4.Perturbative.SudakovColor
open scoped Matrix Kronecker
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]
abbrev SixAxis:=Fin 3⊕Fin 3
def actualAxis:SixAxis→Three
 | .inl i=>fun j=>if j=i then 1 else 0
 | .inr i=>fun j=>if j=i then Complex.I else 0
lemma axis_unit(s:SixAxis):metric (actualAxis s) (actualAxis s)=1:=by
 cases s with
 | inl i=>fin_cases i <;>norm_num [metric,actualAxis,Fin.sum_univ_three]
 | inr i=>fin_cases i <;>norm_num [metric,actualAxis,Fin.sum_univ_three]
def rho(s:SixAxis):FourByFour:=pack (actualAxis s)
theorem rho_unit(s:SixAxis):rho s*(rho s)ᴴ=1:=by
 unfold rho;rw [pack_gram,axis_unit];norm_num
theorem rho_skew(s:SixAxis):(rho s)ᵀ= -rho s:=(pack_reality _).1

def Yukawa(B:TraceBasis N ι)(g:ℝ)(s:SixAxis)(a:ι):Matrix (Fin 4×ι) (Fin 4×ι) ℂ:=
 (g:ℂ) • (rho s ⊗ₖ colorYukawa B a)
theorem actual_Yukawa_symmetric(B:TraceBasis N ι)(g:ℝ)(s:SixAxis)(a:ι):
 (Yukawa B g s a)ᵀ=Yukawa B g s a:=by
 ext ⟨i,b⟩ ⟨j,c⟩
 change (g:ℂ)*(rho s j i*colorYukawa B a c b)=(g:ℂ)*(rho s i j*colorYukawa B a b c)
 have R:=congrArg (fun M:FourByFour=>M i j) (rho_skew s)
 have C:=congrArg (fun M:Matrix ι ι ℂ=>M b c) (colorYukawa_skew B a)
 change rho s j i= -(rho s i j) at R
 change colorYukawa B a c b= -(colorYukawa B a b c) at C
 rw [R,C,neg_mul_neg]

theorem actual_Yukawa_single_trace(h:0<N)(B:TraceBasis N ι)(herm:∀a,(B.T a)ᴴ=B.T a)
 (g:ℝ)(s:SixAxis)(a:ι):
 Matrix.trace (Yukawa B g s a*(Yukawa B g s a)ᴴ)=4*(g:ℂ)^2*(N:ℂ):=by
 unfold Yukawa
 rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_kronecker,Matrix.smul_mul,Matrix.mul_smul,
     ←Matrix.mul_kronecker_mul,rho_unit,colorYukawa_hermitian B herm,Matrix.trace_smul,Matrix.trace_smul,
     Matrix.trace_kronecker,colorYukawa_trace_sq h B]
 simp [Matrix.trace_one,smul_eq_mul,Complex.star_def]
 ring

def C2F(B:TraceBasis N ι):Matrix (Fin 4×ι) (Fin 4×ι) ℂ:=(N:ℂ) • 1
def Y4(B:TraceBasis N ι)(g:ℝ):ℂ:=
 (∑s:SixAxis,∑a:ι,(C2F B*Yukawa B g s a*(Yukawa B g s a)ᴴ).trace)/(Fintype.card ι:ℂ)
theorem actual_N4_Y4(h:1<N)(B:TraceBasis N ι)(herm:∀a,(B.T a)ᴴ=B.T a)(g:ℝ):
 Y4 B g=24*(g:ℂ)^2*(N:ℂ)^2:=by
 unfold Y4 C2F
 simp_rw [Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,actual_Yukawa_single_trace (by omega : 0<N) B herm]
 simp only [smul_eq_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_sum,Fintype.card_fin]
 have K:=actual_basis_card (by omega : 0<N) B
 have ne:(Fintype.card ι:ℂ)≠0:=by
  rw [K]
  have E:(1:ℝ)<N:=by exact_mod_cast h
  have H:((N:ℝ)^2-1)≠0:=by nlinarith
  exact_mod_cast H
 field_simp [ne]
 <;>ring
#print axioms rho_unit
#print axioms actual_Yukawa_symmetric
#print axioms actual_Yukawa_single_trace
#print axioms actual_N4_Y4
end AdS5CFT4.SUSY.TwoLoop
