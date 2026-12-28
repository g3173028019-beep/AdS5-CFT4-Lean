import AdS5CFT4.SUSY.N4YukawaFlowClifford
import AdS5CFT4.SUSY.N4YukawaFlowColor
/-! Actual matrix Y2(F), Y2†(F) and scalar mixing Gram
for every genuine colour and R-scalar label. The latter is
shown diagonal by the trace and Clifford identities, not
assumed from identical particle representations. -/
noncomputable section
namespace AdS5CFT4.SUSY.TwoLoop
open Matrix BigOperators
open AdS5CFT4.Perturbative.QuarticAdjoint
open scoped Matrix Kronecker
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

abbrev YMat(ι:Type*):=Matrix (Fin 4×ι) (Fin 4×ι) ℂ
lemma Ydagger(B:TraceBasis N ι)(herm:∀a,(B.T a)ᴴ=B.T a)(g:ℝ)(s:SixAxis)(a:ι):
 (Yukawa B g s a)ᴴ=(g:ℂ) • ((rho s)ᴴ ⊗ₖ colorYukawa B a):=by
 unfold Yukawa
 rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_kronecker,colorYukawa_hermitian B herm]
 simp [Complex.star_def]
lemma Yright_single(B:TraceBasis N ι)(herm:∀a,(B.T a)ᴴ=B.T a)(g:ℝ)(s:SixAxis)(a:ι):
 Yukawa B g s a*(Yukawa B g s a)ᴴ=(g:ℂ)^2 • (fermionGaugeGen B a*fermionGaugeGen B a):=by
 rw [Ydagger B herm]
 unfold Yukawa fermionGaugeGen
 rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←Matrix.mul_kronecker_mul,rho_unit,
   ←Matrix.mul_kronecker_mul,Matrix.one_mul,pow_two]
lemma Yleft_single(B:TraceBasis N ι)(herm:∀a,(B.T a)ᴴ=B.T a)(g:ℝ)(s:SixAxis)(a:ι):
 (Yukawa B g s a)ᴴ*Yukawa B g s a=(g:ℂ)^2 • (fermionGaugeGen B a*fermionGaugeGen B a):=by
 rw [Ydagger B herm]
 unfold Yukawa fermionGaugeGen
 rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←Matrix.mul_kronecker_mul,rho_unit_reverse,
   ←Matrix.mul_kronecker_mul,Matrix.one_mul,pow_two]
def Y2R(B:TraceBasis N ι)(g:ℝ):YMat ι:=∑s:SixAxis,∑a:ι,Yukawa B g s a*(Yukawa B g s a)ᴴ
def Y2L(B:TraceBasis N ι)(g:ℝ):YMat ι:=∑s:SixAxis,∑a:ι,(Yukawa B g s a)ᴴ*Yukawa B g s a
lemma sum_fermion_casimir(h:0<N)(B:TraceBasis N ι)(g:ℝ):
 (∑s:SixAxis,∑a:ι,(g:ℂ)^2 • (fermionGaugeGen B a*fermionGaugeGen B a))=
 (6*(g:ℂ)^2*(N:ℂ)) • (1:YMat ι):=by
 simp only [←Finset.smul_sum,actual_fermion_C2F h B,C2F,smul_smul]
 rw [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_fin]
 module
theorem actual_Y2R(h:0<N)(B:TraceBasis N ι)(herm:∀a,(B.T a)ᴴ=B.T a)(g:ℝ):
 Y2R B g=(6*(g:ℂ)^2*(N:ℂ)) • (1:YMat ι):=by
 unfold Y2R
 simp only [Yright_single B herm]
 exact sum_fermion_casimir h B g
theorem actual_Y2L(h:0<N)(B:TraceBasis N ι)(herm:∀a,(B.T a)ᴴ=B.T a)(g:ℝ):
 Y2L B g=(6*(g:ℂ)^2*(N:ℂ)) • (1:YMat ι):=by
 unfold Y2L
 simp only [Yleft_single B herm]
 exact sum_fermion_casimir h B g

def Y2S(B:TraceBasis N ι)(g:ℝ)(s t:SixAxis)(a b:ι):ℂ:=
 ((Yukawa B g s a*(Yukawa B g t b)ᴴ).trace+
  (Yukawa B g t b*(Yukawa B g s a)ᴴ).trace)/2
lemma Y2_pair_trace(h:0<N)(B:TraceBasis N ι)(herm:∀a,(B.T a)ᴴ=B.T a)
 (g:ℝ)(s t:SixAxis)(a b:ι):
 (Yukawa B g s a*(Yukawa B g t b)ᴴ).trace=
 (g:ℂ)^2*(rho s*(rho t)ᴴ).trace*(if a=b then (N:ℂ) else 0):=by
 rw [Ydagger B herm]
 unfold Yukawa
 rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←Matrix.mul_kronecker_mul,
   Matrix.trace_smul,Matrix.trace_kronecker,color_gram h B,pow_two]
 simp [smul_eq_mul,mul_assoc]
theorem actual_Y2S(h:0<N)(B:TraceBasis N ι)(herm:∀a,(B.T a)ᴴ=B.T a)
 (g:ℝ)(s t:SixAxis)(a b:ι):
 Y2S B g s t a b=if s=t∧a=b then 4*(g:ℂ)^2*(N:ℂ) else 0:=by
 unfold Y2S
 rw [Y2_pair_trace h B herm,Y2_pair_trace h B herm]
 by_cases H:a=b
 · subst b
   simp only [if_true,and_true]
   calc
    _=((g:ℂ)^2*(N:ℂ)/2)*((rho s*(rho t)ᴴ).trace+(rho t*(rho s)ᴴ).trace):=by ring
    _=_:=by rw [actual_rho_scalar_gram];split_ifs <;>ring
 · simp [H,Ne.symm H]
#print axioms actual_Y2R
#print axioms actual_Y2L
#print axioms actual_Y2S
end AdS5CFT4.SUSY.TwoLoop
