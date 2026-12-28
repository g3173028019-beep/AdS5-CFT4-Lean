import AdS5CFT4.SUSY.N4TwoLoopBeta
/-! Read the original adjoint quadratic generator sum as the
actual matrix Casimir in the very same finite colour-index
basis used by the Yukawa tensor. The C2(F) in the two-loop
trace is therefore not just an assumed multiplicity. -/
noncomputable section
namespace AdS5CFT4.SUSY.TwoLoop
open Matrix BigOperators
open AdS5CFT4.Perturbative.AdjointBox AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Perturbative.SudakovColor
open scoped Matrix Kronecker
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

theorem actual_index_casimir(h:0<N)(B:TraceBasis N ι):
 (∑a:ι,colorYukawa B a*colorYukawa B a)=(N:ℂ) • (1:Matrix ι ι ℂ):=by
 have E:basisEmbed B*(∑a:ι,colorYukawa B a*colorYukawa B a)=quad B*basisEmbed B:=by
  unfold quad
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl;intro a _
  change basisEmbed B*(indexAdj B (B.T a)*indexAdj B (B.T a))=_
  calc
   _=(basisEmbed B*indexAdj B (B.T a))*indexAdj B (B.T a):=by rw [Matrix.mul_assoc]
   _=insertion (B.T a)*(basisEmbed B*indexAdj B (B.T a)):=by
    conv_lhs=>rw [←actual_embed_adjoint h B]
    rw [Matrix.mul_assoc]
   _=_:=by
    conv_lhs=>rw [←actual_embed_adjoint h B]
    rw [Matrix.mul_assoc]
 have Q:quad B*basisEmbed B=(N:ℂ) • basisEmbed B:=by
  ext ⟨i,j⟩ a
  change (quad B).mulVec (fun q=>B.T a q.1 q.2) (i,j)=(N:ℂ)*B.T a i j
  rw [actual_quad_vec h B,B.traceless,zero_mul,sub_zero]
 calc
  _=basisDual B*(basisEmbed B*(∑a:ι,colorYukawa B a*colorYukawa B a)):=by
   rw [←Matrix.mul_assoc,actual_dual_embed,Matrix.one_mul]
  _=_:=by rw [E,Q,Matrix.mul_smul,actual_dual_embed]

def fermionGaugeGen(B:TraceBasis N ι)(a:ι):Matrix (Fin 4×ι) (Fin 4×ι) ℂ:=
 (1:Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ colorYukawa B a
theorem actual_fermion_C2F(h:0<N)(B:TraceBasis N ι):
 (∑a:ι,fermionGaugeGen B a*fermionGaugeGen B a)=C2F B:=by
 have E(a:ι):fermionGaugeGen B a*fermionGaugeGen B a=
   (1:Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ (colorYukawa B a*colorYukawa B a):=by
  unfold fermionGaugeGen
  rw [←Matrix.mul_kronecker_mul,Matrix.one_mul]
 simp only [E]
 have H:(∑a:ι,(1:Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ (colorYukawa B a*colorYukawa B a))=
   (1:Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ (∑a:ι,colorYukawa B a*colorYukawa B a):=by
  ext ⟨i,b⟩ ⟨j,c⟩
  simp only [Matrix.sum_apply,Matrix.kronecker_apply,Finset.mul_sum]
 rw [H,actual_index_casimir h B]
 unfold C2F
 ext ⟨i,b⟩ ⟨j,c⟩
 simp only [Matrix.kronecker_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
 by_cases A:i=j <;>by_cases D:b=c <;> simp [A,D,Prod.ext_iff]
#print axioms actual_index_casimir
#print axioms actual_fermion_C2F
end AdS5CFT4.SUSY.TwoLoop
