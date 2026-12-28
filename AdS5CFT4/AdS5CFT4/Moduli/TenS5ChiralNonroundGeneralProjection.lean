import AdS5CFT4.Moduli.TenS5ChiralNonroundGeneralMetricJet
import AdS5CFT4.Moduli.TenS5ChiralNonroundGeneralRR
noncomputable section
namespace AdS5CFT4.Moduli.ChiralNonroundGeneralProjection
open Matrix Finset AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram (AData alpha beta)
open AdS5CFT4.Moduli.ChiralHermitianScalarSource (rA rB)
open AdS5CFT4.Moduli.ChiralHermitianHessian (radial_swap pair_double)
open AdS5CFT4.Moduli.ChiralNonroundKinetic (formR formB actual_form_tangent ThreeR)
open AdS5CFT4.Moduli.ChiralGeneralTT (dataPolar dataBilin)
open AdS5CFT4.Moduli.ChiralUniversalMixed (mixedPair)
open AdS5CFT4.Moduli.ChiralNonroundGeneralMetric
open scoped BigOperators Matrix
def proj(U:Frame)(M:M6):M5:=Uᵀ*M*U
lemma proj_add(U:Frame)(X Y:M6):proj U (X+Y)=proj U X+proj U Y:=by simp [proj,Matrix.mul_add,Matrix.add_mul]
lemma proj_sub(U:Frame)(X Y:M6):proj U (X-Y)=proj U X-proj U Y:=by simp [proj,Matrix.mul_sub,Matrix.sub_mul]
lemma proj_smul(U:Frame)(c:ℝ)(X:M6):proj U (c•X)=c•proj U X:=by simp [proj,Matrix.mul_smul,Matrix.smul_mul]
lemma proj_neg(U:Frame)(X:M6):proj U (-X)= -proj U X:=by simp [proj,Matrix.mul_neg,Matrix.neg_mul]
lemma actual_Rsk(A:AData)(n:Vec):(formR A n)ᵀ= -formR A n:=by ext i j;exact (radial_swap A n i j).1
lemma actual_Bsk(A:AData)(n:Vec):(formB A n)ᵀ= -formB A n:=by ext i j;exact (radial_swap A n i j).2
lemma actual_preserve(U:Frame)(n:Vec)(frame:U*Uᵀ=1-vecMulVec n n)(X:M6)(sk:Xᵀ= -X)(nt:n ᵥ* X=0):
 (U*Uᵀ)*X=X ∧ X*(U*Uᵀ)=X:=by
 have Z:vecMulVec n n*X=0:=by rw [Matrix.vecMulVec_mul,nt];ext i j;simp [Matrix.vecMulVec_apply]
 have L:(U*Uᵀ)*X=X:=by rw [frame,Matrix.sub_mul,one_mul,Z,sub_zero]
 have S:(U*Uᵀ)ᵀ=U*Uᵀ:=by simp [Matrix.transpose_mul]
 have H:=congrArg Matrix.transpose L
 rw [Matrix.transpose_mul,sk,S,Matrix.neg_mul] at H
 exact ⟨L,neg_injective H⟩
lemma proj_mul_left(U:Frame)(X Y:M6)(h:X*(U*Uᵀ)=X):proj U X*proj U Y=proj U (X*Y):=by
 unfold proj
 calc _=Uᵀ*((X*(U*Uᵀ))*Y)*U:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [h]
lemma proj_mul_right(U:Frame)(X Y:M6)(h:(U*Uᵀ)*Y=Y):proj U X*proj U Y=proj U (X*Y):=by
 unfold proj
 calc _=Uᵀ*(X*((U*Uᵀ)*Y))*U:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [h]
def p2 {ι:Type*}[Fintype ι][DecidableEq ι](X Y:Matrix ι ι ℝ):ℝ:= -(X*Y).trace/2
lemma actual_project_pair(U:Frame)(X Y:M6)(hl:(U*Uᵀ)*X=X)(hr:X*(U*Uᵀ)=X):p2 (proj U X) (proj U Y)=p2 X Y:=by
 unfold p2 proj
 have E:((Uᵀ*X*U)*(Uᵀ*Y*U)).trace=(X*Y).trace:=by
   calc _=(Uᵀ*(X*(U*Uᵀ)*Y)*U).trace:=by simp only [Matrix.mul_assoc]
        _=((U*Uᵀ)*(X*(U*Uᵀ)*Y)).trace:=by rw [Matrix.trace_mul_comm (Uᵀ*(X*(U*Uᵀ)*Y)) U,←Matrix.mul_assoc U Uᵀ]
        _=_:=by rw [hr,←Matrix.mul_assoc,hl]
 rw [E]
/-- Actual ordered trace pair equals ascending 2-form contraction. -/
lemma actual_ambient_pair(A B:AData)(n u:Vec):p2 (formR B n) (formR A u)+p2 (formB B n) (formB A u)=mixedPair A B n u:=by
 have E:(formR B n*formR A u).trace+(formB B n*formB A u).trace= -2*mixedPair A B n u:=by
   change (∑i:Axis,∑j:Axis,rA B n i j*rA A u j i)+(∑i:Axis,∑j:Axis,rB B n i j*rB A u j i)=_
   rw [←sum_add_distrib];simp_rw [←sum_add_distrib]
   have H(i j:Axis):rA B n i j*rA A u j i+rB B n i j*rB A u j i= -(rA B n i j*rA A u i j+rB B n i j*rB A u i j):=by rw [(radial_swap A u i j).1,(radial_swap A u i j).2];ring
   simp_rw [H,sum_neg_distrib]
   have J:=pair_double (fun i j=>rA B n i j*rA A u i j+rB B n i j*rB A u i j)
     (fun i j=>by rw [(radial_swap A u i j).1,(radial_swap A u i j).2,(radial_swap B n i j).1,(radial_swap B n i j).2];ring)
     (fun i=>by
       have R:rA A u i i=0:=by linarith [(radial_swap A u i i).1]
       have S:rB A u i i=0:=by linarith [(radial_swap A u i i).2]
       simp [R,S])
   rw [J];unfold mixedPair;ring
 unfold p2;linear_combination -E/2
/-- Arbitrary second chiral derivative is tangent in first factor;
A contracted against any u may have normal entries, harmless in trace. -/
lemma actual_tangent_pair(A B:AData)(n u:Vec)(U:Frame)(frame:U*Uᵀ=1-vecMulVec n n):
 p2 (proj U (formR B n)) (proj U (formR A u))+p2 (proj U (formB B n)) (proj U (formB A u))=mixedPair A B n u:=by
 obtain ⟨hR,hB⟩:=actual_form_tangent B n
 obtain ⟨R1,R2⟩:=actual_preserve U n frame (formR B n) (actual_Rsk B n) hR
 obtain ⟨B1,B2⟩:=actual_preserve U n frame (formB B n) (actual_Bsk B n) hB
 rw [actual_project_pair _ _ _ R1 R2,actual_project_pair _ _ _ B1 B2,actual_ambient_pair]
/-- Literal normalized component derivative matrix from GeneralJet. -/
def fmat(F:ThreeR)(n:Vec):M6:=Matrix.of (ChiralNonroundGeneralJet.rad F n)
lemma actual_response_read(F G:ThreeR)(s n:Vec)(q:ℝ):
 (Matrix.of (ChiralNonroundGeneralJet.response F G s n q):M6)=fmat G n+fmat F (fun c=>s c*n c)-(2*q)•fmat F n-diagonal s*fmat F n-fmat F n*diagonal s:=by
 ext i j;change ChiralNonroundGeneralJet.response F G s n q i j= _
 simp [ChiralNonroundGeneralJet.response,fmat,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_mul,Matrix.mul_diagonal] <;>ring
/-- Actual Hermitian polar shape derived from actual radial forms. -/
lemma actual_polar_ambient(A B:AData)(n:Vec):
 (Matrix.of (dataPolar A B n):M6)= -(formR A n*formR B n+formR B n*formR A n+formB A n*formB B n+formB B n*formB A n):=by
 ext i j
 change dataPolar A B n i j= _
 unfold dataPolar dataBilin
 simp only [Matrix.neg_apply,Matrix.add_apply,Matrix.mul_apply,formR,formB]
 have R(k:Axis):rA A n k j= -rA A n j k:=(radial_swap A n j k).1
 have R'(k:Axis):rA B n k j= -rA B n j k:=(radial_swap B n j k).1
 have H(k:Axis):rB A n k j= -rB A n j k:=(radial_swap A n j k).2
 have H'(k:Axis):rB B n k j= -rB B n j k:=(radial_swap B n j k).2
 simp_rw [R,R',H,H',mul_neg,sum_neg_distrib,sum_add_distrib];ring
#print axioms actual_preserve
#print axioms proj_mul_left
#print axioms proj_mul_right
#print axioms actual_project_pair
#print axioms actual_ambient_pair
#print axioms actual_tangent_pair
#print axioms actual_response_read
#print axioms actual_polar_ambient
end AdS5CFT4.Moduli.ChiralNonroundGeneralProjection
