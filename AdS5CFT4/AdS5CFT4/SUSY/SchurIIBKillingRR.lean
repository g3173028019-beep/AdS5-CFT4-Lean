import AdS5CFT4.SUSY.SchurIIBDilatinoRadius
/-! With constant axio-dilaton, only physical F5 and given original
gravitino variation δψ=∇ε+i Fslash5 Γ ε/16, the selected oriented
background has positive-chiral Killing equation. Source Kumar–Stuardo
arXiv:2405.03739 §3.2. RRslash before the last gamma is exactly half
the already-checked physical dilatino RR operator. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.IIBSpin
def η(i:Fin 5):ℝ:=if i=0 then -1 else 1
def gLower(i:Fin 5):M:=(η i) • ga i
def GALower(i:Fin 5):M32:=(η i) • GA i
lemma evenLeft(u v:V4):chirality *ᵥ left (tens u v)=left (tens u v):=by
 ext p;rcases p with i|i <;>
 simp [chirality,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply]
lemma oddA_left(A:M)(u v:V4):oddA A *ᵥ left (tens u v)=right (tens u (A *ᵥ v)):=by
 have E:=aK_tensor A u v
 ext p;rcases p with i|i
 · simp [oddA,right,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
 · simp [oddA,right,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
   exact congrFun E i
lemma oddS_left(A:M)(u v:V4):oddS A *ᵥ left (tens u v)=(-Complex.I) • right (tens (A *ᵥ u) v):=by
 have E:=sK_tensor A u v
 ext p;rcases p with i|i
 · simp [oddS,right,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
 · simp [oddS,right,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,mul_assoc,←Finset.mul_sum]
   exact congrFun E i
lemma tens_smul_left(z:ℂ)(u v:V4):tens (z • u) v=z • tens u v:=by
 ext i;simp [tens,mul_assoc]
lemma tens_smul_right(z:ℂ)(u v:V4):tens u (z • v)=z • tens u v:=by
 ext i;simp [tens,mul_assoc,mul_left_comm,mul_comm]
lemma GALower_left(i:Fin 5)(u v:V4):
 GALower i *ᵥ left (tens u v)=right (tens u (gLower i *ᵥ v)):=by
 unfold GALower gLower
 rw [Matrix.smul_mulVec,Matrix.smul_mulVec,GA,oddA_left]
 ext p;rcases p with i|i <;>simp [right,tens,Algebra.smul_def,mul_left_comm,mul_assoc,mul_comm]
theorem rr_A_action(i:Fin 5)(u v:V4){L:ℝ}(hL:0<L):
 rrPhysical (4/L) *ᵥ (GALower i *ᵥ left (tens u v))=
 (-1/(L:ℂ)) • left (tens u (gLower i *ᵥ v)):=by
 rw [GALower_left,rr_physical_normalized hL,Matrix.smul_mulVec,rr_right,smul_neg,←neg_smul,←neg_div]
theorem rr_S_action(i:Fin 5)(u v:V4){L:ℝ}(hL:0<L):
 rrPhysical (4/L) *ᵥ (GS i *ᵥ left (tens u v))=
 (Complex.I/(L:ℂ)) • left (tens (τ i *ᵥ u) v):=by
 rw [GS,oddS_left,rr_physical_normalized hL,Matrix.smul_mulVec,Matrix.mulVec_smul,rr_right]
 simp [smul_smul,smul_neg,neg_smul,div_eq_mul_inv,mul_comm]
def killA(L:ℝ)(i:Fin 5)(u v dv:V4):V32:=
 left (tens u dv)+(1/2:ℂ) • (rrPhysical (4/L) *ᵥ (GALower i *ᵥ left (tens u v)))
def killS(L:ℝ)(i:Fin 5)(u v du:V4):V32:=
 left (tens du v)+(1/2:ℂ) • (rrPhysical (4/L) *ᵥ (GS i *ᵥ left (tens u v)))
theorem killA_vanish{L:ℝ}(hL:0<L)(i:Fin 5)(u v dv:V4)
 (h:dv=(1/(2*(L:ℂ))) • (gLower i *ᵥ v)):killA L i u v dv=0:=by
 rw [killA,rr_A_action i u v hL,h,tens_smul_right,left_smul,smul_smul,←add_smul]
 have E:1/(2*(L:ℂ))+1/2*(-1/(L:ℂ))=0:=by ring
 rw [E,zero_smul]
theorem killS_vanish{L:ℝ}(hL:0<L)(i:Fin 5)(u v du:V4)
 (h:du=(-Complex.I/(2*(L:ℂ))) • (τ i *ᵥ u)):killS L i u v du=0:=by
 rw [killS,rr_S_action i u v hL,h,tens_smul_left,left_smul,smul_smul,←add_smul]
 have E:(-Complex.I)/(2*(L:ℂ))+1/2*(Complex.I/(L:ℂ))=0:=by ring
 rw [E,zero_smul]
#print axioms evenLeft
#print axioms rr_A_action
#print axioms rr_S_action
#print axioms killA_vanish
#print axioms killS_vanish
end AdS5CFT4.SUSY.IIBSpin
