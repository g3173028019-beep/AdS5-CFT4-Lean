import AdS5CFT4.SUSY.N4ScalarHeatDirac
import AdS5CFT4.SUSY.N4ScalarHeatHessian
/-! Genuine vector Hessian matrix action in the ten reduced slots.
Read the measured scalar mass-operator's literal Kronecker sums
on any fluctuation A, not just equality of their traces. Four
external constant background entries are zero; all six matrix
scalars may be arbitrary and noncommuting. -/
noncomputable section
namespace AdS5CFT4.SUSY.ScalarHeat
open Matrix BigOperators AdS5CFT4.SUSY.TwoLoop
open scoped Matrix Kronecker
variable {κ:Type*}[Fintype κ][DecidableEq κ]
lemma common_tensor_read(S:ColorM κ)(v:V10→κ→ℂ)(l:V10)(b:κ):
 (((1:Matrix V10 V10 ℂ) ⊗ₖ S).mulVec (fun p=>v p.1 p.2)) (l,b)=S.mulVec (v l) b:=by
 simp [Matrix.mulVec,dotProduct,Matrix.kronecker_apply,Matrix.one_apply,Fintype.sum_prod_type,ite_mul,
  mul_ite,Finset.sum_ite_eq']
lemma eV_tensor_read(S:ColorM κ)(v:V10→κ→ℂ)(i j:SixAxis)(l:V10)(b:κ):
 ((eV i j ⊗ₖ S).mulVec (fun p=>v p.1 p.2)) (l,b)=
 if l=(Sum.inr i:V10) then S.mulVec (v (.inr j)) b else 0:=by
 by_cases h:l=(Sum.inr i:V10)
 · subst l
   simp [eV,Matrix.mulVec,dotProduct,Matrix.kronecker_apply,Matrix.single_apply,Fintype.sum_prod_type,
     ite_mul,mul_ite,Finset.sum_ite_eq',eq_comm]
 · simp [eV,h,Matrix.mulVec,dotProduct,Matrix.kronecker_apply,Matrix.single_apply,Fintype.sum_prod_type,
      ite_and,ite_mul,mul_ite,eq_comm,Ne.symm h]
lemma vSpin_read(R:Curv κ)(v:V10→κ→ℂ)(l:V10)(b:κ):
 (vSpin R).mulVec (fun p=>v p.1 p.2) (l,b)=
  Sum.elim (fun _=>0) (fun i=>∑j:SixAxis,(R i j).mulVec (v (.inr j)) b) l:=by
 unfold vSpin
 simp only [Matrix.sum_mulVec,Finset.sum_apply,eV_tensor_read]
 cases l with
 | inl i=>simp
 | inr i=>simp [Finset.sum_ite_eq',eq_comm]
theorem vector_mass_read(S:ColorM κ)(R:Curv κ)(v:V10→κ→ℂ)(l:V10)(b:κ):
 (vectorMass S R).mulVec (fun p=>v p.1 p.2) (l,b)=
 S.mulVec (v l) b+2*Sum.elim (fun _=>0) (fun i=>∑j:SixAxis,(R i j).mulVec (v (.inr j)) b) l:=by
 unfold vectorMass
 simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    common_tensor_read,vSpin_read]

open AdS5CFT4.Perturbative.AdjointBox AdS5CFT4.Perturbative.ThermalHard
open AdS5CFT4.Perturbative.SudakovColor
variable {N:ℕ}
def extendedB(B:SixAxis→M N):V10→M N:=Sum.elim (fun _=>0) B
def actualColorD(B:SixAxis→M N)(i:SixAxis):K N:=insertion (B i)
lemma actual_common_read(B:SixAxis→M N)(A:M N)(i j:Fin N):
 (commonMass (actualColorD B)).mulVec (fun p=>A p.1 p.2) (i,j)=
  (∑k:SixAxis,bracket (B k) (bracket (B k) A)) i j:=by
 unfold commonMass actualColorD
 rw [Matrix.sum_mulVec]
 simp only [Finset.sum_apply,Matrix.sum_apply,←Matrix.mulVec_mulVec]
 apply Finset.sum_congr rfl;intro k _
 have E:(insertion (B k)).mulVec (fun p=>A p.1 p.2)=
   fun p=>bracket (B k) A p.1 p.2:=by funext p;exact actual_insertion _ A p.1 p.2
 rw [E]
 exact actual_insertion _ (bracket (B k) A) i j
theorem actual_vector_hessian_read(B:SixAxis→M N)(A:V10→M N)(l:V10)(i j:Fin N):
 (vectorMass (commonMass (actualColorD B)) (commCurv (actualColorD B))).mulVec
   (fun p=>A p.1 p.2.1 p.2.2) (l,(i,j))=actualHessOp (extendedB B) A l i j:=by
 let v:V10→(Fin N×Fin N)→ℂ:=fun l p=>A l p.1 p.2
 change (vectorMass (commonMass (actualColorD B)) (commCurv (actualColorD B))).mulVec
   (fun p=>v p.1 p.2) (l,(i,j))=_
 rw [vector_mass_read (commonMass (actualColorD B)) (commCurv (actualColorD B)) v l (i,j)]
 dsimp only [v]
 rw [actual_common_read]
 have E(k m:SixAxis):
   (commCurv (actualColorD B) k m).mulVec (fun p=>A (.inr m) p.1 p.2) (i,j)=
     bracket (bracket (B k) (B m)) (A (.inr m)) i j:=by
  unfold actualColorD
  rw [actual_scalar_curvature_read]
  exact actual_insertion _ _ i j
 simp only [E]
 unfold actualHessOp extendedB dB curvB
 cases l with
 | inl k=>
  simp [Fintype.sum_sum_type,AdS5CFT4.Gauge.bracket,bracket,Matrix.sum_apply]
 | inr k=>
  simp [Fintype.sum_sum_type,AdS5CFT4.Gauge.bracket,bracket,Matrix.sum_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
#print axioms actual_common_read
#print axioms actual_vector_hessian_read
end AdS5CFT4.SUSY.ScalarHeat
