import AdS5CFT4.SUSY.DoubletonPrimary
/-! Actual ordinary collinear SL(2) Casimir on the selected primary.
All energy and Lorentz Cartan labels were already measured from the
true oscillator action, and [K,P] is checked on the double tower. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset
open scoped TensorProduct
theorem spinRaise_left_read:spinRaise true=E (aIdx 0) (aIdx 1):=rfl
theorem spinRaise_right_read:spinRaise false= -E (bIdx 1) (bIdx 0):=by
 apply LinearMap.ext;intro v
 rw [E_b]
 simp only [LinearMap.neg_apply,neg_neg]
 change (bCreate (.inr 0)*bAnnih (.inr 1)) v=(bAnnih (.inr 1)*bCreate (.inr 0)) v
 have H:bAnnih (.inr 1)*bCreate (.inr 0)=bCreate (.inr 0)*bAnnih (.inr 1):=
  sub_eq_zero.mp (by simpa using bos_CCR (.inr (1:Fin 2)) (.inr (0:Fin 2)))
 rw [H]
theorem spinCartan_left_read:spinCartan true=(1/2:ℂ) • (E (aIdx 0) (aIdx 0)-E (aIdx 1) (aIdx 1)):=rfl
theorem spinCartan_right_read:spinCartan false=(1/2:ℂ) • (E (bIdx 1) (bIdx 1)-E (bIdx 0) (bIdx 0)):=by
 rw [E_b_diag,E_b_diag]
 change (1/2:ℂ) • (bosNum (.inr 0)-bosNum (.inr 1))=_
 congr 1;abel
def doubleH:Module.End ℂ DoubleFock:=
 (1/2:ℂ) • (doubleOp energy+doubleOp (spinCartan true)+doubleOp (spinCartan false))
theorem pair_H(s t:Finset (Fin 4))(n m:ℕ):
 doubleH (colPair s t n m)=(n+m+1:ℂ) • colPair s t n m:=by
 unfold doubleH
 simp only [LinearMap.smul_apply,LinearMap.add_apply,pair_energy,pair_spinCartan,smul_add,smul_smul]
 module
theorem pair_raise(s t:Finset (Fin 4))(n m:ℕ):
 doubleOp (P 0 0) (colPair s t n m)=colPair s t (n+1) m+colPair s t n (m+1):=by
 simp [doubleOp,colPair,TensorProduct.map_tmul,col_raise]
theorem pair_KP(s t:Finset (Fin 4))(n m:ℕ):
 doubleOp (K 0 0) (doubleOp (P 0 0) (colPair s t n m))-
 doubleOp (P 0 0) (doubleOp (K 0 0) (colPair s t n m))=
 (2:ℂ) • doubleH (colPair s t n m):=by
 rw [pair_raise,pair_lower,pair_H]
 simp only [map_add,map_smul,pair_lower,pair_raise,and_self,if_true,smul_add,smul_smul,Nat.add_sub_cancel,Nat.cast_succ]
 have A:(n:ℂ)^2 • colPair s t (n-1+1) m=(n:ℂ)^2 • colPair s t n m:=by
  cases n <;>simp
 have B:(m:ℂ)^2 • colPair s t n (m-1+1)=(m:ℂ)^2 • colPair s t n m:=by
  cases m <;>simp
 rw [A,B]
 module
theorem primary_H(s t:Finset (Fin 4))(l:ℕ):
 doubleH (doublePrimary s t l)=(l+1:ℂ) • doublePrimary s t l:=by
 unfold doubleH
 simp only [LinearMap.smul_apply,LinearMap.add_apply,(primary_labels s t l).1,
   (primary_labels s t l).2.2,smul_add,smul_smul]
 module
def doubleCasimir(v:DoubleFock):DoubleFock:=
 doubleH (doubleH v)-doubleH v-doubleOp (P 0 0) (doubleOp (K 0 0) v)
theorem primary_Casimir(s t:Finset (Fin 4))(l:ℕ):
 doubleCasimir (doublePrimary s t l)=(l*(l+1):ℂ) • doublePrimary s t l:=by
 unfold doubleCasimir
 simp only [primary_K,map_zero,sub_zero]
 rw [primary_H,map_smul,primary_H,smul_smul]
 have H:(((l:ℂ)+1)*((l:ℂ)+1)) • doublePrimary s t l-((l:ℂ)+1) • doublePrimary s t l=
   (l*(l+1):ℂ) • doublePrimary s t l:=by
   calc
    _=(((l:ℂ)+1)*((l:ℂ)+1)-((l:ℂ)+1)) • doublePrimary s t l:=
      (sub_smul (((l:ℂ)+1)*((l:ℂ)+1)) ((l:ℂ)+1) (doublePrimary s t l)).symm
    _=_:=congrArg (fun c:ℂ=>c • doublePrimary s t l) (by ring)
 exact (sub_zero _).trans H
#print axioms spinRaise_left_read
#print axioms spinRaise_right_read
#print axioms spinCartan_right_read
#print axioms pair_KP
#print axioms primary_Casimir
end AdS5CFT4.SUSY.Singleton
