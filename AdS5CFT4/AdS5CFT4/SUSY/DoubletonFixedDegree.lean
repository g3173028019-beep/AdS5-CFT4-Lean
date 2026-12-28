import AdS5CFT4.SUSY.DoubletonTensorTower
/-! Selected homogeneous two-scalar degree space embedded in the
true unrestricted tensor Fock, with literal independent tensor
coordinates and the actual conformal lowering matrix. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset
def degreeOcc(s t:Finset (Fin 4))(l:ℕ)(k:Fin (l+1)):DoubleOcc:=pairOcc s t k.val (l-k.val)
def degreeVec(s t:Finset (Fin 4))(l:ℕ)(c:Fin (l+1)→ℂ):DoubleFock:=
 ∑k:Fin (l+1),c k • colPair s t k.val (l-k.val)
lemma degreeOcc_inj(s t:Finset (Fin 4))(l:ℕ):Function.Injective (degreeOcc s t l):=by
 intro k k' h
 apply Fin.ext
 have H:=congrArg (fun o:DoubleOcc=>o.1.1 (.inl (0:Fin 2))) h
 simpa [degreeOcc,pairOcc,col_a] using H
def doubleCoord(o:DoubleOcc):DoubleFock→ₗ[ℂ]ℂ:=
 (Finsupp.lapply o).comp doubleBasis.repr.toLinearMap
lemma doubleCoord_basis(o p:DoubleOcc):doubleCoord o (doubleBasis p)=if p=o then 1 else 0:=
 doubleBasis.repr_self_apply p o
theorem degree_coord(s t:Finset (Fin 4))(l:ℕ)(c:Fin (l+1)→ℂ)(k:Fin (l+1)):
 doubleCoord (degreeOcc s t l k) (degreeVec s t l c)=c k:=by
 unfold degreeVec
 simp_rw [map_sum,map_smul,←colPair_basis,doubleCoord_basis]
 rw [Finset.sum_eq_single k]
 · simp [degreeOcc]
 · intro k' hk' h
   have E:pairOcc s t k'.val (l-k'.val)≠degreeOcc s t l k:=by
    intro H;apply h;exact degreeOcc_inj s t l H
   simp [E]
 · simp
theorem degreeVec_inj(s t:Finset (Fin 4))(l:ℕ):Function.Injective (degreeVec s t l):=by
 intro c c' h
 funext k
 have H:=congrArg (doubleCoord (degreeOcc s t l k)) h
 simpa only [degree_coord] using H
lemma degreeVec_zero(s t:Finset (Fin 4))(l:ℕ):degreeVec s t l 0=0:=by simp [degreeVec]
lemma degreeVec_smul(s t:Finset (Fin 4))(l:ℕ)(a:ℂ)(c:Fin (l+1)→ℂ):
 degreeVec s t l (a • c)=a • degreeVec s t l c:=by
 simp [degreeVec,Finset.smul_sum,smul_smul,Pi.smul_apply]
def lowerCoef(l:ℕ)(c:Fin (l+2)→ℂ)(k:Fin (l+1)):ℂ:=
 c k.succ*(k.val+1:ℂ)^2+c k.castSucc*((l+1-k.val:ℕ):ℂ)^2
theorem degree_lower(s t:Finset (Fin 4))(l:ℕ)(c:Fin (l+2)→ℂ):
 doubleOp (K 0 0) (degreeVec s t (l+1) c)=degreeVec s t l (lowerCoef l c):=by
 unfold degreeVec
 simp only [map_sum,map_smul,pair_lower,and_self,if_true,smul_add,smul_smul]
 rw [Finset.sum_add_distrib]
 have F:(∑k:Fin (l+2),(c k*(k.val:ℂ)^2) • colPair s t (k.val-1) (l+1-k.val))=
    ∑k:Fin (l+1),(c k.succ*(k.val+1:ℂ)^2) • colPair s t k.val (l-k.val):=by
   rw [Fin.sum_univ_succ]
   simp only [Fin.val_zero,Nat.cast_zero,zero_pow (by decide:2≠0),mul_zero,zero_smul,zero_add,
     Fin.val_succ,Nat.add_sub_cancel,Nat.cast_succ]
   apply Finset.sum_congr rfl;intro k hk
   rw [show l+1-(k.val+1)=l-k.val by omega]
 have G:(∑k:Fin (l+2),(c k*((l+1-k.val:ℕ):ℂ)^2) • colPair s t k.val (l+1-k.val-1))=
    ∑k:Fin (l+1),(c k.castSucc*((l+1-k.val:ℕ):ℂ)^2) • colPair s t k.val (l-k.val):=by
   rw [Fin.sum_univ_castSucc]
   simp only [Fin.val_last,Nat.sub_self,Nat.cast_zero,zero_pow (by decide:2≠0),mul_zero,zero_smul,add_zero,
     Fin.val_castSucc]
   apply Finset.sum_congr rfl;intro k hk
   rw [show l+1-k.val-1=l-k.val by have H:=k.isLt;omega]
 rw [F,G,←Finset.sum_add_distrib]
 simp [lowerCoef,add_smul]
theorem degree_other_lower(s t:Finset (Fin 4))(l:ℕ)(c:Fin (l+1)→ℂ)(i j:Fin 2)
 (h:¬(i=0∧j=0)):doubleOp (K i j) (degreeVec s t l c)=0:=by
 simp [degreeVec,map_sum,map_smul,pair_lower,h]
theorem degree_energy(s t:Finset (Fin 4))(l:ℕ)(c:Fin (l+1)→ℂ):
 doubleOp energy (degreeVec s t l c)=(l+2:ℂ) • degreeVec s t l c:=by
 unfold degreeVec
 simp only [map_sum,map_smul,pair_energy,Finset.smul_sum,smul_smul]
 apply Finset.sum_congr rfl;intro k hk
 have E:(k.val:ℂ)+((l-k.val:ℕ):ℂ)=(l:ℂ):=by exact_mod_cast (Nat.add_sub_of_le (show k.val≤l by have H:=k.isLt;omega))
 rw [E,mul_comm]
theorem degree_spinRaise(a:Bool)(s t:Finset (Fin 4))(l:ℕ)(c:Fin (l+1)→ℂ):
 doubleOp (spinRaise a) (degreeVec s t l c)=0:=by
 simp [degreeVec,map_sum,map_smul,pair_spinRaise]
theorem degree_spinCartan(a:Bool)(s t:Finset (Fin 4))(l:ℕ)(c:Fin (l+1)→ℂ):
 doubleOp (spinCartan a) (degreeVec s t l c)=(l/2:ℂ) • degreeVec s t l c:=by
 unfold degreeVec
 simp only [map_sum,map_smul,pair_spinCartan,Finset.smul_sum,smul_smul]
 apply Finset.sum_congr rfl;intro k hk
 have E:(k.val:ℂ)+((l-k.val:ℕ):ℂ)=(l:ℂ):=by exact_mod_cast (Nat.add_sub_of_le (show k.val≤l by have H:=k.isLt;omega))
 rw [E,mul_comm]
theorem degree_kernel_iff(s t:Finset (Fin 4))(l:ℕ)(c:Fin (l+2)→ℂ):
 doubleOp (K 0 0) (degreeVec s t (l+1) c)=0 ↔ lowerCoef l c=0:=by
 rw [degree_lower,←degreeVec_zero s t l]
 exact (degreeVec_inj s t l).eq_iff
#print axioms degree_coord
#print axioms degree_lower
#print axioms degree_other_lower
#print axioms degree_energy
#print axioms degree_spinRaise
#print axioms degree_spinCartan
#print axioms degree_kernel_iff
end AdS5CFT4.SUSY.Singleton
