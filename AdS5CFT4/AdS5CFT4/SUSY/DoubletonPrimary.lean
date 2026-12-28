import AdS5CFT4.SUSY.DoubletonFixedDegree
/-! A normalized actual two-scalar conformal primary at every spin
in the selected maximal null derivative sector. The cancellation is
from the genuine tensor lowering matrix; the kernel is exactly one
dimensional in that fixed degree sector, not a putative character. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset
def primaryCoeff(l:ℕ)(k:Fin (l+1)):ℂ:=
 (-1:ℂ)^k.val/((k.val.factorial:ℂ)^2*((l-k.val).factorial:ℂ)^2)
def doublePrimary(s t:Finset (Fin 4))(l:ℕ):DoubleFock:=degreeVec s t l (primaryCoeff l)
lemma primaryCoeff_ne(l:ℕ)(k:Fin (l+1)):primaryCoeff l k≠0:=by
 unfold primaryCoeff
 exact div_ne_zero (pow_ne_zero _ (by norm_num))
    (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero k.val))
     (pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero (l-k.val))))
theorem primary_coeff_lower(l:ℕ):lowerCoef l (primaryCoeff (l+1))=0:=by
 funext k
 unfold lowerCoef primaryCoeff
 simp only [Pi.zero_apply,Fin.val_succ,Fin.val_castSucc]
 rw [show l+1-(k.val+1)=l-k.val by omega,
     show l+1-k.val=(l-k.val)+1 by have H:=k.isLt;omega]
 simp only [pow_succ (-1:ℂ),Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
 have A:(k.val.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k.val
 have B:((l-k.val).factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (l-k.val)
 have C:(k.val:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero k.val
 have D:((l-k.val:ℕ):ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero (l-k.val)
 field_simp [A,B,C,D]
 ring
theorem primary_K(s t:Finset (Fin 4))(l:ℕ)(i j:Fin 2):
 doubleOp (K i j) (doublePrimary s t l)=0:=by
 by_cases H:i=0∧j=0
 · rcases H with ⟨rfl,rfl⟩
   cases l with
   | zero =>simp [doublePrimary,degreeVec,primaryCoeff,Fin.sum_univ_one,pair_lower]
   | succ l =>rw [doublePrimary,degree_lower,primary_coeff_lower,degreeVec_zero]
 · exact degree_other_lower s t l _ i j H
theorem primary_nonzero(s t:Finset (Fin 4))(l:ℕ):doublePrimary s t l≠0:=by
 intro H
 unfold doublePrimary at H
 rw [←degreeVec_zero s t l] at H
 have Q:=degreeVec_inj s t l H
 have E:=congrFun Q 0
 exact primaryCoeff_ne l 0 E
theorem primary_labels(s t:Finset (Fin 4))(l:ℕ):
 doubleOp energy (doublePrimary s t l)=(l+2:ℂ) • doublePrimary s t l ∧
 (∀a:Bool,doubleOp (spinRaise a) (doublePrimary s t l)=0) ∧
 (∀a:Bool,doubleOp (spinCartan a) (doublePrimary s t l)=(l/2:ℂ) • doublePrimary s t l):=
 ⟨degree_energy s t l _,fun a=>degree_spinRaise a s t l _,fun a=>degree_spinCartan a s t l _⟩
theorem primary_coeff_unique(l:ℕ)(c:Fin (l+2)→ℂ)(h:lowerCoef l c=0):
 c=(c 0/primaryCoeff (l+1) 0) • primaryCoeff (l+1):=by
 let a:ℂ:=c 0/primaryCoeff (l+1) 0
 funext k
 change c k=a*primaryCoeff (l+1) k
 induction k using Fin.induction with
 | zero =>
    unfold a
    exact (div_mul_cancel₀ (c 0) (primaryCoeff_ne (l+1) 0)).symm
 | succ k ih =>
    have C:=congrFun h k
    have P:=congrFun (primary_coeff_lower l) k
    change c k.succ*(k.val+1:ℂ)^2+c k.castSucc*((l+1-k.val:ℕ):ℂ)^2=0 at C
    change primaryCoeff (l+1) k.succ*(k.val+1:ℂ)^2+
       primaryCoeff (l+1) k.castSucc*((l+1-k.val:ℕ):ℂ)^2=0 at P
    rw [ih] at C
    have E:(c k.succ-a*primaryCoeff (l+1) k.succ)*(k.val+1:ℂ)^2=0:=by
      linear_combination C-a*P
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right (pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero k.val)))
theorem primary_unique(s t:Finset (Fin 4))(l:ℕ)(c:Fin (l+1)→ℂ)
 (h:doubleOp (K 0 0) (degreeVec s t l c)=0):
 ∃a:ℂ,degreeVec s t l c=a • doublePrimary s t l:=by
 cases l with
 | zero =>
   refine ⟨c 0/primaryCoeff 0 0,?_⟩
   have E:c=(c 0/primaryCoeff 0 0) • primaryCoeff 0:=by
     funext k;fin_cases k
     exact (div_mul_cancel₀ (c 0) (primaryCoeff_ne 0 0)).symm
   nth_rw 1 [E]
   rw [degreeVec_smul,doublePrimary]
 | succ l =>
   have E:=primary_coeff_unique l c ((degree_kernel_iff s t l c).1 h)
   exact ⟨_,by rw [E,degreeVec_smul,doublePrimary]⟩
#print axioms primary_coeff_lower
#print axioms primary_K
#print axioms primary_nonzero
#print axioms primary_labels
#print axioms primary_unique
end AdS5CFT4.SUSY.Singleton
