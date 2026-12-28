import AdS5CFT4.SUSY.TwistSpatialHiggs
import Mathlib.LinearAlgebra.Matrix.Kronecker
/-! Exact color stabilizer of the repeated three-block Higgs vacuum,
rather than just the Lie algebra of unbroken fields. Physical H1 has
a diagonal distinct block holonomy and cyclic nonzero equal links;
their simultaneous centralizer is the same k×k matrix on all blocks.
The SU(3k) determinant imposes (det B)^3=1. Classical stabilizer only. -/
noncomputable section
open Matrix BigOperators
open scoped Kronecker
namespace AdS5CFT4.SUSY.SpatialH1
abbrev Small(k:ℕ):=Matrix (Fin k) (Fin k) ℂ
abbrev Big(k:ℕ):=Matrix (Fin 3×Fin k) (Fin 3×Fin k) ℂ
def W(a:Fin 3):ℂ:=if a=0 then 1 else if a=1 then 0 else -1
lemma W_inj:Function.Injective W:=by
 intro a b H
 fin_cases a<;>fin_cases b<;>first | rfl | norm_num [W] at H
def H(k:ℕ):Big k:=Matrix.diagonal (fun a=>W a.1)
def S3:Small 3:=fun a b=>if (a=0∧b=2)∨(a=1∧b=0)∨(a=2∧b=1) then 1 else 0
def cyclic (k:ℕ):Big k:=S3 ⊗ₖ (1:Small k)
def diagRepeat{ k:ℕ}(B:Small k):Big k:=(1:Small 3) ⊗ₖ B
def block0{ k:ℕ}(M:Big k):Small k:=fun i j=>M (0,i) (0,j)
lemma commute_H_entry{ k:ℕ}(M:Big k)(h:H k*M=M*H k)(a b:Fin 3)(i j:Fin k):
 (W a-W b)*M (a,i) (b,j)=0:=by
 have E:=congrArg (fun X:Big k=>X (a,i) (b,j)) h
 simp only [H,Matrix.diagonal_mul,Matrix.mul_diagonal] at E
 linear_combination E
theorem offblock_zero{ k:ℕ}(M:Big k)(h:H k*M=M*H k)
 {a b:Fin 3}(hab:a≠b)(i j:Fin k):M (a,i) (b,j)=0:=by
 apply (mul_eq_zero.mp (commute_H_entry M h a b i j)).resolve_left
 exact sub_ne_zero.mpr (fun E=>hab (W_inj E))
lemma H_read{ k:ℕ}:H k=(Matrix.diagonal W) ⊗ₖ (1:Small k):=by
 ext ⟨a,i⟩ ⟨b,j⟩
 by_cases A:a=b<;>by_cases B:i=j<;>simp [H,Matrix.diagonal_apply,Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply,A,B,Prod.ext_iff]
lemma commute_repeat{ k:ℕ}(B:Small k):
 H k*diagRepeat B=diagRepeat B*H k ∧ cyclic k*diagRepeat B=diagRepeat B*cyclic k:=by
 rw [H_read]
 unfold diagRepeat cyclic
 simp [←Matrix.mul_kronecker_mul,one_mul,mul_one]
lemma C_left{ k:ℕ}(M:Big k)(a b:Fin 3)(i j:Fin k):
 (cyclic k*M) (a,i) (b,j)=∑c:Fin 3,S3 a c*M (c,i) (b,j):=by
 unfold cyclic
 simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply,
      mul_ite,ite_mul,Finset.sum_ite_eq,Finset.mul_sum,mul_assoc]
lemma C_right{ k:ℕ}(M:Big k)(a b:Fin 3)(i j:Fin k):
 (M*cyclic k) (a,i) (b,j)=∑c:Fin 3,M (a,i) (c,j)*S3 c b:=by
 unfold cyclic
 simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply,
      mul_ite,ite_mul,Finset.sum_ite_eq,Finset.sum_mul,mul_assoc]
lemma diag_equal{ k:ℕ}(M:Big k)(h:cyclic k*M=M*cyclic k)(a:Fin 3)(i j:Fin k):
 M (a,i) (a,j)=M (0,i) (0,j):=by
 have h10:=congrArg (fun X:Big k=>X (1,i) (0,j)) h
 have h21:=congrArg (fun X:Big k=>X (2,i) (1,j)) h
 change (cyclic k*M) (1,i) (0,j)=(M*cyclic k) (1,i) (0,j) at h10
 change (cyclic k*M) (2,i) (1,j)=(M*cyclic k) (2,i) (1,j) at h21
 rw [C_left,C_right] at h10 h21
 norm_num [Fin.sum_univ_succ,S3] at h10 h21
 fin_cases a
 · rfl
 · exact h10.symm
 · exact h21.symm.trans h10.symm
theorem complete_centralizer{ k:ℕ}(M:Big k):
 (H k*M=M*H k ∧ cyclic k*M=M*cyclic k)↔∃B:Small k,M=diagRepeat B:=by
 constructor
 · rintro ⟨hH,hC⟩
   refine ⟨block0 M,?_⟩
   ext ⟨a,i⟩ ⟨b,j⟩
   by_cases E:a=b
   · subst b
     simpa [diagRepeat,block0,Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply] using diag_equal M hC a i j
   · rw [offblock_zero M hH E]
     simp [diagRepeat,Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply,E]
 · rintro ⟨B,rfl⟩
   exact commute_repeat B
theorem repeat_inj{ k:ℕ}:Function.Injective (@diagRepeat k):=by
 intro A B H
 ext i j
 have E:=congrArg (fun X:Big k=>X (0,i) (0,j)) H
 simpa [diagRepeat,Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply] using E
theorem repeat_unitary{ k:ℕ}(B:Small k):
 (diagRepeat B)ᴴ*diagRepeat B=1↔Bᴴ*B=1:=by
 unfold diagRepeat
 rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,←Matrix.mul_kronecker_mul,one_mul,←Matrix.one_kronecker_one]
 exact ⟨fun E=>repeat_inj E,fun E=>by rw [E]⟩
theorem repeat_det{ k:ℕ}(B:Small k):Matrix.det (diagRepeat B)=(Matrix.det B)^3:=by
 simp [diagRepeat,Matrix.det_kronecker]
theorem physical_stabilizer{ k:ℕ}(M:Big k):
 (H k*M=M*H k ∧ cyclic k*M=M*cyclic k ∧ Mᴴ*M=1 ∧ Matrix.det M=1)↔
 ∃B:Small k,M=diagRepeat B ∧ Bᴴ*B=1 ∧ (Matrix.det B)^3=1:=by
 constructor
 · rintro ⟨A,C0,U,D⟩
   obtain ⟨B,rfl⟩:=(complete_centralizer M).mp ⟨A,C0⟩
   exact ⟨B,rfl,(repeat_unitary B).mp U,by simpa [repeat_det] using D⟩
 · rintro ⟨B,rfl,U,D⟩
   exact ⟨(commute_repeat B).1,(commute_repeat B).2,(repeat_unitary B).mpr U,by simpa [repeat_det] using D⟩
#print axioms complete_centralizer
#print axioms repeat_unitary
#print axioms repeat_det
#print axioms physical_stabilizer
end AdS5CFT4.SUSY.SpatialH1
