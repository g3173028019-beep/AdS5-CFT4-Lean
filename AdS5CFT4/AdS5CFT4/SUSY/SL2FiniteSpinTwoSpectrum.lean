import AdS5CFT4.SUSY.SL2FiniteSpinTwoPrimary
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Invariant primary trace sector from six true color
polynomials. The four primary combinations' intertwining
matrix gives the physical finite-rank spectral polynomial
on their independent span. Independence is proven separately;
no false assertion of four states at rank 2 or 3. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SL2Finite
set_option backward.isDefEq.respectTransparency false
lemma V_sub{K N:ℕ}(a b c d:Fin K)(P Q:Poly K N):
 V a b c d (P-Q)=V a b c d P-V a b c d Q:=by
 obtain ⟨L,e⟩:=physical_vertex_linear (N:=N) a b c d
 simp only [←e,map_sub]
lemma H_sub{K N:ℕ}(P Q:Poly K N):H (P-Q)=H P-H Q:=by
 simp only [H,V_sub,smul_sub,Finset.sum_sub_distrib]
lemma H_add{K N:ℕ}(P Q:Poly K N):H (P+Q)=H P+H Q:=by
 have Vadd(a b c d:Fin K):V a b c d (P+Q)=V a b c d P+V a b c d Q:=by
  obtain ⟨L,e⟩:=physical_vertex_linear (N:=N) a b c d
  simp only [←e,map_add]
 simp only [H,Vadd,smul_add,Finset.sum_add_distrib]
lemma H_smul{K N:ℕ}(a:ℂ)(P:Poly K N):H (a • P)=a • H P:=by
 have Vs(i j k l:Fin K):V i j k l (a • P)=a • V i j k l P:=by
  obtain ⟨L,e⟩:=physical_vertex_linear (N:=N) i j k l
  simp only [←e,map_smul]
 simp only [H,Vs,smul_smul,Finset.smul_sum]
 simp only [mul_assoc,mul_left_comm,mul_comm]
def Hlin(K N:ℕ):Poly K N→ₗ[ℂ]Poly K N where
 toFun:=H
 map_add':=H_add
 map_smul':=H_smul
theorem H_P1{N:ℕ}(hN:0<N):H (P1 N)=
 (4:ℂ) • P1 N-(2:ℂ) • P2 N+(2/(N:ℂ)) • (P3 N-P4 N):=by
 simp only [P1,P2,P3,P4,H_sub,H_SA hN,H_SB hN]
 module
theorem H_P2{N:ℕ}(hN:0<N):H (P2 N)=
 -(2:ℂ) • P1 N+(6:ℂ) • P2 N-(6/(N:ℂ)) • P3 N-(4/(N:ℂ)) • P4 N:=by
 simp only [P1,P2,P3,P4,H_sub,H_SB hN,H_SC hN]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>field_simp [E]<;>ring
theorem H_P3{N:ℕ}(hN:0<N):H (P3 N)=
 (6:ℂ) • P3 N-(12/(N:ℂ)) • P2 N:=by
 simp only [P1,P2,P3,P4,H_sub,H_DA hN,H_DB hN]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>field_simp [E]<;>ring
theorem H_P4{N:ℕ}(hN:0<N):H (P4 N)=
 -(4:ℂ) • P3 N+(8/(N:ℂ)) • P2 N:=by
 simp only [P1,P2,P3,P4,H_sub,H_DB hN,H_DC hN,sub_zero]
 module
def states(N:ℕ):Fin 4→Poly 3 N:=![P1 N,P2 N,P3 N,P4 N]
def spanRead(N:ℕ)(v:Fin 4→ℂ):Poly 3 N:=∑i,v i • states N i
def mix(n:ℂ):Matrix (Fin 4) (Fin 4) ℂ:=
 !![4,-2,0,0;-2,6,-12/n,8/n;2/n,-6/n,6,-4;-2/n,-4/n,0,0]
theorem genuine_column{N:ℕ}(hN:0<N)(j:Fin 4):
 H (states N j)=spanRead N (fun i=>mix (N:ℂ) i j):=by
 fin_cases j <;>simp [states,spanRead,mix,Fin.sum_univ_four,H_P1 hN,H_P2 hN,H_P3 hN,H_P4 hN] <;>module
theorem mix_intertwine{N:ℕ}(hN:0<N)(v:Fin 4→ℂ):
 H (spanRead N v)=spanRead N (mix (N:ℂ) *ᵥ v):=by
 unfold spanRead
 change Hlin 3 N _=_
 rw [map_sum]
 simp only [map_smul]
 change (∑j:Fin 4,v j • H (states N j))=_
 simp_rw [genuine_column hN,spanRead,Matrix.mulVec, dotProduct,Finset.smul_sum,Finset.sum_smul,smul_smul]
 rw [Finset.sum_comm]
 simp only [mul_comm]
theorem primary_matrix_det(n x:ℂ)(hn:n≠0):
 Matrix.det (x • (1:Matrix (Fin 4) (Fin 4) ℂ)-mix n)=
 x*(x^3-16*x^2+(80-40/n^2)*x-120+80/n^2):=by
 rw [Matrix.det_succ_row_zero]
 norm_num [mix,Matrix.det_fin_three,Fin.sum_univ_four,Fin.succAbove,Matrix.submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply]
 field_simp [hn]
 ring
#print axioms genuine_column
#print axioms mix_intertwine
#print axioms primary_matrix_det
end AdS5CFT4.SUSY.SL2Finite
