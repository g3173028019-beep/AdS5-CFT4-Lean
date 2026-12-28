import AdS5CFT4.Localization.RankJumpD5Probe
import Mathlib.LinearAlgebra.Matrix.SchurComplement
/-! Actual selected transverse S5 normal of the magnetic D3--D5 interface.
Unit AdS radius; local orthonormal frames of unit AdS4 and unit S2.
At the calibrated graph its induced AdS4 block is cη, c=1+q^2.
Fixed flux q, and S2 sphere radius squared d=1−s x² where s=t².
Source for geometry/open radius: Fiol arXiv:1005.2133 §3.
At a Cartesian normal, S5 metric is (1−w²) gS2 + dw²/(1−w²).
No mixed gauge fluctuations; the external C4 pullback is unchanged. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankNormal
open Matrix BigOperators
abbrev Ix:=Fin 4⊕Fin 2
abbrev V:=Ix→ℝ
def c(q:ℝ):ℝ:=1+q^2
def d(s x:ℝ):ℝ:=1-s*x^2
def sg(i:Fin 4):ℝ:=if i=0 then -1 else 1
lemma sign_sq(i:Fin 4):sg i*sg i=1:=by unfold sg;split_ifs <;>norm_num
def base(q D:ℝ):Matrix Ix Ix ℝ:=
 fromBlocks (diagonal (fun i=>c q*sg i)) 0 0 !![D,-q;q,D]
def outer(p:V):Matrix Ix Ix ℝ:=replicateCol Unit p*replicateRow Unit p
def actual(q s x:ℝ)(p:V):Matrix Ix Ix ℝ:=
 base q (d s x)+(s/d s x) • outer p
def preimage(q D:ℝ)(p:V):V:=Sum.elim
 (fun i=> sg i*p (.inl i)/c q)
 ![(D*p (.inr 0)+q*p (.inr 1))/(D^2+q^2),
   (-q*p (.inr 0)+D*p (.inr 1))/(D^2+q^2)]
lemma cpos(q:ℝ):0<c q:=by unfold c;positivity
lemma preimage_correct(q D:ℝ)(p:V)(H:D^2+q^2≠0):
 base q D * replicateCol Unit (preimage q D p)=replicateCol Unit p:=by
 ext i j
 rcases i with i|i
 · simp [base,Matrix.mul_apply,Fintype.sum_sum_type,
     Matrix.diagonal_apply,preimage,Matrix.replicateCol_apply]
   field_simp [(cpos q).ne']
   linear_combination (p (.inl i))*sign_sq i
 · fin_cases i <;>
   simp [base,Matrix.mul_apply,Fintype.sum_sum_type,
     Fin.sum_univ_two,preimage,Matrix.replicateCol_apply] <;>
   field_simp [H] <;>ring
lemma factor(q s x:ℝ)(p:V)(H:(d s x)^2+q^2≠0):
 actual q s x p=base q (d s x)*
    (1+replicateCol Unit (fun i=>s/d s x*preimage q (d s x) p i)*replicateRow Unit p):=by
 unfold actual outer
 have E:replicateCol Unit (fun i=>s/d s x*preimage q (d s x) p i)=
     (s/d s x) • replicateCol Unit (preimage q (d s x) p):=rfl
 rw [E,mul_add,mul_one,Matrix.smul_mul,Matrix.mul_smul,←Matrix.mul_assoc,
   preimage_correct q (d s x) p H]
def aNorm(p:V):ℝ:=∑i:Fin 4,sg i*(p (.inl i))^2
def sNorm(p:V):ℝ:=(p (.inr 0))^2+(p (.inr 1))^2
lemma diag_contraction(q D:ℝ)(p:V)(H:D^2+q^2≠0):
 preimage q D p ⬝ᵥ p=aNorm p/c q+D*sNorm p/(D^2+q^2):=by
 unfold dotProduct preimage
 rw [Fintype.sum_sum_type]
 simp only [Sum.elim_inl,Sum.elim_inr,Fin.sum_univ_two,
   Matrix.cons_val_zero,Matrix.cons_val_one]
 have A:(∑i:Fin 4,sg i*p (.inl i)/c q*p (.inl i))=aNorm p/c q:=by
  unfold aNorm
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring
 rw [A]
 unfold sNorm
 field_simp [H,(cpos q).ne'] <;>ring
lemma base_det(q D:ℝ):(base q D).det= -(c q)^4*(D^2+q^2):=by
 unfold base
 rw [det_fromBlocks_zero₂₁,det_diagonal,det_fin_two]
 simp [sg,Fin.prod_univ_succ]
 ring
theorem original_determinant(q s x:ℝ)(p:V)(hp:d s x≠0)(H:(d s x)^2+q^2≠0):
 -(actual q s x p).det=(c q)^4*(((d s x)^2+q^2)*
    (1+s/d s x*aNorm p/c q)+s*sNorm p):=by
 rw [factor q s x p H,det_mul,base_det,det_one_add_replicateCol_mul_replicateRow]
 have E:(∑i:Ix,(fun i=>s/d s x*preimage q (d s x) p i) i*p i)=
     s/d s x*(preimage q (d s x) p ⬝ᵥ p):=by
  unfold dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;ring
 change -(-(c q)^4*((d s x)^2+q^2)*(1+_))=_
 rw [dotProduct_comm p,show (fun i=>s/d s x*preimage q (d s x) p i) ⬝ᵥ p= _ from E,
    diag_contraction q (d s x) p H]
 field_simp [hp,H,(cpos q).ne'] <;>ring
#print axioms original_determinant
end AdS5CFT4.SUSY.RankNormal
