import AdS5CFT4.SUSY.F1OSpGenerators
/-! Exact block structure of the noncompact even twistor factor.
Its allowed matrices contain only an anti-Hermitian 2×2 block
and one complex scalar, distinguishing so*(4) from sp(4,R).
Sphere blocks instead satisfy the compact quaternionic equation. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.F1OSp
open SchurKK

def eps2:Bispinor:=(-Complex.I) • sig 1
lemma JAblock:JA=fromBlocks 0 eps2 eps2 0:=by
 unfold JA ga scaleA Γ eps2 off
 simp [Matrix.fromBlocks_smul]
lemma eps2_entries:eps2=!![0,-1;1,0]:=by
 ext i j;fin_cases i <;>fin_cases j <;>
 norm_num [eps2,sig,pauli,Complex.I_mul_I]
lemma eps2_sq:eps2*eps2= -1:=by
 rw [eps2_entries]
 ext i j;fin_cases i <;>fin_cases j <;>
 norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
lemma Hblock:diracH=fromBlocks (1:Bispinor) 0 0 (-1):=rfl
lemma scalar_from_eps(Q:Bispinor)(h:eps2*Qᵀ=Q*eps2):Q=Q 0 0 • (1:Bispinor):=by
 have h01:=congrArg (fun X:Bispinor=>X 0 0) h
 have h10:=congrArg (fun X:Bispinor=>X 1 1) h
 have he:=congrArg (fun X:Bispinor=>X 0 1) h
 rw [eps2_entries] at h01 h10 he
 norm_num [Matrix.mul_apply,Fin.sum_univ_two] at h01 h10 he
 have E01:Q 0 1=0:=by linear_combination h01/(-2)
 have E10:Q 1 0=0:=by linear_combination h10/2
 ext i j;fin_cases i <;>fin_cases j <;>
 simp [Matrix.one_apply,E01,E10] <;>linear_combination -he

theorem twistor_block_exact(P Q R S:Bispinor)(E:M)
 (h:evenCond (fromBlocks P Q R S) E):
 Pᴴ+P=0 ∧ Q=Q 0 0 • (1:Bispinor) ∧ R=Qᴴ ∧ S= -(eps2*mbar P*eps2):=by
 have W:=h.2.2.1
 simp only [Hblock,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,
   Matrix.mul_one,Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_neg,Matrix.neg_mul,
   zero_add,add_zero,Matrix.fromBlocks_add] at W
 have Rq:Qᴴ=R:=by
  have H:=congrArg Matrix.toBlocks₂₁ W
  change Qᴴ+ -R=0 at H
  simpa using eq_neg_of_add_eq_zero_left H
 have PP:Pᴴ+P=0:=by
  have H:=congrArg Matrix.toBlocks₁₁ W
  exact H
 have C:=h.1
 unfold carry at C
 simp only [JAblock,mbar_blocks,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
   zero_add,add_zero,Matrix.fromBlocks_inj] at C
 have E1:eps2*mbar R=Q*eps2:=C.1
 have E2:eps2*mbar P=S*eps2:=C.2.2.1
 have F:mbar Qᴴ=Qᵀ:=by ext i j;change star (star (Q j i))=Q j i;simp
 rw [←Rq,F] at E1
 have Z:=congrArg (fun X:Bispinor=>X*eps2) E2
 rw [mul_assoc S,eps2_sq,mul_neg,mul_one] at Z
 exact ⟨PP,scalar_from_eps Q E1,Rq.symm,neg_eq_iff_eq_neg.mp Z.symm⟩

theorem twistor_form(A D:M)(h:evenCond A D):
 ∃P:Bispinor,∃q:ℂ,Pᴴ+P=0 ∧
 A=fromBlocks P (q • (1:Bispinor)) ((star q) • (1:Bispinor)) (-(eps2*mbar P*eps2)):=by
 let P:=A.toBlocks₁₁
 let Q:=A.toBlocks₁₂
 let R:=A.toBlocks₂₁
 let S:=A.toBlocks₂₂
 have H:fromBlocks P Q R S=A:=Matrix.fromBlocks_toBlocks A
 have G:evenCond (fromBlocks P Q R S) D:=H.symm ▸ h
 obtain ⟨hp,hq,hr,hs⟩:=twistor_block_exact P Q R S D G
 refine ⟨P,Q 0 0,hp,?_⟩
 calc
  _=fromBlocks P Q Qᴴ S:=by rw [←H,hr]
  _=fromBlocks P (Q 0 0 • (1:Bispinor)) (Q 0 0 • (1:Bispinor))ᴴ S:=by rw [←hq]
  _=_:=by rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,hs]

#print axioms twistor_block_exact
#print axioms twistor_form
end AdS5CFT4.SUSY.IIBSpin.F1OSp
