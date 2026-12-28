import AdS5CFT4.SUSY.DyonFields
/-! Positive spinor Gram of the actual selected magnetic
dyon/monopole supersymmetry variation. The needed Hermitian
spatial gamma factors are read from the calibrated local
4x4 gamma and ten-dimensional product coframe; the physical
time-like factor is not treated as Hermitian. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.Dyon
open SchurKK
open scoped Matrix Kronecker
lemma base_gamma_hermitian(i:Fin 5):(Γ i)ᴴ=Γ i:=by
 fin_cases i <;>ext a b <;>rcases a with a|a <;>rcases b with b|b <;>fin_cases a <;>fin_cases b <;>
 norm_num [Γ,radial,off,fourth,sig,pauli,Matrix.fromBlocks,Matrix.conjTranspose_apply,Complex.I_mul_I]
lemma ga_spatial_hermitian(i:Fin 5)(hi:i≠0):(ga i)ᴴ=ga i:=by
 unfold ga scaleA
 simp [hi,base_gamma_hermitian]
lemma tau0_hermitian:(τ 0)ᴴ=τ 0:=by
 rw [show (0:Fin 5)=(0:Fin 4).castSucc from rfl,τ_cast]
 rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,base_gamma_hermitian,base_gamma_hermitian,
    gamma_anti (Fin.succ_ne_zero (0:Fin 4)),show star Complex.I= -Complex.I by simp,neg_smul,smul_neg,neg_neg]
lemma oddA_hermitian(A:M)(h:Aᴴ=A):(oddA A)ᴴ=oddA A:=by
 unfold oddA
 rw [Matrix.fromBlocks_conjTranspose]
 simp [aK,Matrix.conjTranspose_kronecker,h]
lemma oddS_hermitian(A:M)(h:Aᴴ=A):(oddS A)ᴴ=oddS A:=by
 unfold oddS
 rw [Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_smul,Matrix.conjTranspose_smul]
 simp [sK,Matrix.conjTranspose_kronecker,h,Complex.star_def]
lemma spatial_hermitian(i:Fin 3):(spatialΓ i)ᴴ=spatialΓ i:=by
 fin_cases i
 · exact oddA_hermitian _ (ga_spatial_hermitian 1 (by decide))
 · exact oddA_hermitian _ (ga_spatial_hermitian 2 (by decide))
 · exact oddA_hermitian _ (ga_spatial_hermitian 3 (by decide))
lemma h_hermitian:Hᴴ=H:=oddS_hermitian _ tau0_hermitian
lemma spatial_anti_h(i:Fin 3):H*spatialΓ i= -(spatialΓ i*H):=by
 fin_cases i
 · exact dg_anti 4 1 (by decide)
 · exact dg_anti 4 2 (by decide)
 · exact dg_anti 4 3 (by decide)
def spIndex(i:Fin 3):Fin 6:=⟨i.val+1,by omega⟩
lemma spIndex_nonzero(i:Fin 3):spIndex i≠0:=by
 intro E
 have e:=congrArg Fin.val E
 change i.val+1=0 at e; omega
lemma spIndex_inj:Function.Injective spIndex:=by
 intro i j h
 apply Fin.ext
 have e:=congrArg Fin.val h
 change i.val+1=j.val+1 at e;omega
lemma spatial_read(i:Fin 3):spatialΓ i=dg (spIndex i):=by fin_cases i <;>rfl
lemma spatial_cliff(i j:Fin 3):
 spatialΓ i*spatialΓ j+spatialΓ j*spatialΓ i=(if i=j then (2:ℂ) else 0) • (1:M32):=by
 rw [spatial_read i,spatial_read j]
 by_cases h:i=j
 · subst j
   rw [if_pos rfl,spaceSq _ (spIndex_nonzero i),two_smul]
 · rw [if_neg h,dg_anti _ _ (fun e=>h (spIndex_inj e)),neg_add_cancel,zero_smul]
def monopoleSpin(i:Fin 3):M32:=spatialΓ i*H
lemma monopoleSpin_adj(i:Fin 3):(monopoleSpin i)ᴴ= -monopoleSpin i:=by
 unfold monopoleSpin
 rw [Matrix.conjTranspose_mul,h_hermitian,spatial_hermitian,spatial_anti_h]
lemma monopoleSpin_mult(i j:Fin 3):(monopoleSpin i)ᴴ*monopoleSpin j=spatialΓ i*spatialΓ j:=by
 rw [monopoleSpin_adj]
 unfold monopoleSpin
 calc
  _= -(spatialΓ i*(H*spatialΓ j)*H):=by noncomm_ring
  _=spatialΓ i*spatialΓ j:=by
   rw [spatial_anti_h,Matrix.mul_neg,Matrix.neg_mul,neg_neg,Matrix.mul_assoc,Matrix.mul_assoc,
     spaceSq 4 (by decide),Matrix.mul_one]
def magneticGrad(w:Fin 3→ℝ):M32:=∑i:Fin 3,(w i:ℂ) • monopoleSpin i
lemma magneticGrad_gram(w:Fin 3→ℝ):
 (magneticGrad w)ᴴ*magneticGrad w=(∑i:Fin 3,(w i:ℂ)^2) • (1:M32):=by
 unfold magneticGrad
 simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,monopoleSpin_mult,Finset.smul_sum,smul_smul]
 let X:=∑i:Fin 3,∑j:Fin 3,((w i:ℂ)*(w j:ℂ)) • (spatialΓ i*spatialΓ j)
 have E:(∑j:Fin 3,∑i:Fin 3,((w i:ℂ)*(w j:ℂ)) • (spatialΓ i*spatialΓ j))=X:=Finset.sum_comm
 have W:(∑j:Fin 3,∑i:Fin 3,((w j:ℂ)*(w i:ℂ)) • (spatialΓ i*spatialΓ j))=X:=by
  rw [←E]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  rw [mul_comm (w j:ℂ)]
 rw [W]
 have F:X=∑i:Fin 3,∑j:Fin 3,((w i:ℂ)*(w j:ℂ)) • (spatialΓ j*spatialΓ i):=by
  unfold X
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  rw [mul_comm (w i:ℂ)]
 have Q:X+X=(2:ℂ) • ((∑i:Fin 3,(w i:ℂ)^2) • (1:M32)):=by
  nth_rw 2 [F]
  dsimp only [X]
  simp only [←Finset.sum_add_distrib,←smul_add,spatial_cliff,smul_ite,zero_smul,smul_zero,smul_smul]
  rw [Finset.mul_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl];congr 1 <;>ring
  · intro j _ hj;rw [if_neg hj.symm,mul_zero,zero_smul]
  · intro h;exact False.elim (h (Finset.mem_univ i))
 have J:(2:ℂ) • (X-(∑i:Fin 3,(w i:ℂ)^2) • (1:M32))=0:=by
  calc
   _= X+X-(2:ℂ) • ((∑i:Fin 3,(w i:ℂ)^2) • (1:M32)):=by module
   _=0:=sub_eq_zero.mpr Q
 exact sub_eq_zero.mp ((smul_eq_zero.mp J).resolve_left (by norm_num))
#print axioms spatial_hermitian
#print axioms monopoleSpin_mult
#print axioms magneticGrad_gram
end AdS5CFT4.SUSY.IIBSpin.Dyon
