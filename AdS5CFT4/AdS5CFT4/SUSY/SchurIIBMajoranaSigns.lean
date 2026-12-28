import AdS5CFT4.SUSY.SchurIIBTenGamma
/-! Entrywise complex conjugation of the actual Lorentzian 32×32 IIB
Clifford representation. This is not Hermitian conjugation. The six
truly imaginary gamma directions are identified from actual Weyl
blocks, preparing a real Majorana structure without an assumed
Majorana basis. -/
noncomputable section
open Matrix BigOperators
open scoped Kronecker
namespace AdS5CFT4.SUSY.IIBSpin
open SchurKK
def mbar{n m:Type*}(A:Matrix n m ℂ):Matrix n m ℂ:=A.map (starRingEnd ℂ)
lemma mbar_mul{n m p:Type*}[Fintype m](A:Matrix n m ℂ)(B:Matrix m p ℂ):
 mbar (A*B)=mbar A*mbar B:=by
 unfold mbar
 exact Matrix.map_mul
lemma mbar_smul{n m:Type*}(z:ℂ)(A:Matrix n m ℂ):mbar (z • A)=star z • mbar A:=by
 ext i j
 simp [mbar,Matrix.smul_apply,smul_eq_mul,star_mul,mul_comm]
lemma mbar_neg{n m:Type*}(A:Matrix n m ℂ):mbar (-A)= -mbar A:=by
 ext i j;simp [mbar]
lemma mbar_one{n:Type*}[DecidableEq n]:mbar (1:Matrix n n ℂ)=1:=by
 ext i j;simp [mbar,Matrix.one_apply]
lemma mbar_invol{n m:Type*}(A:Matrix n m ℂ):mbar (mbar A)=A:=by
 ext i j;simp [mbar]
lemma mbar_blocks{n m:Type*}(A:Matrix n n ℂ)(B:Matrix n m ℂ)(C:Matrix m n ℂ)(D:Matrix m m ℂ):
 mbar (fromBlocks A B C D)=fromBlocks (mbar A) (mbar B) (mbar C) (mbar D):=by
 ext i j;rcases i with i|i<;>rcases j with j|j<;>rfl
lemma mbar_zero{n m:Type*}:mbar (0:Matrix n m ℂ)=0:=by ext i j;simp [mbar]
def sign4(i:Fin 5):ℂ:=if i=2∨i=4 then -1 else 1
theorem mbar_Γ(i:Fin 5):mbar (Γ i)=sign4 i • Γ i:=by
 fin_cases i<;>ext p q<;>rcases p with p|p<;>rcases q with q|q<;>
 fin_cases p<;>fin_cases q<;>
 norm_num [mbar,sign4,Γ,radial,off,fourth,sig,pauli,Matrix.one_apply,star_mul]
def signA(i:Fin 5):ℂ:=if i=0∨i=2∨i=4 then -1 else 1
theorem mbar_ga(i:Fin 5):mbar (ga i)=signA i • ga i:=by
 rw [ga,mbar_smul,mbar_Γ]
 fin_cases i<;>simp [ga,sign4,signA,scaleA,smul_smul,Complex.I_mul_I]
def signTau(i:Fin 5):ℂ:=if i=0∨i=2 then -1 else 1
theorem mbar_tau(i:Fin 5):mbar (τ i)=signTau i • τ i:=by
 fin_cases i
 · change mbar (τ (0:Fin 4).castSucc)=_
   rw [τ_cast,mbar_smul,mbar_mul,mbar_Γ,mbar_Γ]
   norm_num [signTau,sign4,smul_mul_assoc,mul_smul_comm,τ,smul_smul] <;>rfl
 · change mbar (τ (1:Fin 4).castSucc)=_
   rw [τ_cast,mbar_smul,mbar_mul,mbar_Γ,mbar_Γ]
   norm_num [signTau,sign4,smul_mul_assoc,mul_smul_comm,τ,smul_smul] <;>rfl
 · change mbar (τ (2:Fin 4).castSucc)=_
   rw [τ_cast,mbar_smul,mbar_mul,mbar_Γ,mbar_Γ]
   norm_num [signTau,sign4,smul_mul_assoc,mul_smul_comm,τ,smul_smul] <;>rfl
 · change mbar (τ (3:Fin 4).castSucc)=_
   rw [τ_cast,mbar_smul,mbar_mul,mbar_Γ,mbar_Γ]
   norm_num [signTau,sign4,smul_mul_assoc,mul_smul_comm,τ,smul_smul] <;>rfl
 · change mbar (τ (Fin.last 4))=_
   rw [τ_last,mbar_neg,mbar_Γ]
   norm_num [signTau,sign4,τ] <;>rfl
lemma mbar_aK(A:M):mbar (aK A)=aK (mbar A):=by
 ext ⟨i,j⟩ ⟨k,l⟩
 by_cases H:i=k<;>simp [mbar,aK,Matrix.kronecker_apply,Matrix.one_apply,H]
lemma mbar_sK(A:M):mbar (sK A)=sK (mbar A):=by
 ext ⟨i,j⟩ ⟨k,l⟩
 by_cases H:j=l<;>simp [mbar,sK,Matrix.kronecker_apply,Matrix.one_apply,H]
lemma oddA_smul(c:ℂ)(A:M):oddA (c • A)=c • oddA A:=by
 simp [oddA,aK_smul,Matrix.fromBlocks_smul]
lemma oddS_smul(c:ℂ)(A:M):oddS (c • A)=c • oddS A:=by
 unfold oddS
 simp only [sK_smul,Matrix.fromBlocks_smul,smul_zero,smul_smul,mul_comm]
lemma mbar_oddA(A:M):mbar (oddA A)=oddA (mbar A):=by
 simp [oddA,mbar_blocks,mbar_zero,mbar_aK]
lemma mbar_oddS(A:M):mbar (oddS A)= -(oddS (mbar A)):=by
 unfold oddS
 simp only [mbar_blocks,mbar_zero,mbar_smul,mbar_sK,Matrix.fromBlocks_neg]
 simp [smul_neg,neg_smul]
theorem actual_GA_sign(i:Fin 5):mbar (GA i)=signA i • GA i:=by
 rw [GA,mbar_oddA,mbar_ga,oddA_smul] <;>rfl
def signS(i:Fin 5):ℂ:=if i=1∨i=3∨i=4 then -1 else 1
theorem actual_GS_sign(i:Fin 5):mbar (GS i)=signS i • GS i:=by
 rw [GS,mbar_oddS,mbar_tau,oddS_smul,←neg_smul]
 have E: -signTau i=signS i:=by fin_cases i<;>norm_num [signTau,signS]
 rw [E] <;>rfl
lemma chirality_bar:mbar chirality=chirality:=by
 simp [chirality,mbar_blocks,mbar_one,mbar_zero,mbar_neg]
#print axioms mbar_Γ
#print axioms actual_GA_sign
#print axioms actual_GS_sign
#print axioms chirality_bar
end AdS5CFT4.SUSY.IIBSpin
