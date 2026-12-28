import AdS5CFT4.SUSY.SchurIIBTenGamma

/-! Actual Euclidean SO(8) light-cone Clifford and SO(9) massive
little-group extension. Two commuting tensor copies of the
already checked four-complex-component Euclidean matrices generate
the eight transverse real Clifford directions. The ninth matrix
is their two chirality factors, not an extra oscillator mode.
This is free flat-space IIB spin representation data, not an
AdS interacting GS quantization. -/
noncomputable section
open Matrix
open scoped Kronecker
namespace AdS5CFT4.Protected.IIBMassive
open AdS5CFT4.SUSY.SchurKK
open AdS5CFT4.SUSY.IIBSpin (S16 M16 aK sK aK_mul sK_mul aK_one sK_one aK_add sK_add aK_smul sK_smul aK_zero sK_zero crossK)
abbrev I8:=Fin 4⊕Fin 4

def gamma8(i:I8):M16:=Sum.elim (fun a=>aK (Γ a.succ)) (fun b=>sK (Γ b.succ)*aK (Γ 0)) i
def ninth:M16:=sK (Γ 0)*aK (Γ 0)

lemma right_product5(i j:Fin 5):
 (sK (Γ i)*aK (Γ 0))*(sK (Γ j)*aK (Γ 0))=sK (Γ i*Γ j):=by
 calc _=sK (Γ i)*(aK (Γ 0)*sK (Γ j))*aK (Γ 0):=by noncomm_ring
      _=sK (Γ i)*sK (Γ j)*(aK (Γ 0)*aK (Γ 0)):=by rw [crossK];noncomm_ring
      _=_:=by rw [sK_mul,aK_mul,gamma_square,aK_one,mul_one]
lemma right_product(i j:Fin 4):
 (sK (Γ i.succ)*aK (Γ 0))*(sK (Γ j.succ)*aK (Γ 0))=sK (Γ i.succ*Γ j.succ):=right_product5 _ _

lemma mixed8(i j:Fin 4):
 aK (Γ i.succ)*(sK (Γ j.succ)*aK (Γ 0))+(sK (Γ j.succ)*aK (Γ 0))*aK (Γ i.succ)=0:=by
 rw [←mul_assoc,crossK,mul_assoc,mul_assoc,←mul_add,aK_mul,aK_mul,←aK_add,gamma_cliff]
 simp [Fin.succ_ne_zero,aK_zero]

theorem cliff8(i j:I8):gamma8 i*gamma8 j+gamma8 j*gamma8 i=if i=j then (2:ℂ) • (1:M16) else 0:=by
 rcases i with i|i <;>rcases j with j|j
 · simp only [gamma8,Sum.elim_inl,Sum.inl.injEq,aK_mul,←aK_add,gamma_cliff,Fin.succ_inj]
   split_ifs <;>simp [aK_smul,aK_one,aK_zero]
 · simpa [gamma8] using mixed8 i j
 · simpa [gamma8,add_comm] using mixed8 j i
 · simp only [gamma8,Sum.elim_inr,Sum.inr.injEq,right_product,←sK_add,gamma_cliff,Fin.succ_inj]
   split_ifs <;>simp [sK_smul,sK_one,sK_zero]

theorem square8(i:I8):gamma8 i*gamma8 i=1:=by
 rcases i with i|i
 · simp [gamma8,aK_mul,gamma_square,aK_one]
 · simp [gamma8,right_product,gamma_square,sK_one]

theorem ninth_square:ninth*ninth=1:=by rw [ninth,right_product5,gamma_square,sK_one]
theorem ninth_anticomm(i:I8):ninth*gamma8 i+gamma8 i*ninth=0:=by
 rcases i with i|i
 · unfold ninth gamma8
   simp only [Sum.elim_inl]
   rw [←mul_assoc (aK (Γ i.succ)),crossK,mul_assoc,mul_assoc,←mul_add,aK_mul,aK_mul,←aK_add,gamma_cliff]
   simp [Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero i),aK_zero]
 · unfold gamma8 ninth
   simp only [Sum.elim_inr,right_product5,←sK_add,gamma_cliff]
   simp [Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero i),sK_zero]

lemma hermitian4(i:Fin 5):(Γ i)ᴴ=Γ i:=by
 fin_cases i <;>ext a b <;>rcases a with a|a <;>rcases b with b|b <;>fin_cases a <;>fin_cases b <;>
 norm_num [Γ,radial,off,fourth,sig,AdS5CFT4.SUSY.pauli,Matrix.fromBlocks,Matrix.conjTranspose_apply,Complex.I_mul_I]
lemma aK_star(A:Mat):(aK A)ᴴ=aK Aᴴ:=by simp [aK,Matrix.conjTranspose_kronecker]
lemma sK_star(A:Mat):(sK A)ᴴ=sK Aᴴ:=by simp [sK,Matrix.conjTranspose_kronecker]
theorem hermitian8(i:I8):(gamma8 i)ᴴ=gamma8 i:=by
 rcases i with i|i
 · simp [gamma8,aK_star,hermitian4]
 · simp only [gamma8,Sum.elim_inr,conjTranspose_mul,sK_star,aK_star,hermitian4,crossK]
theorem hermitian9:ninthᴴ=ninth:=by simp only [ninth,conjTranspose_mul,aK_star,sK_star,hermitian4,crossK]

#print axioms cliff8
#print axioms ninth_anticomm
#print axioms hermitian8
end AdS5CFT4.Protected.IIBMassive
