import AdS5CFT4.Protected.IIBFirstMassiveCliffordEight

/-! Four complex oscillator pairs from eight real GS zero modes.
The matrices obey CAR and are adjoints in the original sixteen-state
positive Hilbert metric. The identification of their Spin(8) triality
assignment with the GS zero-mode representation is physical input. -/
noncomputable section
namespace AdS5CFT4.Protected.IIBMassive
open Matrix
open AdS5CFT4.SUSY.IIBSpin (S16 M16)
open scoped Classical

def anti(A B:M16):M16:=A*B+B*A
lemma anti_expansion(A B C D:M16)(a b c d:ℂ):
 anti (a • A+b • B) (c • C+d • D)=
 (a*c) • anti A C+(a*d) • anti A D+(b*c) • anti B C+(b*d) • anti B D:=by
 unfold anti
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,smul_add,mul_comm c a,mul_comm c b,mul_comm d a,mul_comm d b]
 abel

def create0(j:Fin 4):M16:=(1/2:ℂ) • gamma8 (.inl j)+(-Complex.I/2) • gamma8 (.inr j)
def annihilate0(j:Fin 4):M16:=(1/2:ℂ) • gamma8 (.inl j)+(Complex.I/2) • gamma8 (.inr j)

lemma anti_cliff(i j:I8):anti (gamma8 i) (gamma8 j)=if i=j then (2:ℂ) • (1:M16) else 0:=cliff8 i j

theorem zeroCAR(i j:Fin 4):
 anti (annihilate0 i) (create0 j)=(if i=j then 1 else 0) ∧
 anti (annihilate0 i) (annihilate0 j)=0 ∧ anti (create0 i) (create0 j)=0:=by
 unfold create0 annihilate0
 repeat rw [anti_expansion]
 simp only [anti_cliff,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,if_false,smul_zero,zero_add,add_zero]
 by_cases E:i=j
 · simp [E,smul_smul,←add_smul,Complex.I_mul_I,div_mul_div_comm]
   norm_num [Complex.I_mul_I]
   all_goals try (apply congrArg (fun z:ℂ=>z • (1:M16))) <;>ring_nf <;>simp [Complex.I_mul_I]
 · simp [E]

theorem creation_adjoint(j:Fin 4):(create0 j)ᴴ=annihilate0 j:=by
 unfold create0 annihilate0
 rw [conjTranspose_add,conjTranspose_smul,conjTranspose_smul,hermitian8,hermitian8]
 congr 1 <;>simp

lemma create_squared(j:Fin 4):create0 j*create0 j=0:=by
 have H:anti (create0 j) (create0 j)=0:=(zeroCAR j j).2.2
 unfold anti at H
 have E:(2:ℂ) • (create0 j*create0 j)=0:=by simpa [two_smul] using H
 exact (smul_eq_zero.mp E).resolve_left (by norm_num)
lemma annihilate_squared(j:Fin 4):annihilate0 j*annihilate0 j=0:=by
 have H:anti (annihilate0 j) (annihilate0 j)=0:=(zeroCAR j j).2.1
 unfold anti at H
 have E:(2:ℂ) • (annihilate0 j*annihilate0 j)=0:=by simpa [two_smul] using H
 exact (smul_eq_zero.mp E).resolve_left (by norm_num)

def occupation(j:Fin 4):M16:=create0 j*annihilate0 j

theorem number_projector(j:Fin 4):occupation j*occupation j=occupation j:=by
 have C:annihilate0 j*create0 j=1-create0 j*annihilate0 j:=by
  have H:anti (annihilate0 j) (create0 j)=1:=by simpa using (zeroCAR j j).1
  unfold anti at H
  exact eq_sub_of_add_eq H
 unfold occupation
 rw [show create0 j*annihilate0 j*(create0 j*annihilate0 j)=create0 j*(annihilate0 j*create0 j)*annihilate0 j by noncomm_ring,C,mul_sub,sub_mul,mul_one]
 rw [←mul_assoc (create0 j) (create0 j),create_squared,zero_mul,zero_mul,sub_zero]

theorem number_hermitian(j:Fin 4):(occupation j)ᴴ=occupation j:=by
 unfold occupation
 rw [conjTranspose_mul,creation_adjoint,←creation_adjoint,conjTranspose_conjTranspose,creation_adjoint]

#print axioms zeroCAR
#print axioms creation_adjoint
#print axioms number_projector
#print axioms number_hermitian
end AdS5CFT4.Protected.IIBMassive
