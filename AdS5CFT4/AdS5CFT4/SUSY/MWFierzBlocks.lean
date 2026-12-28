import AdS5CFT4.SUSY.ClassicalSYMChargeConjugation
import AdS5CFT4.SUSY.SchurMajoranaChiralGamma

/-! The fundamental ten-dimensional MW Fierz tensor is tested
in the actual previously calibrated Lorentz Clifford representation.
Exploit its literal 4×4 tensor-product factors. This avoids a
16^4 component expansion. Here positive chiral CΓ is split into
the two genuine skew 4-spinor forms and five-vector factors;
the next leaf must verify their actual completeness independently.
The metric is the same mostly-plus signature as ClassicalSYM. -/
noncomputable section
open Matrix BigOperators
open scoped Kronecker
namespace AdS5CFT4.SUSY.MWFierz
open IIBSpin ClassicalSYM SchurKK

def JA:M:=ga 2*ga 4
def JS:M:=τ 1*τ 3*τ 4
def cLeft:M16:= -bLeft*aK (ga 0)
lemma ga_cycle:ga 0*ga 2*ga 4*ga 0= -JA:=by
 have A:ga 4*ga 0= -(ga 0*ga 4):=by
  have H:=ga_cliff 4 0
  norm_num at H
  exact eq_neg_of_add_eq_zero_left H
 have B:ga 2*ga 0= -(ga 0*ga 2):=by
  have H:=ga_cliff 2 0
  norm_num at H
  exact eq_neg_of_add_eq_zero_left H
 have C:ga 0*ga 0= -1:=by
  unfold ga
  norm_num [scaleA,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,gamma_square]
 unfold JA
 calc
  _=ga 0*ga 2*(ga 4*ga 0):=by noncomm_ring
  _= -(ga 0*(ga 2*ga 0)*ga 4):=by rw [A];noncomm_ring
  _=(ga 0*ga 0)*(ga 2*ga 4):=by rw [B];noncomm_ring
  _=_:=by rw [C,neg_mul,one_mul]

lemma bLeft_factor:bLeft=(-Complex.I) • (sK JS*aK (ga 0*ga 2*ga 4)):=by
 unfold bLeft JS
 rw [mul_smul_comm,smul_mul_assoc]
 apply congrArg (fun Z:M16=> (-Complex.I) • Z)
 calc
  _=((aK (ga 0*ga 2)*aK (ga 4))*sK (τ 1))*sK (τ 3*τ 4):=by noncomm_ring
  _=aK (ga 0*ga 2*ga 4)*sK (τ 1*(τ 3*τ 4)):=by rw [aK_mul,mul_assoc,sK_mul]
  _=sK (τ 1*(τ 3*τ 4))*aK (ga 0*ga 2*ga 4):=crossK _ _
  _=_:=by simp only [mul_assoc]
lemma cLeft_factor:cLeft=(-Complex.I) • (sK JS*aK JA):=by
 unfold cLeft
 rw [bLeft_factor,neg_smul,neg_neg,smul_mul_assoc,mul_assoc,aK_mul,ga_cycle]
 rw [show -JA=(-1:ℂ) • JA by simp,aK_smul,mul_smul_comm,smul_smul,mul_neg,mul_one]

lemma charge_blocks:chargeC=fromBlocks 0 cLeft (-cLeft) 0:=by
 unfold chargeC realH timeIdx
 rw [majorana_blocks]
 change fromBlocks bLeft 0 0 (-bLeft)*(-(oddA (ga 0)))=_
 simp [oddA,Matrix.fromBlocks_neg,Matrix.fromBlocks_multiply,cLeft,neg_mul,mul_neg]

lemma pairK(A B:M):sK A*aK B=A ⊗ₖ B:=by
 rw [sK,aK,←Matrix.mul_kronecker_mul,mul_one,one_mul]
def read(i:I10)(a b:S16):ℂ:=(chargeC*g10 i) (.inl a) (.inl b)
lemma readA(i:Fin 5)(a b:S16):read (.inl i) a b=
 (-Complex.I)*(JS a.1 b.1*(JA*ga i) a.2 b.2):=by
 unfold read
 rw [charge_blocks]
 change (fromBlocks 0 cLeft (-cLeft) 0 * oddA (ga i)) (.inl a) (.inl b)=_
 rw [oddA,Matrix.fromBlocks_multiply,Matrix.fromBlocks_apply₁₁,zero_mul,zero_add,cLeft_factor,smul_mul_assoc,mul_assoc,aK_mul,pairK]
 simp [Matrix.smul_apply,Matrix.kronecker_apply,smul_eq_mul]
lemma readS(i:Fin 5)(a b:S16):read (.inr i) a b=
 -( (JS*τ i) a.1 b.1*JA a.2 b.2):=by
 unfold read
 rw [charge_blocks]
 change (fromBlocks 0 cLeft (-cLeft) 0 * oddS (τ i)) (.inl a) (.inl b)=_
 rw [oddS,Matrix.fromBlocks_multiply,Matrix.fromBlocks_apply₁₁,zero_mul,zero_add,cLeft_factor,
     smul_mul_assoc,mul_smul_comm,smul_smul,neg_mul_neg,Complex.I_mul_I,neg_one_smul]
 rw [mul_assoc,crossK,←mul_assoc,sK_mul,pairK]
 simp [Matrix.neg_apply,Matrix.kronecker_apply]

#print axioms cLeft_factor
#print axioms readA
#print axioms readS
end AdS5CFT4.SUSY.MWFierz
