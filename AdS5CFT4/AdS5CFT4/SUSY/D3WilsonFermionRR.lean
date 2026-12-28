import AdS5CFT4.SUSY.D3WilsonFermionClifford
/-! Actual selfdual F5 source Clifford contraction in the
unit-radius D3 quadratic fermion derivative. The contraction
with the positive-chirality field is performed only *after*
multiplication by its pulled-back odd gamma. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.IIBSpin.WilsonFermion
lemma Jadd(A B:M32):Jf (A+B)=Jf A+Jf B:=by
 simp [Jf,Matrix.fromBlocks_add,neg_add,add_comm]
lemma va_sq:va*va= -(1:M32):=by
 rw [aVolume]
 simp [Matrix.fromBlocks_multiply,smul_mul_assoc,mul_smul_comm,smul_smul,
   Complex.I_mul_I,neg_one_smul,Matrix.fromBlocks_neg]
 ext i j;rcases i with i|i <;>rcases j with j|j <;>simp [Matrix.one_apply]
lemma vs_read:vs= -(va*chirality):=by
 rw [←volume_chirality,←mul_assoc,va_sq,neg_mul,Matrix.one_mul,neg_neg]
lemma V_comm(i:Fin 5):V*g i=g i*V:=by
 have H:va*GA i=GA i*va:=by
  rw [aVolume,GA,oddA]
  simp [Matrix.fromBlocks_multiply,smul_mul_assoc,mul_smul_comm]
 rw [V_read,neg_mul,mul_neg,g,GALower,mul_smul_comm,smul_mul_assoc,H]
def Pp:M64:=(1/2:ℂ) • (1+chi)
def Pm:M64:=(1/2:ℂ) • (1-chi)
local instance rrRing : Ring M64 := Matrix.instRing
local instance rrAlgebra : Algebra ℂ M64 := Matrix.instAlgebra
lemma chiPp:chi*Pp=Pp:=by
 unfold Pp;rw [mul_smul_comm,mul_add,Matrix.mul_one,chi2,add_comm]
lemma chiPm:chi*Pm= -Pm:=by
 unfold Pm;rw [mul_smul_comm,mul_sub,Matrix.mul_one,chi2,←smul_neg,neg_sub]
lemma oddPp(i:Fin 5):G i*Pp=Pm*G i:=by
 unfold Pp Pm
 rw [mul_smul_comm,smul_mul_assoc,mul_add,sub_mul,Matrix.one_mul,Matrix.mul_one,G_chi,sub_neg_eq_add]
def VJ:M64:=Jf V
lemma VJ_K:VJ=K*G 4:=by rw [VJ,K,G,JL,V]
lemma VJ_comm(i:Fin 5):VJ*G i=G i*VJ:=by rw [VJ,G,JL,LJ,V_comm]
lemma VJ_B:B*VJ=VJ*B:=by
 rw [VJ_K,←mul_assoc,B_K,neg_mul,mul_assoc,B_move 4]
 norm_num
 noncomm_ring
def RRslash:M64:=(4:ℂ) • Jf (va+vs)
theorem RRslash_read:RRslash=(-4:ℂ) • (VJ*(1-chi)):=by
 have E:Jf (va+vs)= -(VJ*(1-chi)):=by
  rw [Jadd,vs_read,Jneg,VJ,V_read,Jneg,mul_sub,Matrix.mul_one,neg_mul,chi,JL]
  module
 rw [RRslash,E]
 module
/-- Original 1/16 Γ(F5)Γ_a J in the source. On a positive
Weyl input the output after Γ_a is negative-chiral, so the
selfdual five-form supplies the factor two, not zero. -/
theorem rr_on_positive(i:Fin 5)(a:ℂ):
 ((1/16:ℂ) • (RRslash*(a • G i)))*Pp=(-a/2) • (VJ*G i*Pp):=by
 have E:(1-chi)*(G i*Pp)=(2:ℂ) • (G i*Pp):=by
  rw [sub_mul,Matrix.one_mul,oddPp,←mul_assoc,chiPm,neg_mul,sub_neg_eq_add,two_smul]
 calc
  _=((1/16:ℂ)*(-4)*a) • (VJ*((1-chi)*(G i*Pp))):=by
    rw [RRslash_read]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
    simp only [Matrix.mul_assoc]
    module
  _=_:=by rw [E,mul_smul_comm,smul_smul,←Matrix.mul_assoc];module
#print axioms RRslash_read
#print axioms rr_on_positive
#print axioms VJ_B
end AdS5CFT4.SUSY.IIBSpin.WilsonFermion
