import AdS5CFT4.SUSY.ClassicalSYMChargeConjugation

/-! Matrix part of the exact classical SYM gauge-field
supercharge anticommutator. The reversed triple Γ terms cancel
as a consequence of the measured Majorana transpose relation;
the remaining metric contractions are the vector bilinear.
This is not a full ten-dimensional Fierz theorem. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.ClassicalSYM
open IIBSpin

def metric(i j:I10):ℂ:=if i=j then sig10 i else 0
lemma metric_cliff(i j:I10):
 g10 i*g10 j+g10 j*g10 i=(2*metric i j) • (1:M32):=by
 rw [cliff10,metric]
 split_ifs <;> simp

theorem cliff_triple(i j k:I10):
 g10 i*g10 j*g10 k+g10 k*g10 j*g10 i=
 (2*metric i j) • g10 k-(2*metric i k) • g10 j+(2*metric j k) • g10 i:=by
 calc
  _=(g10 i*g10 j+g10 j*g10 i)*g10 k-
      g10 j*(g10 i*g10 k+g10 k*g10 i)+
      (g10 j*g10 k+g10 k*g10 j)*g10 i:=by noncomm_ring
  _=_:=by simp [metric_cliff,smul_mul_assoc,mul_smul_comm]

lemma single_symm(i:I10):(chargeC*g10 i)ᵀ=chargeC*g10 i:=by
 rw [Matrix.transpose_mul,charge_skew,mul_neg,charge_intertwine,neg_neg]
lemma triple_reverse(i j k:I10):(chargeC*g10 i*g10 j*g10 k)ᵀ=chargeC*g10 k*g10 j*g10 i:=by
 calc
  _=(g10 k)ᵀ*((g10 j)ᵀ*((g10 i)ᵀ*chargeCᵀ)):=by simp only [Matrix.transpose_mul]
  _=(g10 k)ᵀ*((g10 j)ᵀ*(chargeC*g10 i)):=by rw [charge_skew,mul_neg,charge_intertwine,neg_neg]
  _=(g10 k)ᵀ*(-(chargeC*g10 j)*g10 i):=by rw [show (g10 j)ᵀ*(chargeC*g10 i)=((g10 j)ᵀ*chargeC)*g10 i by noncomm_ring,charge_intertwine]
  _=-((g10 k)ᵀ*chargeC*g10 j*g10 i):=by noncomm_ring
  _=_:=by rw [charge_intertwine,neg_mul,neg_mul,neg_neg]

def bil(u v:V32)(A:M32):ℂ:=u ⬝ᵥ (A *ᵥ v)
def vectorBil(u v:V32)(i:I10):ℂ:=bil u v (chargeC*g10 i)
lemma bil_swap(u v:V32)(A:M32):bil v u A=bil u v Aᵀ:=
 (Matrix.dotProduct_transpose_mulVec A u v).symm
lemma bil_add(u v:V32)(A B:M32):bil u v (A+B)=bil u v A+bil u v B:=by
 simp [bil,Matrix.add_mulVec,dotProduct_add]
lemma bil_sub(u v:V32)(A B:M32):bil u v (A-B)=bil u v A-bil u v B:=by
 simp [bil,Matrix.sub_mulVec,dotProduct_sub]
lemma bil_smul(u v:V32)(c:ℂ)(A:M32):bil u v (c • A)=c*bil u v A:=by
 simp [bil,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,mul_comm]
theorem vector_symm(u v:V32)(i:I10):vectorBil v u i=vectorBil u v i:=by
 rw [vectorBil,bil_swap,single_symm]
 rfl
theorem triple_symm(u v:V32)(i j k:I10):
 bil u v (chargeC*g10 i*g10 j*g10 k)+bil v u (chargeC*g10 i*g10 j*g10 k)=
 2*metric i j*vectorBil u v k-2*metric i k*vectorBil u v j+2*metric j k*vectorBil u v i:=by
 rw [bil_swap u v,triple_reverse,←bil_add,show chargeC*g10 i*g10 j*g10 k+chargeC*g10 k*g10 j*g10 i=
   chargeC*(g10 i*g10 j*g10 k+g10 k*g10 j*g10 i) by noncomm_ring,cliff_triple]
 simp [mul_add,mul_sub,mul_smul_comm,bil_add,bil_sub,bil_smul,vectorBil]

def isMW(v:V32):Prop:=majoranaC v=v∧chirality *ᵥ v=v

lemma MW_even(u:V32)(h:isMW u)(i j:I10):isMW ((g10 i*g10 j) *ᵥ u):=by
 constructor
 · rw [←Matrix.mulVec_mulVec,Majorana_Clifford,Majorana_Clifford,h.1]
 · rw [Matrix.mulVec_mulVec]
   have E:chirality*(g10 i*g10 j)=(g10 i*g10 j)*chirality:=by
    rw [←mul_assoc,chirality_anti10,neg_mul,mul_assoc,chirality_anti10,mul_neg,neg_neg,←mul_assoc]
   rw [E,←Matrix.mulVec_mulVec,h.2]

#print axioms cliff_triple
#print axioms triple_symm
#print axioms MW_even
end AdS5CFT4.SUSY.ClassicalSYM
