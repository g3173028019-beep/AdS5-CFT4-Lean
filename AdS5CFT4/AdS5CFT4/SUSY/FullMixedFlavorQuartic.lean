import AdS5CFT4.SUSY.FullMixedFlavorLegs
import AdS5CFT4.SUSY.FullMixedGaussWord
import AdS5CFT4.SUSY.FullMixedPairRepresentation
/-! True graded generator acting on all four legs of the
original noncommutative normal-ordered vertex. The incoming
annihilator legs are dual and appear in reversed order.
Their signs are not the outgoing-pair signs by assumption. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open SL2Finite (Ix color)
open scoped Classical BigOperators

def spinEven {K L:ℕ} (h:LPair K L→LPair K L→ℂ) : Prop :=
  ∀u v,pairParity u≠pairParity v→h u v=0

def quadSign {K L:ℕ} (a b:Label K L) (u v:LPair K L) : ℂ :=
  legSign a b u.1*(legSign a b u.2*(legSign a b v.2*legSign a b v.1))

lemma quadSign_even {K L:ℕ} (a b:Label K L) (u v:LPair K L) (P:pairParity u=pairParity v) :
    quadSign a b u v=1 := by
  rcases u with ⟨u,w⟩
  rcases v with ⟨v,z⟩
  cases a <;> cases b <;> cases u <;> cases w <;> cases v <;> cases z <;>
    simp [quadSign,legSign,flavorSign,koszul,odd,pairParity] at P ⊢

lemma quadSign_last {K L:ℕ} (a b:Label K L) (u v:LPair K L) (P:pairParity u=pairParity v) :
    legSign a b u.1*(legSign a b u.2*legSign a b v.2)=legSign a b v.1 := by
  have H:=quadSign_even a b u v P
  unfold quadSign at H
  calc
    _=(legSign a b u.1*(legSign a b u.2*legSign a b v.2))*(legSign a b v.1*legSign a b v.1) := by rw [legSign_square,mul_one]
    _=(legSign a b u.1*(legSign a b u.2*(legSign a b v.2*legSign a b v.1)))*legSign a b v.1:=by ring
    _=_:=by rw [H,one_mul]

def vertexWord {K L N:ℕ} (u v:LPair K L) (r s p q:Ix N) : Op K L N :=
  create (u.1,r)*(create (u.2,s)*(remove (v.2,q)*remove (v.1,p)))

private lemma end_neg_smul {K L N:ℕ} (c:ℂ) (A:Op K L N) :
    (-c) • A=-(c • A) := by
  apply LinearMap.ext
  intro w
  simp only [LinearMap.smul_apply,LinearMap.neg_apply,neg_smul]

theorem actual_quartic_superComm {K L N:ℕ} (a b:Label K L) (u v:LPair K L) (r s p q:Ix N) :
    superComm (flavorE a b) (vertexWord u v r s p q) (quadSign a b u v)=
      (if b=u.1 then vertexWord (a,u.2) v r s p q else 0)+
      legSign a b u.1 • (if b=u.2 then vertexWord (u.1,a) v r s p q else 0)-
      (legSign a b u.1*(legSign a b u.2*legSign a b v.2)) • (if v.2=a then vertexWord u (v.1,b) r s p q else 0)-
      quadSign a b u v • (if v.1=a then vertexWord u (b,v.2) r s p q else 0) := by
  unfold vertexWord quadSign
  rw [superComm_mul,superComm_mul,superComm_mul,flavor_leg_create,flavor_leg_create,flavor_leg_remove,flavor_leg_remove]
  simp only [mul_add,mul_smul_comm,smul_add,smul_smul,neg_smul,mul_neg,neg_mul,
    smul_neg,smul_mul_assoc,ite_mul,mul_ite,zero_mul,mul_zero]
  have R:legSign a b u.1*(legSign a b u.2* -(legSign a b v.2))=-(legSign a b u.1*(legSign a b u.2*legSign a b v.2)) := by ring
  simp only [←mul_assoc] at R
  simp only [←mul_assoc] 
  try rw [R]
  try simp only [neg_smul,mul_neg,neg_mul]
  abel_nf
  simp only [neg_one_smul,one_smul,neg_smul]
  congr 1
  congr 1
  apply congrArg₂ (·+·) <;> exact end_neg_smul _ _

theorem actual_even_quartic_comm {K L N:ℕ} (a b:Label K L) (u v:LPair K L)
    (r s p q:Ix N) (P:pairParity u=pairParity v) :
    comm (flavorE a b) (vertexWord u v r s p q)=
      (if b=u.1 then vertexWord (a,u.2) v r s p q else 0)+
      legSign a b u.1 • (if b=u.2 then vertexWord (u.1,a) v r s p q else 0)-
      legSign a b v.1 • (if v.2=a then vertexWord u (v.1,b) r s p q else 0)-
      (if v.1=a then vertexWord u (b,v.2) r s p q else 0) := by
  have E:=actual_quartic_superComm a b u v r s p q
  rw [quadSign_even a b u v P,quadSign_last a b u v P,one_smul] at E
  simpa only [superComm,comm,one_smul] using E

#print axioms actual_quartic_superComm
#print axioms actual_even_quartic_comm
end AdS5CFT4.SUSY.FullMixed
