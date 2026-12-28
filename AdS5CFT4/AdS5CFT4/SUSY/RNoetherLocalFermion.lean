import AdS5CFT4.SUSY.RNoetherYukawaVariation
/-! Actual local infinitesimal R-rotation of the fermion
kinetic/Yukawa first jet. The two constant terms cancel
because the genuine spin rotation is matched to the scalar
rotation. The term with the actual derivative of the
local parameter has the measured fermionic R-current
coefficient. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.RNoether
open IIBSpin AdS5CFT4.Gauge
variable {V:Type*}[AddCommGroup V][Module ℂ V]{N:ℕ}

lemma spinPair_left_comp(A G:M32)(P Q:OddSpin N V):
 spinPair A (spinAct G P) Q=spinPair (Gᵀ*A) P Q:=by
 rw [spinPair_swap A Q (spinAct G P),spinPair_comp,spinPair_swap _ P Q,
   neg_neg,Matrix.transpose_mul,Matrix.transpose_transpose]
lemma spinPair_addCoeff(A B:M32)(P Q:OddSpin N V):
 spinPair (A+B) P Q=spinPair A P Q+spinPair B P Q:=by
 unfold spinPair;simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib]
lemma constant_spin_rotation_pair(a b:ScalarLabel)(h:a≠b)(i:I10)(P Q:OddSpin N V):
 kineticPair (R:=ℂ) i (spinAct (spinRotation a b) P) Q+
 kineticPair (R:=ℂ) i P (spinAct (spinRotation a b) Q)=
 -spinPair (chargeC*rGamma a b i) P Q:=by
 unfold kineticPair
 rw [MWAction.kinetic_same,spinPair_left_comp,spinPair_comp,←spinPair_addCoeff,
  ←mul_assoc,rotation_charge a b h]
 have E:-(chargeC*spinRotation a b)*g10 i+chargeC*g10 i*spinRotation a b=
    -(chargeC*rGamma a b i):=by
  rw [←actual_spin_scalar_rotation a b h i]
  noncomm_ring
 rw [E,spinPair_negCoeff]

lemma constant_spin_sum(a b:ScalarLabel)(h:a≠b)(Φ:ScalarLabel→Colour N ℂ)(ψ:OddSpin N V)
 (D:FermionJet N V)(inner:∀j,D (intIndex j)=adjointOdd (Φ j) ψ):
 (∑i:I10,(kineticPair (R:=ℂ) i (spinAct (spinRotation a b) ψ) (D i)+
          kineticPair (R:=ℂ) i ψ (spinAct (spinRotation a b) (D i))))= -rSource a b Φ ψ:=by
 simp_rw [constant_spin_rotation_pair a b h,Finset.sum_neg_distrib]
 have E:=Equiv.sum_comp labelEquiv (fun i:Label=>spinPair (chargeC*rGamma a b (labelEquiv.symm i)) ψ (D (labelEquiv.symm i)))
 simp only [Equiv.symm_apply_apply] at E
 rw [E,Fintype.sum_sum_type]
 change -((∑μ:Space,spinPair (chargeC*rGamma a b (extIndex μ)) ψ (D (extIndex μ)))+
          (∑j:ScalarLabel,spinPair (chargeC*rGamma a b (intIndex j)) ψ (D (intIndex j))))=_
 have H(μ:Space):rGamma a b (extIndex μ)=0:=by simp [rGamma,ext_ne_int]
 simp_rw [H,mul_zero,show ∀Q:OddSpin N V,spinPair (0:M32) ψ Q=0 by intro Q;simp [spinPair],
          Finset.sum_const_zero,zero_add,inner]
 rw [sum_rotation_source a b h]

def parameterJet(dθ:Space→ℂ)(i:I10):ℂ:=Sum.elim dθ (fun _:ScalarLabel=>0) (labelEquiv i)
def spinLocalVariation(a b:ScalarLabel)(θ:ℂ)(ψ:OddSpin N V):OddSpin N V:=
 θ • spinAct (spinRotation a b) ψ
def covLocalVariation(a b:ScalarLabel)(θ:ℂ)(dθ:Space→ℂ)(B:Bosons N ℂ)
 (ψ:OddSpin N V)(D:FermionJet N V)(i:I10):OddSpin N V:=
 θ • spinAct (spinRotation a b) (D i)+
 parameterJet dθ i • spinAct (spinRotation a b) ψ+
 θ • adjointOdd (rot a b B (labelEquiv i)) ψ

def fermionLocalFirst(a b:ScalarLabel)(θ:ℂ)(dθ:Space→ℂ)(B:Bosons N ℂ)(ψ:OddSpin N V)(D:FermionJet N V):Grass ℂ V:=
 (-1/2:ℂ) • ∑i:I10,(kineticPair (R:=ℂ) i (spinLocalVariation a b θ ψ) (D i)+
  kineticPair (R:=ℂ) i ψ (covLocalVariation a b θ dθ B ψ D i))
lemma local_parameter_sum(a b:ScalarLabel)(dθ:Space→ℂ)(ψ:OddSpin N V):
 (-1/2:ℂ) • (∑i:I10,parameterJet dθ i • kineticPair (R:=ℂ) i ψ (spinAct (spinRotation a b) ψ))=
 ∑μ:Space,dθ μ • fermionCurrent a b ψ μ:=by
 have E:=Equiv.sum_comp labelEquiv (fun i:Label=>parameterJet dθ (labelEquiv.symm i) •
    kineticPair (R:=ℂ) (labelEquiv.symm i) ψ (spinAct (spinRotation a b) ψ))
 simp only [Equiv.symm_apply_apply] at E
 rw [E,Fintype.sum_sum_type]
 simp only [parameterJet,Equiv.apply_symm_apply,Sum.elim_inl,Sum.elim_inr,zero_smul,Finset.sum_const_zero,add_zero]
 rw [Finset.smul_sum]
 apply Finset.sum_congr rfl;intro μ _
 unfold fermionCurrent kineticPair
 rw [MWAction.kinetic_same,spinPair_comp,smul_smul,smul_smul,mul_comm]

theorem actual_fermion_local_rotation(a b:ScalarLabel)(h:a≠b)(θ:ℂ)(dθ:Space→ℂ)(B:Bosons N ℂ)
 (ψ:OddSpin N V)(D:FermionJet N V)(inner:∀j,D (intIndex j)=adjointOdd (B (.inr j)) ψ):
 fermionLocalFirst a b θ dθ B ψ D=∑μ:Space,dθ μ • fermionCurrent a b ψ μ:=by
 unfold fermionLocalFirst spinLocalVariation covLocalVariation
 simp only [kinetic_left_smul,kinetic_right_add,kinetic_right_smul]
 have E(i:I10):θ • kineticPair (R:=ℂ) i (spinAct (spinRotation a b) ψ) (D i)+
    (θ • kineticPair i ψ (spinAct (spinRotation a b) (D i))+
      parameterJet dθ i • kineticPair i ψ (spinAct (spinRotation a b) ψ)+
      θ • kineticPair i ψ (adjointOdd (rot a b B (labelEquiv i)) ψ))=
    θ • (kineticPair i (spinAct (spinRotation a b) ψ) (D i)+kineticPair i ψ (spinAct (spinRotation a b) (D i)))+
    θ • kineticPair i ψ (adjointOdd (rot a b B (labelEquiv i)) ψ)+
    parameterJet dθ i • kineticPair i ψ (spinAct (spinRotation a b) ψ):=by module
 simp_rw [E,Finset.sum_add_distrib,←Finset.smul_sum]
 rw [constant_spin_sum a b h (fun j=>B (.inr j)) ψ D inner,actual_yukawa_rotation_sum B ψ a b h]
 have Z:θ • (-rSource a b (fun j=>B (.inr j)) ψ)+θ • rSource a b (fun j=>B (.inr j)) ψ=0:=by module
 rw [Z,zero_add,local_parameter_sum]
#print axioms constant_spin_rotation_pair
#print axioms actual_fermion_local_rotation
end AdS5CFT4.SUSY.ClassicalSYM.RNoether
