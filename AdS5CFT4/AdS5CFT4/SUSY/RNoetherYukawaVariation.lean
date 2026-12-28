import AdS5CFT4.SUSY.RNoetherFermionSource
import AdS5CFT4.SUSY.RNoetherScalarVariation
/-! The scalar R-rotation source is literally the variation
of the original Grassmann Yukawa/fermion density, not a source
chosen to cancel the current divergence. Only the two selected
internal gauge slots change. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.RNoether
open IIBSpin AdS5CFT4.Gauge
variable {V:Type*}[AddCommGroup V][Module ℂ V]{N:ℕ}

lemma adjoint_zeroB(ψ:OddSpin N V):adjointOdd (0:Colour N ℂ) ψ=0:=by
 funext s a b;simp [adjointOdd,oddComm,leftOdd,rightOdd]
lemma adjoint_negB(B:Colour N ℂ)(ψ:OddSpin N V):adjointOdd (-B) ψ= -adjointOdd B ψ:=by
 funext s a b;simp [adjointOdd,oddComm,leftOdd,rightOdd,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg,add_comm]
lemma adjoint_linearB(B C:Colour N ℂ)(t:ℂ)(ψ:OddSpin N V):
 adjointOdd (B+t • C) ψ=adjointOdd B ψ+t • adjointOdd C ψ:=by
 funext s a b
 simp only [adjointOdd,oddComm,leftOdd,rightOdd,Pi.add_apply,Pi.smul_apply,Matrix.add_apply,Matrix.smul_apply,
   add_smul,smul_smul,Finset.sum_add_distrib,Finset.smul_sum,Matrix.sub_apply,smul_sub]
 module
lemma kinetic_zero_right(i:I10)(ψ:OddSpin N V):kineticPair (R:=ℂ) i ψ 0=0:=by
 simp [kineticPair,spinPair]
lemma kinetic_neg_right(i:I10)(ψ χ:OddSpin N V):kineticPair (R:=ℂ) i ψ (-χ)= -kineticPair i ψ χ:=by
 rw [←neg_one_smul ℂ χ,kinetic_right_smul,neg_one_smul]

theorem actual_yukawa_rotation_sum(B:Bosons N ℂ)(ψ:OddSpin N V)(a b:ScalarLabel)(h:a≠b):
 (∑i:I10,kineticPair (R:=ℂ) i ψ (adjointOdd (rot a b B (labelEquiv i)) ψ))=
   rSource a b (fun j=>B (.inr j)) ψ:=by
 have E:=Equiv.sum_comp labelEquiv (fun i:Label=>kineticPair (R:=ℂ) (labelEquiv.symm i) ψ (adjointOdd (rot a b B i) ψ))
 simp only [Equiv.symm_apply_apply] at E
 rw [E,Fintype.sum_sum_type]
 have H(μ:Space):rot a b B (.inl μ)=0:=by simp [rot]
 simp_rw [H,adjoint_zeroB,kinetic_zero_right,Finset.sum_const_zero,zero_add]
 have J(j:ScalarLabel):kineticPair (R:=ℂ) (intIndex j) ψ (adjointOdd (rot a b B (.inr j)) ψ)=
  (if j=a then spinPair (chargeC*g10 (intIndex a)) ψ (adjointOdd (B (.inr b)) ψ) else 0)+
  (if j=b then -spinPair (chargeC*g10 (intIndex b)) ψ (adjointOdd (B (.inr a)) ψ) else 0):=by
  by_cases ha:j=a
  · subst j;simp [rot,h,kineticPair,MWAction.kinetic_same]
  · by_cases hb:j=b
    · subst j
      simp [rot,Ne.symm h,adjoint_negB,kineticPair,MWAction.kinetic_same]
      rw [←neg_one_smul ℂ (adjointOdd (B (.inr a)) ψ),spinPair_smul_right,neg_one_smul]
    · simp [rot,ha,hb,adjoint_zeroB,kinetic_zero_right]
 simp_rw [J,Finset.sum_add_distrib]
 rw [Finset.sum_ite_eq' _ _ _,Finset.sum_ite_eq' _ _ _]
 simp [rSource,sub_eq_add_neg]

theorem actual_scalar_yukawa_first(B:Bosons N ℂ)(ψ:OddSpin N V)(d:FermionJet N V)(a b:ScalarLabel)(h:a≠b)(t:ℂ):
 density (fun i=>B i+t • rot a b B i) ψ d=
 density B ψ d+t • ((1/2:ℂ) • rSource a b (fun j=>B (.inr j)) ψ):=by
 have H(i:I10):covJet (fun j=>B j+t • rot a b B j) ψ d i=
   covJet B ψ d i+t • adjointOdd (rot a b B (labelEquiv i)) ψ:=by
  unfold covJet;rw [adjoint_linearB];abel
 unfold density
 simp only [H,kinetic_right_add,kinetic_right_smul,Finset.sum_add_distrib,←Finset.smul_sum,smul_add,smul_smul]
 rw [actual_yukawa_rotation_sum B ψ a b h]
 have E:half ℂ=(1/2:ℂ):=by simp [half]
 rw [E]
 module
#print axioms actual_yukawa_rotation_sum
#print axioms actual_scalar_yukawa_first
end AdS5CFT4.SUSY.ClassicalSYM.RNoether
