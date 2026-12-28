import AdS5CFT4.SUSY.RNoetherSpinRotation
import AdS5CFT4.SUSY.MWActionOddJets
/-! Actual odd color R-current divergence. The current is
−1/2 Tr(ψ^T C Γ^μ K ψ) with K=(Γ_aΓ_b)/2 and
convention L_F=−1/2 ψ^T CΓDψ. Its interacting Dirac
equation gives precisely plus one-half the scalar Yukawa
rotation source. The actual anticommuting entries and
adjoint commutator under trace supply the factor two. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.RNoether
open IIBSpin AdS5CFT4.Gauge MWAction
variable {V:Type*}[AddCommGroup V][Module ℂ V]{N:ℕ}

lemma spinPair_negCoeff(A:M32)(P Q:OddSpin N V):
 spinPair (-A) P Q= -spinPair A P Q:=by
 unfold spinPair;simp only [Matrix.neg_apply,neg_smul,Finset.sum_neg_distrib]
lemma spinPair_subCoeff(A B:M32)(P Q:OddSpin N V):
 spinPair (A-B) P Q=spinPair A P Q-spinPair B P Q:=by
 unfold spinPair;simp only [Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib]
lemma spinPair_smulCoeff(c:ℂ)(A:M32)(P Q:OddSpin N V):
 spinPair (c • A) P Q=c • spinPair A P Q:=by
 unfold spinPair;simp only [Matrix.smul_apply,smul_eq_mul,←smul_smul,Finset.smul_sum]

def rSource(a b:ScalarLabel)(Φ:ScalarLabel→Colour N ℂ)(ψ:OddSpin N V):Grass ℂ V:=
 spinPair (chargeC*g10 (intIndex a)) ψ (adjointOdd (Φ b) ψ)-
 spinPair (chargeC*g10 (intIndex b)) ψ (adjointOdd (Φ a) ψ)

lemma actual_internal_transfer(a b:ScalarLabel)(h:a≠b)(i:I10)
 (φ:Colour N ℂ)(ψ:OddSpin N V):
 spinPair (chargeC*spinRotation a b*g10 i) ψ (adjointOdd φ ψ)=
 -spinPair (chargeC*g10 i*spinRotation a b) ψ (adjointOdd φ ψ):=by
 have E:=spinPair_swap (chargeC*spinRotation a b*g10 i) (adjointOdd φ ψ) ψ
 rw [spin_charge_gamma_transpose a b h,spinPair_negCoeff,neg_neg] at E
 have H:=spin_adj_cancel (chargeC*g10 i*spinRotation a b) φ ψ ψ
 rw [←E] at H
 exact (eq_neg_of_add_eq_zero_left H)
 
lemma actual_source_half(a b:ScalarLabel)(h:a≠b)(i:I10)(φ:Colour N ℂ)(ψ:OddSpin N V):
 spinPair (chargeC*spinRotation a b*g10 i) ψ (adjointOdd φ ψ)=
 (1/2:ℂ) • spinPair (chargeC*rGamma a b i) ψ (adjointOdd φ ψ):=by
 have E:=actual_internal_transfer a b h i φ ψ
 have H:(2:ℂ) • spinPair (chargeC*spinRotation a b*g10 i) ψ (adjointOdd φ ψ)=
    spinPair (chargeC*rGamma a b i) ψ (adjointOdd φ ψ):=by
   rw [←actual_spin_scalar_rotation a b h i,mul_sub,←mul_assoc,←mul_assoc,spinPair_subCoeff]
   have EB:spinPair (chargeC*g10 i*spinRotation a b) ψ (adjointOdd φ ψ)=
     -spinPair (chargeC*spinRotation a b*g10 i) ψ (adjointOdd φ ψ):=by rw [E,neg_neg]
   rw [EB]
   module
 calc
  _=(1/2:ℂ) • ((2:ℂ) • spinPair (chargeC*spinRotation a b*g10 i) ψ (adjointOdd φ ψ)):=by module
  _=_:=by rw [H]

lemma sum_rotation_source(a b:ScalarLabel)(h:a≠b)(Φ:ScalarLabel→Colour N ℂ)(ψ:OddSpin N V):
 (∑j:ScalarLabel,spinPair (chargeC*rGamma a b (intIndex j)) ψ (adjointOdd (Φ j) ψ))=rSource a b Φ ψ:=by
 have E(j:ScalarLabel):spinPair (chargeC*rGamma a b (intIndex j)) ψ (adjointOdd (Φ j) ψ)=
   (if j=a then -spinPair (chargeC*g10 (intIndex b)) ψ (adjointOdd (Φ a) ψ) else 0)+
   (if j=b then spinPair (chargeC*g10 (intIndex a)) ψ (adjointOdd (Φ b) ψ) else 0):=by
  by_cases H:j=a
  · subst j;rw [rGamma,if_pos rfl,mul_neg,spinPair_negCoeff];simp [h]
  · by_cases J:j=b
    · subst j;rw [rGamma,if_neg (Ne.symm (idx_distinct h)),if_pos rfl];simp [Ne.symm h]
    · have H':intIndex j≠intIndex a:=idx_distinct H
      have J':intIndex j≠intIndex b:=idx_distinct J
      rw [rGamma,if_neg H',if_neg J',mul_zero]
      simp [H,J,spinPair]
 simp_rw [E,Finset.sum_add_distrib]
 rw [Finset.sum_ite_eq' _ _ _,Finset.sum_ite_eq' _ _ _]
 simp only [Finset.mem_univ,ite_true]
 unfold rSource;abel

def fermionCurrent(a b:ScalarLabel)(ψ:OddSpin N V)(μ:Space):Grass ℂ V:=
 (-1/2:ℂ) • spinPair (chargeC*g10 (extIndex μ)*spinRotation a b) ψ ψ
def fermionCurrentDiv(a b:ScalarLabel)(ψ:OddSpin N V)(D:FermionJet N V):Grass ℂ V:=
 (-1/2:ℂ) • ∑μ:Space,
 (spinPair (chargeC*g10 (extIndex μ)*spinRotation a b) (D (extIndex μ)) ψ+
  spinPair (chargeC*g10 (extIndex μ)*spinRotation a b) ψ (D (extIndex μ)))

lemma spinPair_current_symm(a b:ScalarLabel)(h:a≠b)(μ:Space)(P Q:OddSpin N V):
 spinPair (chargeC*g10 (extIndex μ)*spinRotation a b) Q P=
 spinPair (chargeC*g10 (extIndex μ)*spinRotation a b) P Q:=by
 rw [spinPair_swap,rotation_current_skew a b h,spinPair_negCoeff,neg_neg]
lemma actual_fermion_div_reduced(a b:ScalarLabel)(h:a≠b)(ψ:OddSpin N V)(D:FermionJet N V):
 fermionCurrentDiv a b ψ D=
 -(spinPair (chargeC*spinRotation a b) ψ (∑μ:Space,spinAct (g10 (extIndex μ)) (D (extIndex μ)))):=by
 unfold fermionCurrentDiv
 simp_rw [spinPair_current_symm a b h _ ψ,Finset.sum_add_distrib]
 rw [spinPair_sum_right,←Finset.sum_neg_distrib]
 have E(μ:Space):spinPair (chargeC*g10 (extIndex μ)*spinRotation a b) ψ (D (extIndex μ))=
   spinPair (chargeC*spinRotation a b) ψ (spinAct (g10 (extIndex μ)) (D (extIndex μ))) :=by
  rw [spinPair_comp,mul_assoc,←KGamma_ext a b μ,←mul_assoc]
 simp_rw [E]
 rw [Finset.sum_neg_distrib]
 module

theorem actual_fermion_R_source(a b:ScalarLabel)(h:a≠b)(Φ:ScalarLabel→Colour N ℂ)(ψ:OddSpin N V)
 (D:FermionJet N V)(dirac:oddJetDirac D=0)(inner:∀j,D (intIndex j)=adjointOdd (Φ j) ψ):
 fermionCurrentDiv a b ψ D=(1/2:ℂ) • rSource a b Φ ψ:=by
 have H: (∑μ:Space,spinAct (g10 (extIndex μ)) (D (extIndex μ)))+
        (∑j:ScalarLabel,spinAct (g10 (intIndex j)) (D (intIndex j)))=0:=by
  unfold oddJetDirac at dirac
  have E:=Equiv.sum_comp labelEquiv (fun i:Label=>spinAct (g10 (labelEquiv.symm i)) (D (labelEquiv.symm i)))
  simp only [Equiv.symm_apply_apply] at E
  rw [E,Fintype.sum_sum_type] at dirac
  exact dirac
 rw [actual_fermion_div_reduced a b h,eq_neg_of_add_eq_zero_left H]
 rw [show -(spinPair (chargeC*spinRotation a b) ψ (-(∑j:ScalarLabel,spinAct (g10 (intIndex j)) (D (intIndex j)))))=
   spinPair (chargeC*spinRotation a b) ψ (∑j:ScalarLabel,spinAct (g10 (intIndex j)) (D (intIndex j))) by
   rw [←neg_one_smul ℂ (∑j:ScalarLabel,spinAct (g10 (intIndex j)) (D (intIndex j))),spinPair_smul_right,neg_one_smul,neg_neg]]
 rw [spinPair_sum_right]
 simp_rw [spinPair_comp,inner,actual_source_half a b h]
 rw [←Finset.smul_sum,sum_rotation_source a b h]
#print axioms actual_source_half
#print axioms actual_fermion_R_source
end AdS5CFT4.SUSY.ClassicalSYM.RNoether
