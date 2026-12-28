import AdS5CFT4.SUSY.StressMarginalFourQ
import AdS5CFT4.SUSY.DoubleFockFinitePacket
/-! Literal three orthogonal occupation states of the selected
Q^4 top chiral component. The field (00)/(11) oscillator norms
are 2, field (01) norm 1. The Q-generated singlet has measured
Bargmann squared norm 12 in the unit primary convention. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset Matrix
open scoped TensorProduct
def fOcc(i j:Fin 2):Occupation:=(aStep i+aStep j,∅)
def topSlot:Fin 3→DoubleOcc:=
 ![(fOcc 0 1,fOcc 0 1),(fOcc 1 1,fOcc 0 0),(fOcc 0 0,fOcc 1 1)]
def topCoeff:Fin 3→ℂ:=![2,-1,-1]
lemma top_inj:Function.Injective topSlot:=by
 intro i j h
 have E:=congrArg (fun p:DoubleOcc=>p.1.1 (.inl 0)) h
 fin_cases i <;>fin_cases j <;>
  simp [topSlot,fOcc,aStep,Finsupp.add_apply,Finsupp.single_apply] at E ⊢
lemma top_basis(i j k l:Fin 2):
 field i j ⊗ₜ[ℂ] field k l=doubleBasis (fOcc i j,fOcc k l):=by
 simp [field,fOcc,doubleBasis]
theorem actual_top_packet:marginal=packet topSlot topCoeff:=by
 apply doubleBasis.repr.injective
 ext t
 change doubleCoord t marginal=doubleCoord t (packet topSlot topCoeff)
 rw [four_Q_actual,top_basis,top_basis,top_basis]
 simp only [map_sub,map_smul,doubleCoord_basis,smul_eq_mul]
 unfold packet topSlot topCoeff
 simp [Fin.sum_univ_three,map_add,map_smul,doubleCoord_basis,smul_eq_mul]
 split_ifs <;>norm_num
lemma top_weight(i:Fin 3):doubleWeight (topSlot i)=if i=0 then 1 else 4:=by
 fin_cases i <;>norm_num [topSlot,fOcc,doubleWeight,gramWeight,aStep,
   Finsupp.add_apply,Finsupp.single_apply,Fintype.prod_sum_type,Fin.prod_univ_two]
theorem actual_marginal_norm:(doubleGram marginal marginal).re=12:=by
 rw [actual_top_packet,packet_norm topSlot top_inj]
 simp only [top_weight]
 norm_num [Fin.sum_univ_three,topCoeff,Complex.normSq_apply]
theorem marginal_nonzero:marginal≠0:=by
 intro h
 have H:=actual_marginal_norm
 rw [h,doubleGram_self] at H
 simp at H
#print axioms actual_top_packet
#print axioms actual_marginal_norm
#print axioms marginal_nonzero
end AdS5CFT4.SUSY.Singleton.Stress
