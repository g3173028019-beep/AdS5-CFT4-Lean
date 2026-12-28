import AdS5CFT4.SUSY.StressChiralTen
import AdS5CFT4.SUSY.StressDoubletonCurrentWeights
import AdS5CFT4.SUSY.DoubleFockFinitePacket
/-! Actual selected dimension-three spin-zero highest weights
[2,0,0] and [0,0,2]. The positive norm and all K/R/compact
Lorentz checks refer to the actual two-singleton oscillator
states, not a character identification. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct
def tenSlot(s:Bool)(i:Fin 2):DoubleOcc:=if i=0 then (tenOcc s 1,tenOcc s 0) else (tenOcc s 0,tenOcc s 1)
def tenCoeff:Fin 2→ℂ:=![1,-1]
lemma ten_slot_inj(s:Bool):Function.Injective (tenSlot s):=by
 intro i j H
 cases s
 · have E:=congrArg (fun p:DoubleOcc=>p.1.1 (.inr 0)) H
   fin_cases i <;>fin_cases j <;>simp [tenSlot,tenOcc,bStep,Finsupp.single_apply] at E ⊢
 · have E:=congrArg (fun p:DoubleOcc=>p.1.1 (.inl 0)) H
   fin_cases i <;>fin_cases j <;>simp [tenSlot,tenOcc,aStep,Finsupp.single_apply] at E ⊢
theorem ten_packet(s:Bool):tenChild s=packet (tenSlot s) tenCoeff:=by
 apply doubleBasis.repr.injective
 ext t
 change doubleCoord t (tenChild s)=doubleCoord t (packet (tenSlot s) tenCoeff)
 rw [ten_actual]
 simp only [map_sub,doubleCoord_basis]
 unfold packet
 simp [Fin.sum_univ_two,tenSlot,tenCoeff,map_add,map_smul,doubleCoord_basis,smul_eq_mul]
 split_ifs <;>norm_num
lemma ten_weight(s:Bool)(i:Fin 2):doubleWeight (tenSlot s i)=1:=by
 cases s <;>fin_cases i <;>
 norm_num [tenSlot,tenOcc,doubleWeight,gramWeight,aStep,bStep,
   Finsupp.single_apply,Fintype.prod_sum_type,Fin.prod_univ_two]
theorem ten_norm(s:Bool):(doubleGram (tenChild s) (tenChild s)).re=2:=by
 rw [ten_packet,packet_norm _ (ten_slot_inj s)]
 simp only [ten_weight,one_mul]
 norm_num [Fin.sum_univ_two,tenCoeff,Complex.normSq_apply]
lemma ten_nonzero(s:Bool):tenChild s≠0:=by
 intro H
 have E:=ten_norm s
 rw [H,doubleGram_self] at E
 simp at E
lemma ten_single_dim(s:Bool)(i:Fin 2):dim (tenOcc s i).1=3/2:=by
 cases s <;>fin_cases i <;>norm_num [tenOcc,dim,na,nb,aStep,bStep,Finsupp.single_apply,Fin.sum_univ_two]
def tenRWeight(s:Bool)(a:Fin 4):ℂ:=
 if s then if a=0 then 3/2 else -1/2 else if a=3 then -3/2 else 1/2
lemma ten_single_Rweight(s:Bool)(a:Fin 4)(i j:Fin 2):
 rEig a (tenOcc s i).2+rEig a (tenOcc s j).2=tenRWeight s a:=by
 have E1:leftLabels.card=1:=by decide
 have E3:rightLabels.card=3:=by decide
 cases s <;>fin_cases a <;>
 norm_num [tenOcc,rEig,tenRWeight,E1,E3,leftLabels,rightLabels]
theorem ten_energy(s:Bool):doubleOp energy (tenChild s)=(3:ℂ) • tenChild s:=by
 rw [ten_packet]
 apply packet_eigen
 intro i
 have H:=double_diag none (tenSlot s i)
 change doubleOp energy (doubleBasis (tenSlot s i))=(dim (tenSlot s i).1.1+dim (tenSlot s i).2.1) • doubleBasis (tenSlot s i) at H
 fin_cases i <;>simpa [tenSlot,ten_single_dim,show (3/2:ℂ)+3/2=3 by norm_num] using H
theorem ten_Rweight(s:Bool)(a:Fin 4):
 doubleOp (R a a) (tenChild s)=tenRWeight s a • tenChild s:=by
 rw [ten_packet]
 apply packet_eigen
 intro i
 have H:=double_diag (some a) (tenSlot s i)
 change doubleOp (R a a) (doubleBasis (tenSlot s i))=(rEig a (tenSlot s i).1.2+rEig a (tenSlot s i).2.2) • doubleBasis (tenSlot s i) at H
 fin_cases i <;>simpa [tenSlot,ten_single_Rweight] using H
lemma ten_single_Rraise(s:Bool)(a b:Fin 4)(h:a<b)(i:Fin 2):R a b (basis (tenOcc s i))=0:=by
 cases s
 · exact Rneutral _ _ _ _ h (neutral_right _ _ h)
 · exact Rneutral _ _ _ _ h (neutral_left _ _ h)
theorem ten_Rhighest(s:Bool)(a b:Fin 4)(h:a<b):doubleOp (R a b) (tenChild s)=0:=by
 rw [ten_actual]
 simp [map_sub,←pair_basis,evenTwo_read,ten_single_Rraise s a b h]
lemma ten_single_K(s:Bool)(i j k:Fin 2):K i j (basis (tenOcc s k))=0:=by
 cases s
 · simp [tenOcc,K,Module.End.mul_apply,annih_basis,aStep,bStep,Finsupp.single_apply]
 · by_cases H:i=k
   · subst i;simp [tenOcc,K,Module.End.mul_apply,annih_basis,aStep,bStep,Finsupp.single_apply]
   · simp [tenOcc,K,Module.End.mul_apply,annih_basis,aStep,bStep,Finsupp.single_apply,H]
theorem ten_K(s:Bool)(i j:Fin 2):doubleOp (K i j) (tenChild s)=0:=by
 rw [ten_actual]
 simp [map_sub,←pair_basis,evenTwo_read,ten_single_K]
lemma ten_single_spin(s a:Bool):
 spinEig a (tenOcc s 0)+spinEig a (tenOcc s 1)=0:=by
 cases s <;>cases a <;>norm_num [tenOcc,spinEig,aStep,bStep,Finsupp.single_apply]
theorem ten_spin(s a:Bool):doubleOp (spinCartan a) (tenChild s)=0:=by
 rw [ten_actual]
 simp only [map_sub]
 have H:=pair_eigen (spinCartan a) (tenOcc s 0) (tenOcc s 1) _ _
  (true_spin_basis a (tenOcc s 0)) (true_spin_basis a (tenOcc s 1))
 rw [ten_single_spin] at H
 have J:=pair_eigen (spinCartan a) (tenOcc s 1) (tenOcc s 0) _ _
  (true_spin_basis a (tenOcc s 1)) (true_spin_basis a (tenOcc s 0))
 rw [add_comm,ten_single_spin] at J
 rw [H,J];simp
lemma ten_spin_raise0(s a:Bool):spinRaise a (basis (tenOcc s 0))=0:=by
 cases s <;>cases a <;>
 simp [tenOcc,spinRaise,Module.End.mul_apply,annih_basis,aStep,bStep,Finsupp.single_apply]
lemma ten_spin_raise1(s a:Bool):spinRaise a (basis (tenOcc s 1))=if s=a then basis (tenOcc s 0) else 0:=by
 cases s <;>cases a <;>
 simp [tenOcc,spinRaise,Module.End.mul_apply,annih_basis,aStep,bStep,Finsupp.single_apply,create_basis]
theorem ten_spin_highest(s a:Bool):doubleOp (spinRaise a) (tenChild s)=0:=by
 rw [ten_actual]
 simp only [map_sub,←pair_basis,evenTwo_read,ten_spin_raise0,ten_spin_raise1]
 split <;>simp
#print axioms ten_norm
#print axioms ten_energy
#print axioms ten_Rweight
#print axioms ten_Rhighest
#print axioms ten_K
#print axioms ten_spin
#print axioms ten_spin_highest
end AdS5CFT4.SUSY.Singleton.Stress
