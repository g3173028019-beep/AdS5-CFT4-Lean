import AdS5CFT4.Protected.DilatinoBreathingCoframe
import AdS5CFT4.SUSY.SchurIIBDilatinoRadius
/-! Literal Clifford contraction of the actual sparse ten-dimensional
warp spin connection. The four flat Lorentz directions and five
sphere directions contribute 4/2 and 5/2 respectively; the radial
frame-connection contribution vanishes. -/
noncomputable section
namespace AdS5CFT4.Protected.Dilatino.Breathing
open Matrix Real Finset AdS5CFT4.Moduli.VolumeWarp
open AdS5CFT4.Moduli.Localized AdS5CFT4.SUSY.IIBSpin
open Ix
open scoped BigOperators

def etaFrame:Ix→ℝ
 | .r=>1
 | .x i=>eta i
 | .s _=>1
def cliff:Ix→M32
 | .r=>GA 4
 | .x i=>GA i.castSucc
 | .s i=>GS i

def matSum(f:Ix→M32):M32:=f .r+(∑i:Fin 4,f (.x i))+(∑i:Fin 5,f (.s i))

def spinConn(b da dc:ℝ)(k:Ix):M32:=
 (1/4:ℂ) • matSum (fun i=>matSum fun j=>
  ((etaFrame i*connectionSlots b da dc k i j:ℝ):ℂ) • (cliff i*cliff j))

def diracWarp(b da dc:ℝ):M32:=matSum fun k=>cliff k*spinConn b da dc k

lemma external_anti(k:Fin 4):GA 4*GA k.castSucc= -(GA k.castSucc*GA 4):=by
 have H:=aCliff (4:Fin 5) k.castSucc
 have N:(4:Fin 5)≠k.castSucc:=by exact Ne.symm (Fin.castSucc_ne_last k)
 rw [if_neg N] at H
 exact eq_neg_of_add_eq_zero_left H

lemma internal_anti(k:Fin 5):GA 4*GS k= -(GS k*GA 4):=eq_neg_of_add_eq_zero_left (crossCliff 4 k)

lemma external_square(k:Fin 4):GA k.castSucc*GA k.castSucc=(eta k:ℂ) • (1:M32):=by
 calc _=(1/2:ℂ) • (GA k.castSucc*GA k.castSucc+GA k.castSucc*GA k.castSucc):=by module
      _=_:=by
        rw [aCliff,if_pos rfl]
        by_cases H:k=0
        · subst k;simp [eta,smul_smul] <;>ring_nf
        · have N:k.castSucc≠0:=by intro E;apply H;exact Fin.castSucc_injective _ E
          rw [if_neg N];simp [eta,H,smul_smul] <;>norm_num

lemma internal_square(k:Fin 5):GS k*GS k=(1:M32):=by
 calc _=(1/2:ℂ) • (GS k*GS k+GS k*GS k):=by module
      _=_:=by rw [sCliff,if_pos rfl,smul_smul];norm_num

lemma radial_spin_zero(b da dc:ℝ):spinConn b da dc .r=0:=by
 unfold spinConn matSum
 simp [connectionSlots]

lemma external_spin_raw(b da dc:ℝ)(k:Fin 4):
 spinConn b da dc (.x k)=
 (1/4:ℂ) • (((-eta k*exp (-b)*da:ℝ):ℂ) • (GA 4*GA k.castSucc)+
 ((eta k*exp (-b)*da:ℝ):ℂ) • (GA k.castSucc*GA 4)):=by
 unfold spinConn matSum
 simp [connectionSlots,etaFrame,cliff,δ,ite_mul,mul_ite,ite_smul,Finset.sum_ite_eq,Finset.sum_ite_eq']
 <;>ext i j <;>simp [Matrix.smul_apply,smul_eq_mul,Complex.ofReal_exp] <;>ring <;>exact Or.inl True.intro

lemma internal_spin_raw(b da dc:ℝ)(k:Fin 5):
 spinConn b da dc (.s k)=
 (1/4:ℂ) • (((-exp (-b)*dc:ℝ):ℂ) • (GA 4*GS k)+
 ((exp (-b)*dc:ℝ):ℂ) • (GS k*GA 4)):=by
 unfold spinConn matSum
 simp [connectionSlots,etaFrame,cliff,δ,ite_mul,mul_ite,ite_smul,Finset.sum_ite_eq,Finset.sum_ite_eq']
 <;>ext i j <;>simp [Matrix.smul_apply,smul_eq_mul,Complex.ofReal_exp] <;>ring <;>trivial

lemma external_spin(b da dc:ℝ)(k:Fin 4):
 spinConn b da dc (.x k)=((eta k*exp (-b)*da/2:ℝ):ℂ) • (GA k.castSucc*GA 4):=by
 rw [external_spin_raw,external_anti]
 push_cast
 module

lemma internal_spin(b da dc:ℝ)(k:Fin 5):
 spinConn b da dc (.s k)=((exp (-b)*dc/2:ℝ):ℂ) • (GS k*GA 4):=by
 rw [internal_spin_raw,internal_anti]
 push_cast
 module

lemma external_contract(b da dc:ℝ)(k:Fin 4):
 cliff (.x k)*spinConn b da dc (.x k)=((exp (-b)*da/2:ℝ):ℂ) • GA 4:=by
 rw [external_spin,cliff,mul_smul_comm,←mul_assoc,external_square,smul_mul_assoc,one_mul,smul_smul]
 congr 1
 exact_mod_cast (show (eta k*exp (-b)*da/2)*eta k=exp (-b)*da/2 by
   linear_combination (exp (-b))*da/2*eta_sq k)

lemma internal_contract(b da dc:ℝ)(k:Fin 5):
 cliff (.s k)*spinConn b da dc (.s k)=((exp (-b)*dc/2:ℝ):ℂ) • GA 4:=by
 rw [internal_spin,cliff,mul_smul_comm,←mul_assoc,internal_square,one_mul]

/-- True ten-dimensional Clifford contraction of every warp spin
connection slot from the actual coframe. -/
theorem dirac_warp_exact(b da dc:ℝ):
 diracWarp b da dc=((exp (-b)*(2*da+5/2*dc):ℝ):ℂ) • GA 4:=by
 unfold diracWarp matSum
 change cliff .r*spinConn b da dc .r+(∑i:Fin 4,cliff (.x i)*spinConn b da dc (.x i))+(∑i:Fin 5,cliff (.s i)*spinConn b da dc (.s i))=_
 rw [radial_spin_zero,mul_zero,zero_add]
 simp_rw [external_contract,internal_contract]
 rw [Finset.sum_const,Finset.sum_const]
 simp only [Finset.card_univ,Fintype.card_fin]
 rw [←smul_assoc,←smul_assoc,←add_smul]
 congr 1
 norm_num [nsmul_eq_mul,Complex.ofReal_exp] <;>ring

theorem breathing_connection_shift(Ap Up U:ℝ):
 diracWarp (-5*U/3) (Ap-5*Up/3) Up=
 ((exp (5*U/3)*(2*Ap-5*Up/6):ℝ):ℂ) • GA 4:=by
 rw [dirac_warp_exact]
 congr 1
 push_cast
 ring_nf
 <;>ring

#print axioms dirac_warp_exact
#print axioms breathing_connection_shift
end AdS5CFT4.Protected.Dilatino.Breathing
