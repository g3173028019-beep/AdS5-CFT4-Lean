import AdS5CFT4.SUSY.IndexHolonomyBranches
import AdS5CFT4.SUSY.SingletonIndexWeights
/-! The 2π i shift of one SO6 chemical potential is actual
fermion parity on every polynomial singleton occupation,
including arbitrary spacetime translation excitations, not
only the enumerated cohomological letters. The true charge
read on the Bargmann/Fock carrier is already proved by
SingletonIndexWeights. Here the weight identity and its
extension to finite products are exact algebra. No infinite
interacting trace convergence or Cardy saddle claimed.
-/
noncomputable section
namespace AdS5CFT4.SUSY.IndexHolonomy
open Singleton Singleton.IndexDifferential IndexEntropy Finset
def occupationPotential(d:Chem)(t:Occupation):ℂ:=
 -(d.x*(rCharge t 0:ℂ)+d.y*(rCharge t 1:ℂ)+d.z*(rCharge t 2:ℂ)+
   d.u*(((jLeft2 t+jRight2 t):ℤ):ℂ)+d.v*(((jLeft2 t-jRight2 t):ℤ):ℂ))/2
def occupationWeight(d:Chem)(t:Occupation):ℂ:=Complex.exp (occupationPotential d t)
theorem true_occupation_parity(t:Occupation):
 Complex.exp (-(Real.pi*Complex.I)*(rCharge t 0:ℂ))=(-1:ℂ)^t.2.card:=by
 unfold rCharge
 push_cast
 rw [Finset.mul_sum,Complex.exp_sum]
 have E(a:Fin 4):Complex.exp (-(Real.pi*Complex.I)*(-(IndexQ.spinW a 0:ℂ)))=(-1:ℂ):=by
  fin_cases a <;>
  norm_num [IndexQ.spinW,Complex.exp_pi_mul_I,Complex.exp_neg_pi_mul_I] 
 simp_rw [E]
 exact Finset.prod_const _
theorem actual_occupation_shift(d:Chem)(t:Occupation):
 occupationWeight (shiftR d) t=(-1:ℂ)^t.2.card*occupationWeight d t:=by
 have E:occupationPotential (shiftR d) t=-(Real.pi*Complex.I)*(rCharge t 0:ℂ)+occupationPotential d t:=by
  unfold occupationPotential shiftR;dsimp;ring
 rw [occupationWeight,E,Complex.exp_add,true_occupation_parity,occupationWeight]
def productWeight{ι:Type*}[Fintype ι](d:Chem)(t:ι→Occupation):ℂ:=∏i,occupationWeight d (t i)
def productParity{ι:Type*}[Fintype ι](t:ι→Occupation):ℂ:=(-1:ℂ)^(∑i,(t i).2.card)
theorem all_finite_products{ι:Type*}[Fintype ι](d:Chem)(t:ι→Occupation):
 productWeight (shiftR d) t=productParity t*productWeight d t:=by
 unfold productWeight productParity
 simp_rw [actual_occupation_shift]
 rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
#print axioms true_occupation_parity
#print axioms actual_occupation_shift
#print axioms all_finite_products
end AdS5CFT4.SUSY.IndexHolonomy
