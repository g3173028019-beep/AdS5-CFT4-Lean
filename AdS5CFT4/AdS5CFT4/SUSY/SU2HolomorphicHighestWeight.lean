import AdS5CFT4.SUSY.SU2HolomorphicFlavorAlgebra

/-! Physical relevance of the flavor Casimir. For the
actual polynomial highest-weight state under the actual
flavor raising matrices, the diagonal Casimir value is
computed directly by the commutator, retaining the Weyl
shift. This is independent of a character decomposition
or an assertion of a highest-weight vector's existence. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open MvPolynomial Finset
open scoped BigOperators
variable {F:Type*}[Fintype F][DecidableEq F]

lemma flavorE_C_scale(a b:F)(c:ℂ)(p:V F):
    flavorE a b (C c*p)=C c*flavorE a b p:=by
  unfold flavorE
  simp only [pderiv_C_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma flavorE_comm(a b:F)(p:V F):
    flavorE a b (flavorE b a p)-flavorE b a (flavorE a b p)=flavorE a a p-flavorE b b p:=by
  rw [actual_flavor_composition,actual_flavor_composition,normalTwo_swap a b b a]
  simp

lemma occupation_C_scale(c:ℂ)(p:V F):occupation (C c*p)=C c*occupation p:=by
  unfold occupation
  simp_rw [flavorE_C_scale,Finset.mul_sum]

def highestWeight (wt:Fin 3→ℂ)(p:V (Fin 3)):Prop:=
  (∀a,flavorE a a p=C (wt a)*p)∧∀a b,a<b→flavorE a b p=0

lemma highest_diagonal (wt:Fin 3→ℂ)(p:V (Fin 3))(H:highestWeight wt p)(i:Fin 3):
    flavorE i i (flavorE i i p)=C ((wt i)^2)*p:=by
  rw [H.1,flavorE_C_scale,H.1,←mul_assoc,←map_mul,pow_two]

lemma highest_pair (wt:Fin 3→ℂ)(p:V (Fin 3))(H:highestWeight wt p)(i j:Fin 3)(I:i<j):
    flavorE i j (flavorE j i p)=C (wt i-wt j)*p ∧
    flavorE j i (flavorE i j p)=0:=by
  have J:flavorE j i (flavorE i j p)=0:=by rw [H.2 i j I];simp [flavorE]
  refine ⟨?_,J⟩
  have K:=flavorE_comm i j p
  rw [J,sub_zero,H.1,H.1,←sub_mul,←map_sub] at K
  exact K

def totalWeight (wt:Fin 3→ℂ):ℂ:=wt 0+wt 1+wt 2
def casimirWeight (wt:Fin 3→ℂ):ℂ:=wt 0^2+wt 1^2+wt 2^2+2*wt 0-2*wt 2

theorem actual_highest_casimir (wt:Fin 3→ℂ)(p:V (Fin 3))(H:highestWeight wt p):
    occupation p=C (totalWeight wt)*p ∧ flavorCasimir p=C (casimirWeight wt)*p:=by
  constructor
  · unfold occupation totalWeight
    simp only [Fin.sum_univ_three,H.1,map_add]
    ring
  · unfold flavorCasimir casimirWeight
    simp only [Fin.sum_univ_three,highest_diagonal wt p H,(highest_pair wt p H 0 1 (by decide)).1,
      (highest_pair wt p H 0 1 (by decide)).2,(highest_pair wt p H 0 2 (by decide)).1,
      (highest_pair wt p H 0 2 (by decide)).2,(highest_pair wt p H 1 2 (by decide)).1,
      (highest_pair wt p H 1 2 (by decide)).2,map_add,map_sub,map_mul,map_ofNat]
    ring

def highestEnergy (wt:Fin 3→ℂ):ℂ:=
  (totalWeight wt)^2+2*totalWeight wt-casimirWeight wt

theorem actual_highest_energy (wt:Fin 3→ℂ)(p:V (Fin 3))(H:highestWeight wt p):
    orderedPairH p=C (highestEnergy wt)*p:=by
  have ⟨N,K⟩:=actual_highest_casimir wt p H
  rw [actual_flavor_casimir,N,occupation_C_scale,N,K]
  simp [highestEnergy,map_add,map_sub,map_mul,map_pow,map_ofNat]
  ring

#print axioms actual_highest_casimir
#print axioms actual_highest_energy
end AdS5CFT4.SUSY.SU2Holomorphic
