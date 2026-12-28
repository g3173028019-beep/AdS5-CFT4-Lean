import Mathlib.Tactic.LinearCombination
import AdS5CFT4.SUSY.CoulombSixFieldStrength
import AdS5CFT4.SUSY.CoulombSixHelicityDegree
/-! Literal three pairings of the four positive helicities, and
both assignments of the two positive pairs to the quartic vertices
carrying legs 0,1 respectively. The local six-gluon tree MHV
amplitude follows from the actual index sew, and not from the
postulated cancellation. Eq.(2.16) supplies the action-to-vertex
normalization (v4=4c11, v6=16c12). -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.CoulombSix
open Finset Polynomial
open scoped BigOperators

def pairing (k:Fin 3):Pair×Pair:=
  if k=0 then ((2,3),(4,5)) else if k=1 then ((2,4),(3,5)) else ((2,5),(3,4))
def pairPlus (v:S)(q:Pair):ℂ:=omegaRead (v q.1) (v q.2)
lemma pairPlus_read (v:S)(q:Pair):pairPlus v q=(bracket v q.1 q.2)^2 :=omega_spinor _ _
def pairPositive (v:S)(k:Fin 3):ℂ:=pairPlus v (pairing k).1*pairPlus v (pairing k).2
def assigned (k:Fin 3)(r:Fin 2):Pair×Pair:=if r=0 then pairing k else ((pairing k).2,(pairing k).1)
def exchanged (u v:S)(v4:ℂ)(k:Fin 3)(r:Fin 2):ℂ:=
  (Complex.I*v4)*(Complex.I*v4)*sew (u 0) (u 1)*
    pairPlus v (assigned k r).1*pairPlus v (assigned k r).2
def contact (u v:S)(v6:ℂ):ℂ:=
  Complex.I*v6*omegaRead (u 0) (u 1)*(∑k:Fin 3,pairPositive v k)
def amplitude (u v:S)(v4 v6:ℂ):ℂ:=
  contact u v v6+∑k:Fin 3,∑r:Fin 2,exchanged u v v4 k r

lemma assigned_sum (u v:S)(v4:ℂ)(k:Fin 3):
    (∑r:Fin 2,exchanged u v v4 k r)=
      (-4*Complex.I*v4^2)*omegaRead (u 0) (u 1)*pairPositive v k :=by
  simp [Fin.sum_univ_two,exchanged,assigned,actual_sewing,pairPositive]
  have I2:Complex.I^2=-1:=by rw [pow_two,Complex.I_mul_I]
  linear_combination (4*Complex.I*v4^2*omegaRead (u 0) (u 1)*
      pairPlus v (pairing k).1*pairPlus v (pairing k).2)*I2

theorem actual_amplitude (u v:S)(v4 v6:ℂ):
    amplitude u v v4 v6=Complex.I*(v6-4*v4^2)*(bracket u 0 1)^2*
      (∑k:Fin 3,pairPositive v k) :=by
  unfold amplitude contact
  simp_rw [assigned_sum]
  rw [←mul_sum,omega_spinor]
  unfold bracket
  ring

def pairedTerm (k:Fin 3):LocalTerm:=⟨[(0,1),(0,1)],
  [(pairing k).1,(pairing k).1,(pairing k).2,(pairing k).2]⟩
theorem physical_pair (k:Fin 3):physicalTerm 0 (pairedTerm k):=by
  refine ⟨by simp [pairedTerm],?_⟩
  intro i
  fin_cases k <;> fin_cases i <;> norm_num [pairedTerm,pairing,totalIncidence,incidence,mhvWeight]

def amplitudePolynomial (u v:S)(ξ:Weyl)(v4 v6:ℂ):Polynomial ℂ:=
  shiftedLocal u v ξ (fun _=>Complex.I*(v6-4*v4^2)) pairedTerm

theorem amplitude_polynomial_read (u v:S)(ξ:Weyl)(v4 v6 z:ℂ):
    (amplitudePolynomial u v ξ v4 v6).eval z=amplitude (shift u v ξ z) v v4 v6:=by
  rw [actual_amplitude]
  unfold amplitudePolynomial shiftedLocal
  simp only [eval_finsetSum,shiftedTerm,eval_mul,eval_C,pairedTerm,angleWord,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,mul_one,anglePoly_eval,squareWord]
  simp_rw [pairPositive,pairPlus_read,mul_sum]
  apply sum_congr rfl
  intro k _
  ring

#print axioms assigned_sum
#print axioms actual_amplitude
#print axioms physical_pair
#print axioms amplitude_polynomial_read
end AdS5CFT4.SUSY.Ward.CoulombSix
