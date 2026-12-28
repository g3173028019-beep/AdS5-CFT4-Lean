import AdS5CFT4.Perturbative.BetheColorOrbitCount
import AdS5CFT4.Perturbative.TwoFlavorWick
import AdS5CFT4.Protected.KonishiN1CubicWick

/-! Independent measured free color norms of the same
quartic alternating-minus-adjacent and symmetric cubic
words. The finite-N power counts are actual Wick permutation
coefficients in the original Gaussian Gram. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Bethe334
open Finset
open AdS5CFT4.Perturbative.BetheColor (reps cycles_computed)
open AdS5CFT4.Protected.ColorLoops (loopPerm cycles)
open AdS5CFT4.Protected.Gaussian (inner)
open AdS5CFT4.Perturbative.TwoFlavorWick (operator measured_two_flavor)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sub_left inner_sub_right inner_add_left inner_add_right inner_conj)
open scoped ComplexConjugate

def wire4:Equiv.Perm (Fin 4) where
  toFun:=![1,2,3,0]
  invFun:=![3,0,1,2]
  left_inv:=by intro i;fin_cases i <;>decide
  right_inv:=by intro i;fin_cases i <;>decide
def word4(a:Bool):Fin 4→Bool:=if a then ![false,true,false,true] else ![false,false,true,true]

def matchCount(a b:Bool)(k:ℕ):ℕ:=
  ∑p:Equiv.Perm (Fin 4),if word4 b∘p=word4 a ∧ (reps (loopPerm wire4 wire4 p)).card=k then 1 else 0

set_option maxHeartbeats 1600000 in
theorem counted4(a b:Bool):matchCount a b 4=if a=b then if a then 2 else 1 else 0:=by
  cases a <;>cases b <;>decide +kernel
set_option maxHeartbeats 1600000 in
theorem counted2(a b:Bool):matchCount a b 2=if a=b then if a then 2 else 3 else 4:=by
  cases a <;>cases b <;>decide +kernel

set_option maxHeartbeats 1600000 in
theorem allowed_cycles(a b:Bool)(p:Equiv.Perm (Fin 4))(h:word4 b∘p=word4 a):
    (reps (loopPerm wire4 wire4 p)).card=4 ∨ (reps (loopPerm wire4 wire4 p)).card=2:=by
  have T:∀p:Equiv.Perm (Fin 4),word4 b∘p=word4 a→
      (reps (loopPerm wire4 wire4 p)).card=4 ∨ (reps (loopPerm wire4 wire4 p)).card=2:=by
    cases a <;>cases b <;>decide +kernel
  exact T p h

def op4(N:ℕ)(a:Bool):=operator (N:=N) (word4 a) wire4

theorem gram4(N:ℕ)(a b:Bool):
    inner (op4 N a) (op4 N b)=(matchCount a b 4:ℂ)*(N:ℂ)^4+
      (matchCount a b 2:ℂ)*(N:ℂ)^2:=by
  classical
  unfold op4
  rw [measured_two_flavor]
  unfold matchCount
  push_cast
  rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [cycles_computed]
  by_cases h:word4 b∘p=word4 a
  · rcases allowed_cycles a b p h with H|H <;>simp [h,H]
  · simp [h]

theorem adj_gram(N:ℕ):inner (op4 N false) (op4 N false)=(N:ℂ)^4+3*(N:ℂ)^2:=by
  rw [gram4,counted4,counted2]
  norm_num
theorem alt_gram(N:ℕ):inner (op4 N true) (op4 N true)=2*(N:ℂ)^4+2*(N:ℂ)^2:=by
  rw [gram4,counted4,counted2]
  norm_num
theorem cross_gram(N:ℕ):inner (op4 N true) (op4 N false)=4*(N:ℂ)^2:=by
  rw [gram4,counted4,counted2]
  norm_num

def parentColor(N:ℕ):=op4 N true-op4 N false

theorem measured_parentColor_norm(N:ℕ):
    inner (parentColor N) (parentColor N)=3*((N:ℂ)^4-(N:ℂ)^2):=by
  have E:inner (op4 N false) (op4 N true)=4*(N:ℂ)^2:=by
    rw [←inner_conj,cross_gram]
    simp only [map_mul,map_pow,map_natCast,map_ofNat]
  rw [parentColor,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,alt_gram,adj_gram,cross_gram,E]
  ring

open AdS5CFT4.Protected.KonishiN1 (Ftrace Rtrace measured_FF measured_RR measured_FR) in
theorem measured_symCube_norm(N:ℕ):
    inner (Ftrace N+Rtrace N) (Ftrace N+Rtrace N)=2*((N:ℂ)^3+N):=by
  have E:inner (Rtrace N) (Ftrace N)=(N:ℂ):=by rw [←inner_conj,measured_FR];simp
  rw [AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,measured_FF,measured_RR,measured_FR,E]
  ring
#print axioms gram4
#print axioms measured_parentColor_norm
#print axioms measured_symCube_norm
end AdS5CFT4.Perturbative.Bethe334
