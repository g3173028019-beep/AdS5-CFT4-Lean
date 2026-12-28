import AdS5CFT4.Protected.SingleParticleCenter
import Mathlib.Algebra.Polynomial.Derivative

/-! A true symbolic translation by a central scalar on every
matrix entry, not just a statement about an annihilator in a
formal Fock space. If the actual holomorphic center derivative
is zero, the original polynomial is constant on the center
translation line, hence equals its traceless projection. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (P centerDeriv)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (EdgeColor)
open scoped Classical

def shiftSlot(N:ℕ)(e:EdgeColor N):Polynomial (P N):=
 Polynomial.C (X e)+if e.1=e.2 then Polynomial.X else 0
def shiftPolynomial(N:ℕ):P N→ₐ[ℂ] Polynomial (P N):=aeval (shiftSlot N)
lemma shift_X(N:ℕ)(e:EdgeColor N):shiftPolynomial N (X e)=shiftSlot N e:=aeval_X _ _

lemma center_X(N:ℕ)(e:EdgeColor N):
 centerDeriv (X e:P N)=if e.1=e.2 then 1 else 0:=by
 rcases e with ⟨i,j⟩
 by_cases h:i=j
 · subst j;simp [centerDeriv,pderiv_X,Pi.single_apply]
 · simp [centerDeriv,pderiv_X,Pi.single_apply,h,Ne.symm h,ite_and]

lemma derivative_slot(N:ℕ)(e:EdgeColor N):Polynomial.derivative (shiftSlot N e)=
 shiftPolynomial N (centerDeriv (X e)):=by
 rw [center_X]
 unfold shiftSlot
 split_ifs with h
 · simp
 · simp

theorem actual_shift_derivative(N:ℕ)(F:P N):
 Polynomial.derivative (shiftPolynomial N F)=shiftPolynomial N (centerDeriv F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>
  rw [center_C,map_zero]
  simp [shiftPolynomial,aeval_C,Polynomial.algebraMap_apply]
 | add F G hf hg=>
  rw [map_add,Polynomial.derivative_add,hf,hg]
  have E:centerDeriv (F+G)=centerDeriv F+centerDeriv G:=by simp [centerDeriv,sum_add_distrib]
  rw [E,map_add]
 | mul_X F e hf=>
  rw [map_mul,Polynomial.derivative_mul,hf,shift_X,derivative_slot,center_mul,map_add,map_mul,map_mul]
  rw [shift_X]
 
def translated(N:ℕ)(t:P N):P N→ₐ[ℂ] P N:=
 aeval (fun e:EdgeColor N=>X e+if e.1=e.2 then t else 0)
lemma actual_shift_eval(N:ℕ)(F t:P N):
 Polynomial.eval t (shiftPolynomial N F)=translated N t F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp [shiftPolynomial,translated,aeval_C,Polynomial.algebraMap_apply]
 | add F G hf hg=>rw [map_add,Polynomial.eval_add,hf,hg,map_add]
 | mul_X F e hf=>
  rw [map_mul,Polynomial.eval_mul,hf,shift_X,map_mul]
  unfold shiftSlot
  rw [Polynomial.eval_add,Polynomial.eval_C,translated,aeval_X]
  split_ifs <;> simp

lemma translated_zero(N:ℕ)(F:P N):translated N 0 F=F:=by
 unfold translated
 have E:(fun e:EdgeColor N=>X e+if e.1=e.2 then (0:P N) else 0)=(X:EdgeColor N→P N):=by funext e;simp
 rw [E,aeval_X_left_apply]

theorem center_shift_invariant{N:ℕ}(F:P N)(h:centerDeriv F=0)(t:P N):
 translated N t F=F:=by
 have H:=actual_shift_derivative N F
 rw [h,map_zero] at H
 have E:=Polynomial.eq_C_of_derivative_eq_zero H
 rw [←actual_shift_eval, E,Polynomial.eval_C]
 have Z:=actual_shift_eval N F 0
 rw [E,Polynomial.eval_C,translated_zero] at Z
 exact Z

theorem center_means_traceless{N:ℕ}(F:P N)(h:centerDeriv F=0):
 Traceless.project N F=F:=by
 let t:= -(C ((N:ℂ)⁻¹)*Traceless.traceCoord N)
 have E:translated N t=Traceless.project N:=by
  apply MvPolynomial.algHom_ext
  intro e
  unfold translated Traceless.project
  simp only [aeval_X]
  unfold t
  split_ifs <;>ring
 rw [←E]
 exact center_shift_invariant F h t

theorem particle_true_traceless{N J:ℕ}(hN:J≤N)(hJ:2≤J):
 Traceless.project N (particle N J)=particle N J:=
 center_means_traceless _ (single_particle_center_ground hN hJ)

theorem projected_true_traceless{N J:ℕ}(hN:J≤N)(hJ:2≤J):
 Traceless.project N (projectedSingle N J)=projectedSingle N J:=
 center_means_traceless _ (projected_center_ground hN hJ)

#print axioms actual_shift_derivative
#print axioms center_shift_invariant
#print axioms projected_true_traceless
end AdS5CFT4.Protected.SingleParticle
