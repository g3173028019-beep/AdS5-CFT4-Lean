import AdS5CFT4.SUSY.RChannelLegendre
import Mathlib.RingTheory.Polynomial.ShiftedLegendre

/-! Match the actually constructed terminating Gauss
polynomial to Mathlib's independently defined integer
shifted Legendre coefficients. This enables exact Rodrigues
and real integral normalization without postulating orthogonality. -/
noncomputable section
open Polynomial
namespace AdS5CFT4.SUSY.RChannel

def combCoeff(n k:ℕ):ℂ:=(-1:ℂ)^k*(n.choose k)*((n+k).choose n)
lemma comb_step(n k:ℕ):
 combCoeff n (k+1)*((k:ℂ)+1)^2=
 combCoeff n k*((k:ℂ)*(k+1)-(n:ℂ)*(n+1)):=by
 by_cases hk:k≤n
 · have E:((n.choose (k+1):ℕ):ℂ)*((k:ℂ)+1)=
       (n.choose k:ℂ)*((n:ℂ)-k):=by
    exact_mod_cast Nat.choose_succ_right_eq n k
   have F:(((n+k+1).choose n:ℕ):ℂ)*((k:ℂ)+1)=
       ((n+k).choose n:ℂ)*((n:ℂ)+k+1):=by
    have H:=Nat.choose_mul_succ_eq (n+k) n
    rw [show n+k+1-n=k+1 by omega] at H
    exact_mod_cast H.symm
   unfold combCoeff
   rw [←Nat.add_assoc,pow_succ]
   calc
    _=(-1:ℂ)^k*(-1)*((n.choose (k+1):ℂ)*(k+1))*
       (((n+k+1).choose n:ℂ)*(k+1)):=by ring
    _=_:=by rw [E,F];ring
 · have hn:n<k:=Nat.lt_of_not_ge hk
   simp [combCoeff,Nat.choose_eq_zero_of_lt hn,Nat.choose_eq_zero_of_lt (hn.trans (Nat.lt_succ_self k))]

theorem same_coeff(n k:ℕ):coeff n k=combCoeff n k:=by
 induction k with
 | zero=>simp [coeff,combCoeff]
 | succ k IH=>
   have z:((k:ℂ)+1)^2≠0:=pow_ne_zero _ (by exact_mod_cast (by omega : k+1≠0))
   apply mul_right_cancel₀ z
   rw [coeff_step,comb_step,IH]

theorem same_leg(n:ℕ):leg n=(shiftedLegendre n).map (Int.castRingHom ℂ):=by
 ext k
 rw [leg_coeff,same_coeff,coeff_map,coeff_shiftedLegendre]
 simp [combCoeff]

def realLeg(n:ℕ):ℝ[X]:=(shiftedLegendre n).map (Int.castRingHom ℝ)
theorem realLeg_map(n:ℕ):(realLeg n).map Complex.ofRealHom=leg n:=by
 rw [same_leg,realLeg,map_map]
 congr 1
theorem real_degree(n:ℕ):(realLeg n).natDegree=n:=by
 unfold realLeg
 rw [natDegree_map_eq_of_injective Int.cast_injective,natDegree_shiftedLegendre]

def rod(n:ℕ):ℝ[X]:=X^n*(1-X)^n
theorem rodrigues(n:ℕ):derivative^[n] (rod n)=C (n.factorial:ℝ)*realLeg n:=by
 have E:=congrArg (fun p:ℤ[X]=>p.map (Int.castRingHom ℝ)) (factorial_mul_shiftedLegendre_eq n)
 rw [←iterate_derivative_map] at E
 simpa [rod,realLeg,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,C_eq_natCast] using E.symm

#print axioms same_leg
#print axioms rodrigues
end AdS5CFT4.SUSY.RChannel
