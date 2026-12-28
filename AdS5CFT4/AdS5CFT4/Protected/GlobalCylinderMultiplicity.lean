import AdS5CFT4.Protected.GlobalCylinderLayers
import AdS5CFT4.Protected.GlobalCylinderEndpoint
import Mathlib.Data.Nat.Choose.Basic
/-! Actual angular multiplicity in the binomial-pair expansion at
integer physical dimension Δ=d+2. This includes the complete regular
scalar KK tower and BF endpoint. Derive its finite differences and
compare with the independently measured global KG radial residue. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCylinder
open Real Finset
open scoped BigOperators

def binom(d n:ℕ):ℝ:=((n+d+1).choose (d+1):ℝ)

theorem binom_value(d n:ℕ):
 binom d n=((n+d+1).factorial:ℝ)/((n.factorial:ℝ)*((d+1).factorial:ℝ)):=by
 have E:=congrArg (fun a:ℕ=>(a:ℝ)) (Nat.add_choose_mul_factorial_mul_factorial n (d+1))
 unfold binom
 push_cast at E
 rw [show n+(d+1)=n+d+1 by omega] at E
 apply (eq_div_iff (by positivity)).2
 linear_combination E

theorem binom_zero(d:ℕ):binom d 0=1:=by simp [binom]

theorem binom_step(d n:ℕ):binom d (n+1)=((n:ℝ)+d+2)/(n+1)*binom d n:=by
 rw [binom_value,binom_value,show n+1+d+1=(n+d+1)+1 by omega,
   Nat.factorial_succ,Nat.factorial_succ n]
 push_cast
 field_simp [show (n:ℝ)+1≠0 by positivity,show (n.factorial:ℝ)≠0 by positivity,
   show ((d+1).factorial:ℝ)≠0 by positivity]
 <;>ring

def cftCoeff(d n l:ℕ):ℝ:=((l:ℝ)+1)*(d+1)*binom d n*binom d (n+l)/
  (((n:ℝ)+d+1)*(n+l+1))

theorem cftCoeff_positive(d n l:ℕ):0<cftCoeff d n l:=by
 unfold cftCoeff
 rw [binom_value,binom_value]
 positivity

theorem adjacent_physical(d m n:ℕ)(h:2*n≤m):
 adjacent (fun j=>binom d j*binom d (m-j)) n=cftCoeff d n (m-2*n):=by
 cases n with
 | zero=>
   simp only [adjacent,cftCoeff,binom_zero,zero_mul,zero_add,tsub_zero,Nat.cast_zero,one_mul,Nat.sub_zero]
   field_simp [show (d:ℝ)+1≠0 by positivity,show (m:ℝ)+1≠0 by positivity]
   <;>ring <;> rw [Nat.sub_zero]
 | succ n=>
   let l:=m-2*(n+1)
   have L:m=2*(n+1)+l:=by dsimp [l];omega
   have E:m-(n+1)=n+1+l:=by omega
   have F:m-n=(n+1+l)+1:=by omega
   have K:binom d n=(n+1:ℝ)/((n:ℝ)+d+2)*binom d (n+1):=by
     rw [binom_step d n]
     field_simp [show (n:ℝ)+1≠0 by positivity,show (n:ℝ)+d+2≠0 by positivity]
   change binom d (n+1)*binom d (m-(n+1))-binom d n*binom d (m-n)=
     ((l:ℝ)+1)*(d+1)*binom d (n+1)*binom d (n+1+l)/
      ((((n+1:ℕ):ℝ)+d+1)*(((n+1:ℕ):ℝ)+l+1))
   rw [E,F,K,binom_step d (n+1+l)]
   push_cast
   field_simp [show (n:ℝ)+d+2≠0 by positivity,show (n:ℝ)+1+l+1≠0 by positivity]
   <;>ring

/-- Exact ratios of the actual global residue and independent angular
multiplicity. The angular harmonic projector coefficient is handled
separately, rather than inserted into the radial mode normalization. -/
theorem radial_CFT_match {L:ℝ}(hL:0<L)(d l n:ℕ):
 ((l:ℝ)+1)*radialResidue L ((d:ℝ)+2) l n=(d+1)/L^3*cftCoeff d n l:=by
 -- The numerator has this factor only if the CFT multiplicity
 -- contains the square Gamma denominator, both fixed independently.
 rw [physical_radialResidue hL (by linarith [show 0≤(d:ℝ) by positivity] : 2≤(d:ℝ)+2)]
 unfold cftCoeff
 rw [binom_value,binom_value]
 have A:Gamma ((n:ℝ)+(d+2)-1)=((n+d).factorial:ℝ):=by
   rw [show (n:ℝ)+(d+2)-1=((n+d:ℕ):ℝ)+1 by push_cast;ring,Gamma_nat_eq_factorial]
 have B:Gamma ((n:ℝ)+l+(d+2))=((n+l+d+1).factorial:ℝ):=by
   rw [show (n:ℝ)+l+(d+2)=((n+l+d+1:ℕ):ℝ)+1 by push_cast;ring,Gamma_nat_eq_factorial]
 rw [A,B,show (d:ℝ)+2-1=(d:ℝ)+1 by ring,Gamma_nat_eq_factorial,
   show (n:ℝ)+l+2=((n+l+1:ℕ):ℝ)+1 by push_cast;ring,Gamma_nat_eq_factorial,
   Nat.factorial_succ (n+d),Nat.factorial_succ d,Nat.factorial_succ (n+l)]
 push_cast
 field_simp [hL.ne',show (n.factorial:ℝ)≠0 by positivity,
   show (d.factorial:ℝ)≠0 by positivity,show ((n+l).factorial:ℝ)≠0 by positivity,
   show (n:ℝ)+d+1≠0 by positivity,show (n:ℝ)+l+1≠0 by positivity,
   show (d:ℝ)+1≠0 by positivity]
 <;>ring

#print axioms adjacent_physical
#print axioms cftCoeff_positive
#print axioms radial_CFT_match
end AdS5CFT4.Protected.GlobalCylinder
