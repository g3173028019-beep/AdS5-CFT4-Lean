import AdS5CFT4.SUSY.GaussEquation
import Mathlib.Algebra.Polynomial.Eval.Defs

noncomputable section
namespace AdS5CFT4.Protected.StrongTwistFourFinite
open Polynomial Finset AdS5CFT4.SUSY.Blocks FormalMultilinearSeries

/-- Complete homogeneous divided differences with x+y=x*y=U. -/
def hom : ℕ→ℂ[X]
 | 0 => 1
 | 1 => X
 | n+2 => X*(hom (n+1)-hom n)

theorem hom_eval (n:ℕ){u x y:ℂ}(S:x+y=u)(P:x*y=u):
 eval u (hom n)*(x-y)=x^(n+1)-y^(n+1):=by
 induction n using Nat.twoStepInduction with
 | zero=>simp [hom]
 | one=>simp only [hom,eval_X];rw [←S];ring
 | more n H K=>
   simp only [hom,eval_mul,eval_X,eval_sub]
   calc u*(eval u (hom (n+1))-eval u (hom n))*(x-y)=u*(eval u (hom (n+1))*(x-y)-eval u (hom n)*(x-y)):=by ring
    _=u*(x^(n+1+1)-y^(n+1+1)-(x^(n+1)-y^(n+1))):=by rw [K,H]
    _=(x+y)*(x^(n+1+1)-y^(n+1+1))-x*y*(x^(n+1)-y^(n+1)):=by rw [S,P];ring
    _=x^(n+2+1)-y^(n+2+1):=by simp only [pow_succ];ring

lemma raised_eval (k n:ℕ){u x y:ℂ}(S:x+y=u)(P:x*y=u):
 eval u (X^k*hom n)*(x-y)=x^(k+n+1)*y^k-y^(k+n+1)*x^k:=by
 rw [eval_mul,eval_pow,eval_X,mul_assoc,hom_eval n S P,←P,mul_pow,show k+n+1=k+(n+1) by omega,pow_add,pow_add]
 ring

def atom (r s:ℕ):ℂ[X]:=if s<r then X^s*hom (r-s-1) else if r<s then -(X^r*hom (s-r-1)) else 0

theorem literal_atom (r s:ℕ){u x y:ℂ}(S:x+y=u)(P:x*y=u):
 eval u (atom r s)*(x-y)=x^r*y^s-y^r*x^s:=by
 unfold atom
 split_ifs with h j
 · simpa [show s+(r-s-1)+1=r by omega] using raised_eval s (r-s-1) S P
 · rw [eval_neg,neg_mul,raised_eval r (s-r-1) S P,show r+(s-r-1)+1=s by omega];ring
 · have E:r=s:=by omega
   simp [E];ring

lemma hom0_large (n:ℕ)(H:1≤n):(hom n).coeff 0=0:=by
 cases n with
 | zero=>omega
 | succ n=>cases n <;> simp [hom]
lemma hom1_large (n:ℕ)(H:3≤n):(hom n).coeff 1=0:=by
 obtain ⟨k,rfl⟩:∃k:ℕ,n=k+3:=⟨n-3,by omega⟩
 rw [show k+3=(k+1)+2 by omega,hom,show (1:ℕ)=0+1 by rfl,coeff_X_mul,coeff_sub,
     hom0_large _ (by omega),hom0_large _ (by omega),sub_zero]
lemma raised_large (k n:ℕ)(H:3≤2*k+n):
 (X^k*hom n).coeff 0=0∧(X^k*hom n).coeff 1=0:=by
 cases k with
 | zero=>simpa using And.intro (hom0_large n (by omega)) (hom1_large n (by omega))
 | succ k=>
   cases k with
   | zero=>simpa using (hom0_large n (by omega))
   | succ k=>simp [coeff_X_pow_mul',show ¬k+1+1≤0 by omega,show ¬k+1+1≤1 by omega]

theorem large_atom (r s:ℕ)(H:4≤r+s):
 (atom r s).coeff 0=0∧(atom r s).coeff 1=0:=by
 unfold atom
 split_ifs with h j
 · exact raised_large s (r-s-1) (by omega)
 · simpa [coeff_neg] using raised_large r (s-r-1) (by omega)
 · simp

/-- Actual source Gauss coefficients. At twist 2, multiplying G_(1,l) by U
leaves atoms x^(l+1+i)y^j, with high F(l+3,l+3;2l+6) and low F(2,2;4). -/
def gc (a:ℂ)(j:ℕ):ℂ:=(gauss a a (2*a)).coeff j
def jet (l:ℕ):ℂ[X]:=∑i∈range 3,∑j∈range 3,C (gc ((l:ℂ)+3) i*gc 2 j)*atom (l+1+i) j

lemma gc0 (a:ℂ):gc a 0=1:=by simp [gc,gauss,ordinaryHypergeometricSeries,ordinaryHypergeometricCoefficient]
lemma gc2:gc 2 1=1∧gc 2 2=9/10:=by norm_num [gc,gauss,ordinaryHypergeometricSeries,ordinaryHypergeometricCoefficient,ascPochhammer_succ_eval]
lemma gc3:gc 3 1=3/2∧gc 3 2=12/7:=by norm_num [gc,gauss,ordinaryHypergeometricSeries,ordinaryHypergeometricCoefficient,ascPochhammer_succ_eval]

theorem actual_omitted (l i j:ℕ)(H:i≥3∨j≥3∨l≥4):
 (C (gc ((l:ℂ)+3) i*gc 2 j)*atom (l+1+i) j).coeff 0=0∧
 (C (gc ((l:ℂ)+3) i*gc 2 j)*atom (l+1+i) j).coeff 1=0:=by
 have A:=large_atom (l+1+i) j (by omega)
 simp only [coeff_C_mul,A.1,A.2,mul_zero,and_self]

theorem actual_scalar_jet:(jet 0).coeff 0=1∧(jet 0).coeff 1=27/70:=by
 simp only [jet,Finset.sum_range_succ,coeff_add,coeff_C_mul,coeff_zero,zero_add]
 norm_num [gc0,gc3.1,gc3.2,gc2.1,gc2.2,atom,hom,coeff_sub,coeff_X_pow_mul',coeff_X_mul]
 change (1:ℂ[X]).coeff 1 + -(9/10)+3+ -(12/7)=27/70
 rw [Polynomial.coeff_one];norm_num

theorem actual_spin_two_jet:(jet 2).coeff 0=0∧(jet 2).coeff 1= -1:=by
 have k : ∀ i j:ℕ, i+j≠0 → (atom (2+1+i) j).coeff 0=0∧(atom (2+1+i) j).coeff 1=0:=by intro i j D;exact large_atom _ _ (by omega)
 simp only [jet,Finset.sum_range_succ,coeff_add,coeff_C_mul,coeff_zero,zero_add]
 norm_num [k,gc0,atom,hom,coeff_sub,coeff_X_pow_mul',coeff_X_mul]

def freeWeight (l:ℕ):ℂ:=8*((l+2).factorial:ℂ)^2/((2*l+4).factorial:ℂ)
theorem actual_twist_two_finite:freeWeight 0*(jet 0).coeff 1+freeWeight 2*(jet 2).coeff 1=2/5:=by
 rw [actual_scalar_jet.2,actual_spin_two_jet.2]
 norm_num [freeWeight,Nat.factorial]

/-- Source's physical free coefficient and measured original shell slope.
The twist-two long multiplets cancel at strong coupling; the unit long
spin-zero twist-four Gauss leading constant has zero dimension derivative.
Those standard physical OPE identifications, not a new contour theorem. -/
def freeTwistFour:ℂ:=4*((3:ℕ).factorial:ℂ)^2/(3*((6:ℕ).factorial:ℂ))
theorem physical_primary_read (Aint A1:ℂ)
 (H:Aint=32*(-1/150:ℂ)+freeWeight 0*(jet 0).coeff 1+freeWeight 2*(jet 2).coeff 1)
 (K:A1=Aint+freeTwistFour):Aint=14/75∧A1=19/75:=by
 have R:=actual_twist_two_finite
 have E:Aint=14/75:=by linear_combination H+R
 rw [K,E]
 norm_num [freeTwistFour,Nat.factorial]

#print axioms literal_atom
#print axioms actual_omitted
#print axioms actual_twist_two_finite
#print axioms physical_primary_read
end AdS5CFT4.Protected.StrongTwistFourFinite
