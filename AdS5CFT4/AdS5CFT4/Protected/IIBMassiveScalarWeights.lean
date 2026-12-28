import AdS5CFT4.Protected.IIBMassiveCharacterFactor
noncomputable section
namespace AdS5CFT4.Protected.IIBMassiveCharacter
open Polynomial Finset
open scoped Polynomial
def intPoly(x y:K):K[X]:=(1+C (x*y)*X)*(1+C (x*y⁻¹)*X)*(1+C (x⁻¹*y)*X)*(1+C (x⁻¹*y⁻¹)*X)
lemma pair_rec(a b:K)(H:a*b=1):(1+C a*X)*(1+C b*X)=pairPoly (a+b):=by
 have E:(C a:K[X])*C b=1:=by rw [←map_mul,H,map_one]
 calc
  _=1+(C a+C b)*X+(C a*C b)*X^2:=by ring
  _=_:=by rw [E,one_mul,←map_add];rfl
lemma pair_product(a b:K):pairPoly a*pairPoly b=1+C (a+b)*X+C (a*b+2)*X^2+C (a+b)*X^3+X^4:=by
 unfold pairPoly;simp only [map_add,map_mul,map_ofNat];ring
lemma actual_intPoly(x y:K)(hx:x≠0)(hy:y≠0):intPoly x y=1+C (spin x*spin y)*X+C (2+z x+z y)*X^2+C (spin x*spin y)*X^3+X^4:=by
 let a:=x*y+x⁻¹*y⁻¹
 let b:=x*y⁻¹+x⁻¹*y
 have A:a+b=spin x*spin y:=by unfold a b spin;ring
 have B:a*b=z x+z y:=by unfold a b z;field_simp [hx,hy]<;>ring
 calc
  _=((1+C (x*y)*X)*(1+C (x⁻¹*y⁻¹)*X))*((1+C (x*y⁻¹)*X)*(1+C (x⁻¹*y)*X)):=by unfold intPoly;ring
  _=pairPoly a*pairPoly b:=by rw [pair_rec _ _ (by field_simp [hx,hy]<;>ring),pair_rec _ _ (by field_simp [hx,hy]<;>ring)]
  _=_:=by rw [pair_product,A,B];rw [show z x+z y+2=2+z x+z y by ring]
def weightRead(E:ℕ→K)(m r:ℕ):K:=∑ a:Fin 5,∑ b:Fin 5,if (a:ℕ)+(b:ℕ)=2*m∧(a:ℕ)=(b:ℕ)+r then E a*E b else 0
def su2Scalar(E:ℕ→K)(m:ℕ):K:=weightRead E m 0-weightRead E m 2
lemma actual_projection(E:ℕ→K)(m:Fin 5):su2Scalar E m=![E 0^2,E 1^2-E 0*E 2,E 2^2-E 1*E 3,E 3^2-E 2*E 4,E 4^2] m:=by
 fin_cases m <;>norm_num [su2Scalar,weightRead,Fin.sum_univ_succ] <;>ring
def Achar(a b:K):K:=a*b+a+b+2
def Bchar(a b:K):K:=a^2+b^2+a*b+2*a+2*b
theorem actual_internal_scalar(x y:K)(hx:x≠0)(hy:y≠0)(m:Fin 5):su2Scalar (intPoly x y).coeff m=![1,Achar (z x) (z y),Bchar (z x) (z y),Achar (z x) (z y),1] m:=by
 rw [actual_projection,actual_intPoly x y hx hy]
 have T:(spin x*spin y)^2=(z x+2)*(z y+2):=by
   rw [mul_pow,show (spin x)^2=z x+2 by linear_combination z_spin x hx,show (spin y)^2=z y+2 by linear_combination z_spin y hy]
 have T2:(spin x)^2*(spin y)^2=(z x+2)*(z y+2):=by rw [←mul_pow,T]
 fin_cases m <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.succ_zero_eq_one,coeff_add,Polynomial.coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_X_pow] <;> norm_num <;> (try rw [T]) <;> (try simp only [Achar,Bchar]) <;> ring_nf <;> rw [T2] <;>ring
theorem actual_spin5_branch(a b:K):Bchar a b=((1+a+b)^2+(a^2+b^2-3))/2-1+(1+a+b)+1:=by unfold Bchar;ring
#print axioms actual_intPoly
#print axioms actual_projection
#print axioms actual_internal_scalar
#print axioms actual_spin5_branch
end AdS5CFT4.Protected.IIBMassiveCharacter
