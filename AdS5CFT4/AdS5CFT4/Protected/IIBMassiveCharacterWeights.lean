import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.IIBMassiveCharacter
open Polynomial Complex
open scoped Polynomial
abbrev K:=ℂ
def z(x:K):K:=x^2+(x⁻¹)^2
def spin(x:K):K:=x+x⁻¹
def e1(a b c d:K):K:=a+b+c+d
def e2(a b c d:K):K:=a*b+a*c+a*d+b*c+b*d+c*d
def e3(a b c d:K):K:=a*b*c+a*b*d+a*c*d+b*c*d
lemma z_spin(x:K)(H:x≠0):(spin x)^2-2=z x:=by unfold spin z;field_simp [H]<;>ring
lemma z_double(x:K)(H:x≠0):z (x^2)=z x^2-2:=by unfold z;field_simp [H]<;>ring
def pairPoly(a:K):K[X]:=1+C a*X+X^2
lemma actual_pairPoly(x:K)(H:x≠0):pairPoly (z x)=(1+C (x^2)*X)*(1+C ((x⁻¹)^2)*X):=by
 have E:(C (x^2):K[X])*C ((x⁻¹)^2)=1:=by rw [←map_mul,←mul_pow,mul_inv_cancel₀ H,one_pow,map_one]
 calc
  _=1+(C (x^2)+C ((x⁻¹)^2))*X+(C (x^2)*C ((x⁻¹)^2))*X^2:=by rw [E,one_mul,←map_add];rfl
  _=_:=by ring
lemma coeff_quad(p:K[X])(a:K)(k:ℕ):(p*pairPoly a).coeff k=p.coeff k+(if 1≤k then p.coeff (k-1)*a else 0)+(if 2≤k then p.coeff (k-2) else 0):=by
 rw [pairPoly,mul_add,mul_add,mul_one,←mul_assoc,show p*C a*X=p*C a*X^1 by simp]
 simp [coeff_add,coeff_mul_X_pow',coeff_mul_C]
 cases k with
 | zero => simp
 | succ k => simp [coeff_mul_X,coeff_mul_C]
def ext3(a b c d:K):K:=(((((1+X)*pairPoly a)*pairPoly b)*pairPoly c)*pairPoly d).coeff 3
theorem actual_ext3(a b c d:K):ext3 a b c d=4+e2 a b c d+3*e1 a b c d+e3 a b c d:=by
 unfold ext3 e1 e2 e3
 simp only [coeff_quad]
 norm_num [coeff_add,Polynomial.coeff_one,coeff_X] <;>ring
def chi44(a b c d:K):K:=((1+e1 a b c d)^2+(a^2+b^2+c^2+d^2-7))/2-1
lemma actual_vec_square_trace(x y z' w:K)(hx:x≠0)(hy:y≠0)(hz:z'≠0)(hw:w≠0):
 1+z (x^2)+z (y^2)+z (z'^2)+z (w^2)=(z x)^2+(z y)^2+(z z')^2+(z w)^2-7:=by rw [z_double x hx,z_double y hy,z_double z' hz,z_double w hw];ring
def charS(x y z' w:K):K:=spin x*spin y*spin z'*spin w
def bos(x y z' w:K):K:=chi44 (z x) (z y) (z z') (z w)+ext3 (z x) (z y) (z z') (z w)
def ferm(x y z' w:K):K:=e1 (z x) (z y) (z z') (z w)*charS x y z' w
def ch(x y z' w:K):K:=bos x y z' w+ferm x y z' w
theorem actual_bos(x y z' w:K):bos x y z' w=(e1 (z x) (z y) (z z') (z w))^2+4*e1 (z x) (z y) (z z') (z w)+e3 (z x) (z y) (z z') (z w):=by
 unfold bos;rw [actual_ext3];unfold chi44 e1 e2 e3;ring
#print axioms actual_pairPoly
#print axioms actual_ext3
#print axioms actual_vec_square_trace
#print axioms actual_bos
end AdS5CFT4.Protected.IIBMassiveCharacter
