import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.RomansSE5MixedMass
open Real Matrix Finset
open scoped BigOperators
/-- Original reduced scalar potential (Gauntlett–Varela 1003.5642 eqs3.11–12,3.36),
shifted U,V about Romans vacuum; h=sqrt(12)*rho, xi=rho, chi=i*rho,
axion=dilaton=0. Original reduced action physical input, selected scalar sector. -/
def pot(u v h:ℝ):ℝ:= -36*exp (-(14*u+2*v)/3)+9*exp ((-20*u+4*v)/3)+18*exp (-(32*u+8*v)/3)*(1-h^2/2)^2+9*exp (-(20*u+8*v)/3)*h^2
def A(p q:ℝ):ℝ:=-(14*p+2*q)/3
def B(p q:ℝ):ℝ:=(-20*p+4*q)/3
def Cexp(p q:ℝ):ℝ:=-(32*p+8*q)/3
def D(p q:ℝ):ℝ:=-(20*p+8*q)/3
def l(r t:ℝ):ℝ:=1+t*r
def sq(r t:ℝ):ℝ:=l r t^2
def quart(r t:ℝ):ℝ:=(1-l r t^2/2)^2
def dsq(r t:ℝ):ℝ:=2*l r t*r
def dquart(r t:ℝ):ℝ:=(-2)*(1-l r t^2/2)*l r t*r
lemma lJet(r t:ℝ):HasDerivAt (l r) r t:=by
  convert (((hasDerivAt_id' t).mul_const r).const_add (1:ℝ)) using 1
  · funext x;unfold l;ring
  · ring
lemma sqJet(r t:ℝ):HasDerivAt (sq r) (dsq r t) t:=by
  convert (lJet r t).fun_pow 2 using 1
  · rfl
  · unfold dsq;norm_num
lemma quartJet(r t:ℝ):HasDerivAt (quart r) (dquart r t) t:=by
  have d:=((((sqJet r t).div_const 2).const_sub 1).fun_pow 2)
  apply d.congr_deriv
  unfold dsq dquart sq;ring
lemma dsqJet(r:ℝ):HasDerivAt (dsq r) (2*r^2) 0:=by
  apply (((lJet r 0).const_mul 2).mul_const r).congr_deriv
  ring
lemma dquartJet(r:ℝ):HasDerivAt (dquart r) (r^2) 0:=by
  have d:=((((((sqJet r 0).div_const 2).const_sub 1).const_mul (-2)).mul (lJet r 0)).mul_const r)
  apply d.congr_deriv
  norm_num [sq,dsq,l];ring
lemma expJet(a t:ℝ):HasDerivAt (fun s=>exp (a*s)) (a*exp (a*t)) t:=by
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul a).exp
lemma prodJet(a:ℝ)(g dg:ℝ→ℝ)(t:ℝ)(hg:HasDerivAt g (dg t) t):
    HasDerivAt (fun s=>exp (a*s)*g s) (exp (a*t)*(a*g t+dg t)) t:=by
  apply ((expJet a t).mul hg).congr_deriv
  ring
lemma slopeJet(a:ℝ)(g dg:ℝ→ℝ)(ddg:ℝ)(hg:HasDerivAt g (dg 0) 0)(hdd:HasDerivAt dg ddg 0):
    HasDerivAt (fun s=>exp (a*s)*(a*g s+dg s)) (a^2*g 0+2*a*dg 0+ddg) 0:=by
  apply ((expJet a 0).mul ((hg.const_mul a).add hdd)).congr_deriv
  norm_num;ring
def path(p q r t:ℝ):ℝ:= -36*exp (A p q*t)+9*exp (B p q*t)+18*(exp (Cexp p q*t)*quart r t)+9*(exp (D p q*t)*sq r t)
lemma actual_path(p q r t:ℝ):pot (t*p) (t*q) (1+t*r)=path p q r t:=by
  unfold pot path A B Cexp D quart sq l
  rw [show -(14*(t*p)+2*(t*q))/3= (-(14*p+2*q)/3)*t by ring,
      show (-20*(t*p)+4*(t*q))/3=((-20*p+4*q)/3)*t by ring,
      show -(32*(t*p)+8*(t*q))/3=(-(32*p+8*q)/3)*t by ring,
      show -(20*(t*p)+8*(t*q))/3=(-(20*p+8*q)/3)*t by ring]
  ring
def slope(p q r t:ℝ):ℝ:= -36*(A p q*exp (A p q*t))+9*(B p q*exp (B p q*t))+18*(exp (Cexp p q*t)*(Cexp p q*quart r t+dquart r t))+9*(exp (D p q*t)*(D p q*sq r t+dsq r t))
lemma pathJet(p q r t:ℝ):HasDerivAt (path p q r) (slope p q r t) t:=by
  exact ((((expJet (A p q) t).const_mul (-36)).add ((expJet (B p q) t).const_mul 9)).add ((prodJet (Cexp p q) (quart r) (dquart r) t (quartJet r t)).const_mul 18)).add ((prodJet (D p q) (sq r) (dsq r) t (sqJet r t)).const_mul 9)
theorem actual_vacuum(p q r:ℝ):pot 0 0 1= -27/2 ∧ HasDerivAt (fun t=>pot (t*p) (t*q) (1+t*r)) 0 0:=by
  constructor
  · norm_num [pot]
  · simp_rw [actual_path]
    apply (pathJet p q r 0).congr_deriv
    norm_num [slope,A,B,Cexp,D,quart,sq,dquart,dsq,l];ring
theorem actual_Hessian(p q r:ℝ):HasDerivAt (fun t=>deriv (fun x=>pot (x*p) (x*q) (1+x*r)) t) (528*p^2+192*p*q+144*p*r+96*q^2+36*r^2) 0:=by
  simp_rw [actual_path]
  have E:(fun t=>deriv (path p q r) t)=slope p q r:=funext fun t=>(pathJet p q r t).deriv
  rw [E]
  have h1:=((expJet (A p q) 0).const_mul (A p q)).const_mul (-36)
  have h2:=((expJet (B p q) 0).const_mul (B p q)).const_mul 9
  have h3:=(slopeJet (Cexp p q) (quart r) (dquart r) (r^2) (quartJet r 0) (dquartJet r)).const_mul 18
  have h4:=(slopeJet (D p q) (sq r) (dsq r) (2*r^2) (sqJet r 0) (dsqJet r)).const_mul 9
  apply (((h1.add h2).add h3).add h4).congr_deriv
  norm_num [A,B,Cexp,D,quart,sq,dquart,dsq,l];ring
abbrev I:=Fin 3
def G:Matrix I I ℝ:=!![56/3,8/3,0;8/3,8/3,0;0,0,2]
def Hess:Matrix I I ℝ:=!![528,96,72;96,96,0;72,0,36]
def M:Matrix I I ℝ:=!![24,0,4;8,32,-4;32,0,16]
def modes:Matrix I I ℝ:=!![-1,0,1;1,1,0;4,0,2]
def qform(K:Matrix I I ℝ)(p q r:ℝ):ℝ:=∑i:I,∑j:I,(![p,q,r] i)*K i j*(![p,q,r] j)
/-- Source kinetic -28/3 dU² -8/3 dU dV -4/3 dV² -8 e^(-4U)dρ²;
at vacuum e^(-4U0)=3/2,h=sqrt(12)ρ so -1/2 G(dfields)^2. -/
theorem actual_kinetic(p q r:ℝ):qform G p q r=16*p^2+(8/3)*(p+q)^2+2*r^2:=by
  norm_num [qform,G,Fin.sum_univ_succ];ring
theorem actual_hess_matrix(p q r:ℝ):qform Hess p q r=528*p^2+192*p*q+144*p*r+96*q^2+36*r^2:=by
  norm_num [qform,Hess,Fin.sum_univ_succ];ring
/-- Einstein vacuum R_μν=(V/3)g gives L5²=8/9. Generalized mass M=L5²G⁻¹Hess. -/
theorem actual_generalized_mass:G*M=(8/9:ℝ)•Hess:=by
  ext i j;fin_cases i <;> fin_cases j <;> norm_num [G,M,Hess,Matrix.mul_apply,Fin.sum_univ_succ]
theorem actual_mass_basis:M*modes=modes*diagonal ![8,32,32] ∧ modes.det= -6 ∧ G.det=256/3:=by
  constructor
  · ext i j;fin_cases i <;> fin_cases j <;> norm_num [M,modes,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.diagonal]
  constructor <;> norm_num [modes,G,Matrix.det_fin_three]
#print axioms actual_vacuum
#print axioms actual_Hessian
#print axioms actual_kinetic
#print axioms actual_generalized_mass
#print axioms actual_mass_basis
end AdS5CFT4.Moduli.RomansSE5MixedMass
