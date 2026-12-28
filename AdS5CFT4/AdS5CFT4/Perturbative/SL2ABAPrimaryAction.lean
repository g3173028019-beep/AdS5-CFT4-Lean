import AdS5CFT4.Perturbative.SL2ABACreation
import AdS5CFT4.Perturbative.QSCHahnJacobiReal
/-! # Actual noncompact two-site raising and antisymmetric creation.
On the monomial difference primary, K changes the primary spin by one
and also mixes the raised descendant two levels below. Its exact
coefficients match the independently established physical Hahn
recurrence; the cancellation will identify the actual ABA state. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.ABA
open MvPolynomial Complex
def x:P:=X 0
def y:P:=X 1
def primary(n:ℕ):P:=(x-y)^n
def a(n:ℕ):ℂ:= -((n:ℂ)+1)^3/(2*(2*(n:ℂ)+1))
def b(n:ℕ):ℂ:=((n:ℂ)+1)/(2*(2*(n:ℂ)+3))

theorem dx_primary(n:ℕ):pderiv (0:Fin 2) (primary n)=(n:P)*primary (n-1):=by
  simp [primary,x,y,pderiv_pow,pderiv_X_of_ne (by decide:(1:Fin 2)≠0)]

theorem dy_primary(n:ℕ):pderiv (1:Fin 2) (primary n)= -(n:P)*primary (n-1):=by
  simp [primary,x,y,pderiv_pow,pderiv_X_of_ne (by decide:(0:Fin 2)≠1),mul_neg]

theorem R_primary(n:ℕ):R (primary n)=((n:P)+1)*(x+y)*primary n:=by
  simp only [R_apply,plus_apply,dx_primary,dy_primary,x,y]
  cases n with
  | zero=>simp [primary,x,y]
  | succ n=>
    simp only [primary,x,y,Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    ring

theorem R_product_symmetric(p:P):
    R ((x+y)*p)=(x+y)*R p+(x^2+y^2)*p:=by
  simp only [R_apply,plus_apply,pderiv_mul,map_add,x,y,pderiv_X_self,
    pderiv_X_of_ne (by decide:(1:Fin 2)≠0),pderiv_X_of_ne (by decide:(0:Fin 2)≠1),
    add_zero,zero_add,one_mul]
  ring

theorem R_sq_primary(n:ℕ):R (R (primary n))=
    ((n:P)+1)*(((n:P)+2)*(x-y)^2+(4*(n:P)+6)*x*y)*primary n:=by
  rw [R_primary]
  have H:((n:P)+1)*(x+y)*primary n=((n:ℂ)+1) • ((x+y)*primary n):=by
    simp [MvPolynomial.smul_eq_C_mul,map_add,map_natCast]
    ring
  rw [H,map_smul,R_product_symmetric,R_primary]
  simp only [MvPolynomial.smul_eq_C_mul,map_add,map_natCast,map_one]
  ring

theorem K_differential(p:P):K p=
    x*y*(y-x)*pderiv (0:Fin 2) (pderiv (1:Fin 2) p)+
    x*y*(pderiv (0:Fin 2) p-pderiv (1:Fin 2) p)+
    C (1/2)*(y^2*pderiv (1:Fin 2) p-x^2*pderiv (0:Fin 2) p)+C (1/2)*(y-x)*p:=by
  simp only [K_apply,zero_apply,plus_apply,pderiv_mul,pderiv_pow,pderiv_C,map_add,
    pderiv_X_self,pderiv_X_of_ne (by decide:(1:Fin 2)≠0),pderiv_X_of_ne (by decide:(0:Fin 2)≠1),
    Nat.reduceSub,pow_one,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,x,y]
  ring

theorem K_primary_zero:K (primary 0)=C (a 0)*primary 1:=by
  rw [K_differential]
  simp [primary,a,neg_div,map_neg]
  ring

private theorem half_twice:(C (1/2:ℂ):P)*2=1:=by
  change C (1/2:ℂ)*C (2:ℂ)=1
  rw [←map_mul]
  norm_num

theorem K_primary_succ(n:ℕ):K (primary (n+1))=
    ((n:P)+1)^2*x*y*primary n-C (1/2)*((n:P)+2)*primary (n+2):=by
  rw [K_differential]
  simp only [dy_primary,dx_primary,Nat.add_sub_cancel,Nat.cast_succ]
  have H:pderiv (0:Fin 2) (-(↑n+1:P)*primary n)=-(↑n+1:P)*((n:P)*primary (n-1)):=by
    rw [pderiv_mul,dx_primary]
    simp
  rw [H]
  cases n with
  | zero=>
    simp [primary,one_div]
    have H0:=half_twice
    simp only [one_div] at H0
    linear_combination -x*y*H0
  | succ n=>
    simp only [primary,Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    linear_combination -(n+2:P)*x*y*(x-y)^(n+1)*half_twice

theorem a_b_beta(n:ℕ):a n*b n= -(AdS5CFT4.Perturbative.QSC.Hahn.jacBeta n:ℂ):=by
  unfold a b AdS5CFT4.Perturbative.QSC.Hahn.jacBeta
  push_cast
  have A:2*(n:ℂ)+1≠0:=by exact_mod_cast (show 2*n+1≠0 by omega)
  have B:2*(n:ℂ)+3≠0:=by exact_mod_cast (show 2*n+3≠0 by omega)
  field_simp [A,B] <;> ring

theorem K_primary_recurrence(n:ℕ):K (primary (n+1))=
    C (a (n+1))*primary (n+2)+C (b n)*R (R (primary n)):=by
  rw [K_primary_succ,R_sq_primary]
  have N:2*(n:ℂ)+3≠0:=by exact_mod_cast (show 2*n+3≠0 by omega)
  have D:2*(2*(n:ℂ)+3)≠0:=mul_ne_zero (by norm_num) N
  have B:b n*((n:ℂ)+1)*(4*(n:ℂ)+6)=((n:ℂ)+1)^2:=by
    unfold b
    rw [show 4*(n:ℂ)+6=2*(2*(n:ℂ)+3) by ring]
    calc
      _=((n:ℂ)+1)^2*((2*(2*(n:ℂ)+3))⁻¹*(2*(2*(n:ℂ)+3))):=by ring
      _=_:=by rw [inv_mul_cancel₀ D,mul_one]
  have A:a (n+1)+b n*((n:ℂ)+1)*((n:ℂ)+2)= -(1/2:ℂ)*((n:ℂ)+2):=by
    unfold a b
    push_cast
    rw [show 2*((n:ℂ)+1)+1=2*(n:ℂ)+3 by ring]
    calc
      _= (-((n:ℂ)+2)^3+((n:ℂ)+1)^2*((n:ℂ)+2))/(2*(2*(n:ℂ)+3)):=by ring
      _=_:=by apply (div_eq_iff D).mpr;ring
  have B0:=congrArg (C (σ:=Fin 2)) B
  have A0:=congrArg (C (σ:=Fin 2)) A
  simp only [map_mul,map_add,map_pow,map_natCast,map_one,map_ofNat,map_neg] at B0 A0
  have P0:primary (n+2)=(x-y)^2*primary n:=by unfold primary;rw [pow_add];ring
  rw [P0]
  linear_combination -x*y*primary n*B0-(x-y)^2*primary n*A0
end AdS5CFT4.Perturbative.SL2.ABA
#print axioms AdS5CFT4.Perturbative.SL2.ABA.K_primary_recurrence
#print axioms AdS5CFT4.Perturbative.SL2.ABA.a_b_beta
