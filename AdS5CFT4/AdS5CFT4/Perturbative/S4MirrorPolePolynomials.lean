import AdS5CFT4.Perturbative.S4MirrorRegularity
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
/-! # Actual complex fourth-order kinematic pole, polynomial coordinates
Put q=i(Q+h). The physical rational kernel has h^-4 times a regular
rational function whose exact numerator/denominator are polynomials
in h. Their first four coefficients are computed from literal products,
not an imported residue expression. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Polynomial Finset

def pim(y:ℂ):ℂ:=35*y^4/12+65*y^2/24+9/64
theorem P_imag(y:ℂ):P (I*y)=pim y:=by unfold P pim;ring_nf;simp only [I_sq,I_pow_four] <;>ring

def mk5 (a b c d e:ℂ):Polynomial ℂ:=C a+C b*X+C c*X^2+C d*X^3+C e*X^4
theorem mk5_eval(a b c d e h:ℂ):(mk5 a b c d e).eval h=a+b*h+c*h^2+d*h^3+e*h^4:=by
  simp [mk5]

theorem mk5_c0(a b c d e:ℂ):(mk5 a b c d e).coeff 0=a:=by simp [mk5]
theorem mk5_c1(a b c d e:ℂ):(mk5 a b c d e).coeff 1=b:=by simp [mk5,coeff_X_pow]
theorem mk5_c2(a b c d e:ℂ):(mk5 a b c d e).coeff 2=c:=by simp [mk5,coeff_X_pow]
theorem mk5_c3(a b c d e:ℂ):(mk5 a b c d e).coeff 3=d:=by simp [mk5,coeff_X_pow]

theorem coeff_two(p r:Polynomial ℂ):(p*r).coeff 2=p.coeff 0*r.coeff 2+p.coeff 1*r.coeff 1+p.coeff 2*r.coeff 0:=by
  rw [coeff_mul,show Finset.antidiagonal (2:ℕ)={(0,2),(1,1),(2,0)} by decide]
  simp <;>ring
theorem coeff_three(p r:Polynomial ℂ):(p*r).coeff 3=p.coeff 0*r.coeff 3+p.coeff 1*r.coeff 2+
    p.coeff 2*r.coeff 1+p.coeff 3*r.coeff 0:=by
  rw [coeff_mul,show Finset.antidiagonal (3:ℕ)={(0,3),(1,2),(2,1),(3,0)} by decide]
  simp <;>ring

def pShift(t:ℂ):Polynomial ℂ:=mk5 (pim t) (35*t^3/6+65*t/24) (35*t^2/8+65/96) (35*t/24) (35/192)
theorem pShift_eval(t h:ℂ):(pShift t).eval h=pim (t+h/2):=by rw [pShift,mk5_eval];unfold pim;ring

def pole4(Q:ℂ):Polynomial ℂ:=mk5 (16*Q^4) (32*Q^3) (24*Q^2) (8*Q) 1
theorem pole4_eval(Q h:ℂ):(pole4 Q).eval h=(2*Q+h)^4:=by rw [pole4,mk5_eval];ring

def cPoly(Q:ℂ):Polynomial ℂ:=mk5 (-2) (-(35*Q^2+115)*Q/36) (-(140*Q^2+115)/72) (-35*Q/24) (-35/96)
theorem cPoly_eval(Q h:ℂ):(cPoly Q).eval h=numFactor Q (I*(Q+h)):=by
  rw [cPoly,mk5_eval]
  unfold numFactor A D
  ring_nf
  simp only [I_sq,I_pow_four] <;>ring

def numerator(Q:ℂ):Polynomial ℂ:=C (16*Q^2)*cPoly Q*cPoly Q
def denominator(Q:ℂ):Polynomial ℂ:=pole4 Q*pShift (1/2)*pShift (-1/2)*pShift (Q+1/2)*pShift (Q-1/2)

theorem numerator_eval(Q h:ℂ):(numerator Q).eval h=16*Q^2*numFactor Q (I*(Q+h))^2:=by
  simp [numerator,cPoly_eval,pow_two,mul_assoc]
theorem denominator_eval(Q h:ℂ):(denominator Q).eval h=(2*Q+h)^4*R Q (I*(Q+h)):=by
  simp only [denominator,eval_mul,pole4_eval,pShift_eval,R]
  rw [show (I*(Q+h)-I*(Q-1))/2=I*(1/2+h/2) by ring,
    show (I*(Q+h)+I*(Q-1))/2=I*(Q-1/2+h/2) by ring,
    show (I*(Q+h)+I*(Q+1))/2=I*(Q+1/2+h/2) by ring,
    show (I*(Q+h)-I*(Q+1))/2=I*(-1/2+h/2) by ring]
  simp only [P_imag]
  ring

def Aminus(q:ℂ):ℂ:=35*q^4-70*q^3+85*q^2-50*q+12
def Aplus(q:ℂ):ℂ:=35*q^4+70*q^3+85*q^2+50*q+12
theorem A_shift(q:ℂ):Aplus q=Aminus (q+1):=by unfold Aplus Aminus;ring
theorem Aminus_p(q:ℂ):Aminus q=12*pim (q-1/2):=by unfold Aminus pim;ring
theorem Aplus_p(q:ℂ):Aplus q=12*pim (q+1/2):=by unfold Aplus pim;ring

def n0(q:ℂ):ℂ:=64*q^2
def n1(q:ℂ):ℂ:=80*q^3*(7*q^2+23)/9
def n2(q:ℂ):ℂ:=5*q^2*(245*q^6+1610*q^4+4661*q^2+1656)/81
def n3(q:ℂ):ℂ:=5*q^3*(980*q^4+4025*q^2+4157)/81

def d0(q:ℂ):ℂ:=q^4*Aminus q*Aplus q/9
def d1(q:ℂ):ℂ:=2*q^3*(1225*q^8+875*q^6+710*q^4-230*q^2+48)/3
def d2(q:ℂ):ℂ:= -q^2*(140875*q^10-2789850*q^8-1578525*q^6-1126420*q^4+264960*q^2-31104)/1296
def d3(q:ℂ):ℂ:= -q*(140875*q^10-707875*q^8-296350*q^6-205370*q^4+33120*q^2-1728)/216

theorem nc0(q:ℂ):(numerator q).coeff 0=n0 q:=by
  rw [numerator,mul_assoc,coeff_C_mul]
  simp [cPoly,mk5_c0,n0] <;>ring
theorem nc1(q:ℂ):(numerator q).coeff 1=n1 q:=by
  rw [numerator,mul_assoc,coeff_C_mul]
  simp [cPoly,mul_coeff_one,mk5_c0,mk5_c1,n1]
  ring
theorem nc2(q:ℂ):(numerator q).coeff 2=n2 q:=by
  rw [numerator,mul_assoc,coeff_C_mul]
  simp [cPoly,coeff_two,mul_coeff_one,mk5_c0,mk5_c1,mk5_c2,n2]
  ring
theorem nc3(q:ℂ):(numerator q).coeff 3=n3 q:=by
  rw [numerator,mul_assoc,coeff_C_mul]
  simp [cPoly,coeff_three,coeff_two,mul_coeff_one,mk5_c0,mk5_c1,mk5_c2,mk5_c3,n3]
  ring

theorem dc0(q:ℂ):(denominator q).coeff 0=d0 q:=by
  simp only [denominator,pole4,pShift,mul_coeff_zero,mk5_c0,d0,Aminus,Aplus,pim]
  ring
theorem dc1(q:ℂ):(denominator q).coeff 1=d1 q:=by
  simp only [denominator,pole4,pShift,mul_coeff_one,mul_coeff_zero,mk5_c0,mk5_c1,d1,pim]
  ring
theorem dc2(q:ℂ):(denominator q).coeff 2=d2 q:=by
  simp only [denominator,pole4,pShift,coeff_two,mul_coeff_one,mul_coeff_zero,mk5_c0,mk5_c1,mk5_c2,d2,pim]
  ring
set_option maxHeartbeats 600000 in
theorem dc3(q:ℂ):(denominator q).coeff 3=d3 q:=by
  simp only [denominator,pole4,pShift,coeff_three,coeff_two,mul_coeff_one,mul_coeff_zero,mk5_c0,mk5_c1,mk5_c2,mk5_c3,d3,pim]
  ring

end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.denominator_eval
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.dc3
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.nc3
