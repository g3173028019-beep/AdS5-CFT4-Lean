import AdS5CFT4.Perturbative.S4MirrorOnePrimitiveLimit
import Mathlib.Algebra.Polynomial.Roots
/-! # Complex continuation of the actual Q=1 partial fraction identity.
Reuse the exact real polynomial certificates by Polynomial.funext and
aeval to the complex momentum. This is needed for genuine low-Q
dynamical pole coefficients, not a new fitted residue formula. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Polynomial

def rPairPoly(u:ℝ):Polynomial ℝ:=X^2+C (8-2*u)*X+C ((u+4)^2)
def pairNPoly(u:ℝ):Polynomial ℝ:=C (coeffA u)*X+C (coeffB u)
def oneCentralPoly:Polynomial ℝ:=C (-25975/388962)*(X+1)^3+C (3635/9261)*(X+1)^2-
  C (640/441)*(X+1)+C (64/21)

theorem actual_poly_certificate:
    oneCentralPoly*(rPairPoly rootU*rPairPoly rootV)+
      (pairNPoly rootU*rPairPoly rootV+pairNPoly rootV*rPairPoly rootU)*(X+1)^4=C (2359296/1225):=by
  apply Polynomial.funext
  intro t
  simp only [rPairPoly,pairNPoly,oneCentralPoly,eval_mul,eval_add,eval_sub,eval_pow,eval_C,eval_X,eval_one]
  change Cpoly t*(rpair rootU t*rpair rootV t)+
    ((coeffA rootU*t+coeffB rootU)*rpair rootV t+
     (coeffA rootV*t+coeffB rootV)*rpair rootU t)*(t+1)^4=_
  rw [Dpoly_pair,Npoly_pair,central_certificate]

def rpairC(u:ℝ)(t:ℂ):ℂ:=t^2+(8-2*(u:ℂ))*t+((u:ℂ)+4)^2
def pairNC(u:ℝ)(t:ℂ):ℂ:=(coeffA u:ℂ)*t+(coeffB u:ℂ)
def centralNC(t:ℂ):ℂ:=aeval t oneCentralPoly

theorem pair_eval(u:ℝ)(t:ℂ):aeval t (rPairPoly u)=rpairC u t:=by
  simp [rPairPoly,rpairC]
theorem pairN_eval(u:ℝ)(t:ℂ):aeval t (pairNPoly u)=pairNC u t:=by
  simp [pairNPoly,pairNC]
theorem complex_certificate(t:ℂ):
    centralNC t*(rpairC rootU t*rpairC rootV t)+
    (pairNC rootU t*rpairC rootV t+pairNC rootV t*rpairC rootU t)*(t+1)^4=2359296/1225:=by
  have E:=congrArg (fun p:Polynomial ℝ=>aeval t p) actual_poly_certificate
  simp only [map_add,map_mul,map_pow,pair_eval,pairN_eval,aeval_X,map_one,aeval_C] at E
  change _=((2359296/1225:ℝ):ℂ) at E
  push_cast at E
  exact E

theorem shifted_complex_product(q:ℂ):P (q/2+I)*P (q/2-I)=
    (1225/36864)*rpairC rootU (q^2)*rpairC rootV (q^2):=by
  rw [P_pair,P_pair]
  unfold rpairC rootU rootV
  push_cast
  ring_nf
  simp only [I_sq,show I^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,I_sq];norm_num,
    show I^6= -1 by rw [show (6:ℕ)=2*3 by decide,pow_mul,I_sq];norm_num,
    show I^8=1 by rw [show (8:ℕ)=2*4 by decide,pow_mul,I_sq];norm_num]
  ring

def centralC(q:ℂ):ℂ:=centralNC (q^2)/(q^2+1)^4
def pairC(u:ℝ)(q:ℂ):ℂ:=pairNC u (q^2)/rpairC u (q^2)

theorem one_complex_partial(q:ℂ)(D0:q^2+1≠0)
    (U:rpairC rootU (q^2)≠0)(V:rpairC rootV (q^2)≠0):
    oneKernel q=centralC q+pairC rootU q+pairC rootV q:=by
  rw [oneKernel,mul_assoc,shifted_complex_product]
  unfold D centralC pairC
  norm_num
  -- use a common nonzero denominator and the checked polynomial certificate
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 D0) U) V)
  have E:=complex_certificate (q^2)
  field_simp [D0,U,V]
  linear_combination -1225*E

theorem pair_complex_shift(a:ℝ)(q:ℂ):
    rpairC (a^2) (q^2)=((q-a)^2+4)*((q+a)^2+4):=by unfold rpairC;push_cast;ring

def atom(a:ℝ)(q:ℂ):ℂ:=((shiftC a:ℂ)*(q-a)+(shiftD (a^2):ℂ))/((q-a)^2+4)

theorem shiftC_neg(a:ℝ):shiftC (-a)= -shiftC a:=by
  unfold shiftC
  rw [neg_sq,show 4*(-a)*(a^2+4)= -(4*a*(a^2+4)) by ring,div_neg]
theorem pair_atoms {a:ℝ}(H:a≠0)(q:ℂ)
    (L:(q-a)^2+4≠0)(M:(q+a)^2+4≠0):
    pairC (a^2) q=atom a q+atom (-a) q:=by
  unfold pairC atom pairNC
  rw [pair_complex_shift,shiftC_neg,neg_sq]
  simp only [Complex.ofReal_neg,sub_neg_eq_add,shiftC,shiftD]
  push_cast
  have N:(a:ℂ)≠0:=by exact_mod_cast H
  have S:(a:ℂ)^2+4≠0:=by exact_mod_cast (show a^2+4≠0 by positivity)
  field_simp [N,S,L,M] <;>ring

end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.one_complex_partial
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.pair_atoms
