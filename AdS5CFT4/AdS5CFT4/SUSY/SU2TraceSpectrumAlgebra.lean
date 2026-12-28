import AdS5CFT4.Perturbative.SU2TraceCommuting
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Exact rank-two holomorphic trace-coordinate oscillator
lowering operator. Its discriminant multiplication has a
genuine sl₂-type commutator with the original differential
vertex; the coefficient 12 is the finite-color contraction,
not a planar approximation. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2TraceSpectrum
open AdS5CFT4.Perturbative.SU2Trace
open Finset
open scoped BigOperators
local notation "A₀" => AdS5CFT4.Perturbative.SU2Trace.A
local notation "B₀" => AdS5CFT4.Perturbative.SU2Trace.B
local notation "C₀" => AdS5CFT4.Perturbative.SU2Trace.C

def dA (p:P3):P3:=MvPolynomial.pderiv 0 p
def dB (p:P3):P3:=MvPolynomial.pderiv 1 p
def dC (p:P3):P3:=MvPolynomial.pderiv 2 p

def lowerOp (p:P3):P3:=8*dA (dC p)-2*dB (dB p)
def degreeOp (p:P3):P3:=A₀*dA p+B₀*dB p+C₀*dC p
def physicalOp (p:P3):P3:=discr*lowerOp p

lemma lower_add (p q:P3):lowerOp (p+q)=lowerOp p+lowerOp q:=by
  simp only [lowerOp,dA,dB,dC,map_add];ring

lemma lower_scale(z:ℂ)(p:P3):lowerOp (MvPolynomial.C z*p)=MvPolynomial.C z*lowerOp p:=by
  simp only [lowerOp,dA,dB,dC,MvPolynomial.pderiv_C_mul];ring

lemma degree_add (p q:P3):degreeOp (p+q)=degreeOp p+degreeOp q:=by
  simp only [degreeOp,dA,dB,dC,map_add];ring

lemma degree_scale(z:ℂ)(p:P3):degreeOp (MvPolynomial.C z*p)=MvPolynomial.C z*degreeOp p:=by
  simp only [degreeOp,dA,dB,dC,MvPolynomial.pderiv_C_mul];ring

lemma degree_product(p q:P3):degreeOp (p*q)=p*degreeOp q+q*degreeOp p:=by
  simp only [degreeOp,dA,dB,dC,MvPolynomial.pderiv_mul];ring

lemma degree_discriminant:degreeOp discr=2*discr:=by
  simp [degreeOp,dA,dB,dC,discr,AdS5CFT4.Perturbative.SU2Trace.A,AdS5CFT4.Perturbative.SU2Trace.B,AdS5CFT4.Perturbative.SU2Trace.C,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_pow]
  ring

/-- Literal product rule for the finite-color trace
differential operator, with original discriminant. -/
theorem lower_discriminant_comm (p:P3):
    lowerOp (discr*p)=discr*lowerOp p+12*p+8*degreeOp p:=by
  have two:MvPolynomial.pderiv (1:Fin 3) (2:P3)=0:=(MvPolynomial.pderiv (1:Fin 3)).map_natCast 2
  simp [lowerOp,degreeOp,dA,dB,dC,discr,AdS5CFT4.Perturbative.SU2Trace.A,AdS5CFT4.Perturbative.SU2Trace.B,AdS5CFT4.Perturbative.SU2Trace.C,MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow,map_sub,two]
  ring

lemma degree_discr_pow (k:ℕ):degreeOp (discr^k)=2*(k:P3)*discr^k:=by
  induction k with
  | zero=>simp [degreeOp,dA,dB,dC,MvPolynomial.pderiv_one]
  | succ k IH=>rw [pow_succ,degree_product,IH,degree_discriminant,Nat.cast_succ];ring

lemma degree_discr_times (k:ℕ)(p:P3)(d:ℕ)(h:degreeOp p=(d:P3)*p):
    degreeOp (discr^k*p)=((d:P3)+2*(k:P3))*(discr^k*p):=by
  rw [degree_product,degree_discr_pow,h];ring

/-- Actual H=D L action through the raising operator D,
with the independently computed commutator [L,D]. -/
lemma actual_raising (p:P3)(d:ℕ)(ev:P3)
    (H:physicalOp p=ev*p)(E:degreeOp p=(d:P3)*p):
    physicalOp (discr*p)=(ev+12+8*(d:P3))*(discr*p):=by
  unfold physicalOp at H ⊢
  rw [lower_discriminant_comm,E]
  calc
    _=discr*(discr*lowerOp p)+discr*(12*p+8*((d:P3)*p)):=by ring
    _=_:=by rw [H];ring

def levelValue (d k:ℕ):ℂ:=4*(k:ℂ)*(2*(d:ℂ)-2*(k:ℂ)+1)

/-- Harmonic representative h of invariant polynomial
degree d generates real nonprotected eigenstates D^k h.
The original physical degree of the kth state is d+2k. -/
theorem actual_radial_tower (h:P3)(d:ℕ)(H:lowerOp h=0)
    (E:degreeOp h=(d:P3)*h)(k:ℕ):
    physicalOp (discr^k*h)=MvPolynomial.C (levelValue (d+2*k) k)*(discr^k*h):=by
  induction k with
  | zero=>simp [physicalOp,H,levelValue]
  | succ k IH=>
    have P:degreeOp (discr^k*h)=((d+2*k:ℕ):P3)*(discr^k*h):=by
      rw [degree_discr_times k h d E];push_cast;ring
    have Q:=actual_raising (discr^k*h) (d+2*k) _ IH P
    rw [show discr^(k+1)*h=discr*(discr^k*h) by rw [pow_succ];ring,Q]
    simp only [levelValue,Nat.cast_add,Nat.cast_mul,Nat.cast_succ,map_mul,map_add,map_sub,
      map_natCast,map_ofNat,map_one]
    ring

#print axioms lower_discriminant_comm
#print axioms actual_radial_tower
end AdS5CFT4.SUSY.SU2TraceSpectrum
