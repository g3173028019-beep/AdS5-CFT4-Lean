import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-! Actual degree-two and degree-four SO(9) scalar zonal partial
waves. The homogeneous ambient polynomials on nine genuine
Cartesian coordinates are harmonic by literal derivative
contractions. Their unit-sphere restrictions are normalized
at the beam direction to one (a convenient Gegenbauer basis). -/
noncomputable section
namespace AdS5CFT4.Protected.StringPole
open MvPolynomial Finset
open scoped Classical
abbrev P9:=MvPolynomial (Fin 9) ℝ

def rSq:P9:=∑i:Fin 9,X i^2
def axial:P9:=X 0
def lap9(p:P9):P9:=∑i:Fin 9,pderiv i (pderiv i p)

@[simp] lemma pderiv_number(i:Fin 9)(n:ℕ):pderiv i (n:P9)=0:=(pderiv i).map_natCast n
@[simp] lemma pderiv_two(i:Fin 9):pderiv i (2:P9)=0:=(pderiv i).map_natCast 2
@[simp] lemma pderiv_four(i:Fin 9):pderiv i (4:P9)=0:=(pderiv i).map_natCast 4

lemma radius_deriv(i:Fin 9):pderiv i rSq=2*X i:=by
 unfold rSq
 simp only [map_sum,pderiv_pow,pderiv_X,Pi.single_apply,mul_ite,mul_one,mul_zero,pow_one]
 simp [eq_comm]

lemma radius_second(i:Fin 9):pderiv i (pderiv i rSq)=2:=by
 rw [radius_deriv]
 simp

lemma lap_radiusSq:lap9 rSq=18:=by unfold lap9;simp_rw [radius_second];norm_num

lemma lap_axial2:lap9 (axial^2)=2:=by
 have E(i:Fin 9):pderiv i (pderiv i (axial^2))=if i=0 then 2 else 0:=by
  by_cases H:i=0
  · subst i;simp [axial,pderiv_pow]
  · simp [axial,pderiv_pow,H,Ne.symm H]
 unfold lap9
 simp_rw [E]
 simp

lemma lap_axial4:lap9 (axial^4)=12*axial^2:=by
 have E(i:Fin 9):pderiv i (pderiv i (axial^4))=if i=0 then 12*axial^2 else 0:=by
  by_cases H:i=0
  · subst i;simp [axial,pderiv_pow];ring
  · simp [axial,pderiv_pow,H,Ne.symm H]
 unfold lap9
 simp_rw [E]
 simp

lemma lap_radius4:lap9 (rSq^2)=44*rSq:=by
 have D(i:Fin 9):pderiv i (rSq^2)=4*rSq*X i:=by
  rw [pderiv_pow,radius_deriv];simp;ring
 have E(i:Fin 9):pderiv i (pderiv i (rSq^2))=8*X i^2+4*rSq:=by
  rw [D]
  simp [pderiv_mul,radius_deriv]
  ring
 unfold lap9
 simp_rw [E]
 rw [sum_add_distrib,←mul_sum,←rSq,sum_const,nsmul_eq_mul]
 norm_num
 ring

lemma lap_axial2radius:lap9 (axial^2*rSq)=2*rSq+26*axial^2:=by
 have E(i:Fin 9):pderiv i (pderiv i (axial^2*rSq))=
   (if i=0 then 2*rSq+8*axial^2 else 0)+2*axial^2:=by
  by_cases H:i=0
  · subst i
    have D:pderiv 0 (axial^2*rSq)=2*axial*rSq+2*axial^3:=by
     rw [pderiv_mul,radius_deriv]
     simp [axial,pderiv_pow];ring
    rw [D]
    simp [pderiv_mul,pderiv_pow,radius_deriv,axial];ring
  · simp [axial,H,Ne.symm H,pderiv_mul,pderiv_pow,radius_deriv];ring
 unfold lap9
 simp_rw [E]
 rw [sum_add_distrib,sum_const,nsmul_eq_mul]
 simp
 ring

lemma lap_add(A B:P9):lap9 (A+B)=lap9 A+lap9 B:=by simp [lap9,map_add,sum_add_distrib]
lemma lap_sub(A B:P9):lap9 (A-B)=lap9 A-lap9 B:=by simp [lap9,map_sub,sum_sub_distrib]
lemma lap_scale(c:ℝ)(A:P9):lap9 (C c*A)=C c*lap9 A:=by
 simp [lap9,pderiv_C_mul,mul_sum]

def p2(x:ℝ):ℝ:=(9*x^2-1)/8
def p4(x:ℝ):ℝ:=(143*x^4-66*x^2+3)/80

def Z2:P9:=C (1/8:ℝ)*(C 9*axial^2-rSq)
def Z4:P9:=C (1/80:ℝ)*(C 143*axial^4-C 66*(axial^2*rSq)+C 3*rSq^2)

theorem genuine_solid2:lap9 Z2=0:=by
 unfold Z2
 rw [lap_scale,lap_sub,lap_scale,lap_axial2,lap_radiusSq]
 norm_num [map_ofNat]
theorem genuine_solid4:lap9 Z4=0:=by
 unfold Z4
 rw [lap_scale,lap_add,lap_sub,lap_scale,lap_scale,lap_scale,lap_axial4,lap_axial2radius,lap_radius4]
 simp [map_ofNat];ring

theorem genuine_restriction2(x:Fin 9→ℝ)(H:∑i,x i^2=1):eval x Z2=p2 (x 0):=by
 simp [Z2,p2,axial,rSq,H];ring
theorem genuine_restriction4(x:Fin 9→ℝ)(H:∑i,x i^2=1):eval x Z4=p4 (x 0):=by
 simp [Z4,p4,axial,rSq,H];ring

theorem beam_unit:p2 1=1 ∧ p4 1=1:=by norm_num [p2,p4]

#print axioms genuine_solid2
#print axioms genuine_solid4
#print axioms genuine_restriction4
end AdS5CFT4.Protected.StringPole
