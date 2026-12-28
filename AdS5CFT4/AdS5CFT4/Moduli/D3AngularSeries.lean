import AdS5CFT4.Moduli.D3ExteriorDictionary
import AdS4CFT3.AngularCasimir
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Actual angular derivatives of the generating denominator in the
six auxilliary SO(6) Cartesian coordinates. The formal variable T only
tracks the radial degree; all derivatives below act on angular variables
and commute with taking a radial coefficient. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles.Angular
open Finset
open scoped BigOperators Polynomial
abbrev M:=MvPolynomial (Fin 6) ℂ
abbrev F:=Polynomial M
abbrev T:F:=Polynomial.X
def xd (i:Fin 6):M:=MvPolynomial.X i
def sqr:M:=∑i,xd i^2
def linear (p:Polar):M:=∑i,MvPolynomial.C (p i)*xd i
def c0(p:Polar):M:=MvPolynomial.C (qsq p)
def rad2(p:Polar):M:=c0 p*sqr
def D(p:Polar):F:=1-arg (linear p) (rad2 p)
def G(p:Polar)(n:ℕ):M:=gegen n (linear p) (rad2 p)
def der (i:Fin 6):Derivation ℂ F F:=PolynomialModule.equivPolynomialSelf.compDer (MvPolynomial.pderiv i).mapCoeffs
theorem coeff_der(i:Fin 6)(a:F)(n:ℕ) : (der i a).coeff n=MvPolynomial.pderiv i (a.coeff n):=rfl
@[simp] theorem der_mono (i:Fin 6)(n:ℕ)(a:M):der i (Polynomial.monomial n a)=Polynomial.monomial n (MvPolynomial.pderiv i a):=by
  apply Polynomial.ext; intro k; rw [coeff_der]; by_cases h:n=k <;> simp [Polynomial.coeff_monomial,Finsupp.single_apply,h]
@[simp] theorem derC(i:Fin 6) (a:M): der i (Polynomial.C a)=Polynomial.C (MvPolynomial.pderiv i a) := by
  simp [←Polynomial.monomial_zero_left]
@[simp] theorem derT(i:Fin 6) : der i T=0 :=by rw [show T=Polynomial.monomial 1 1 from Polynomial.monomial_one_one_eq_X.symm,der_mono];simp
theorem formal_mul (i:Fin 6) (a b:F) : der i (a*b)=a*der i b+b*der i a := (der i).leibniz _ _
theorem formal_sq(i:Fin 6)(a:F): der i (a^2)=2*a*der i a := by rw [sq,formal_mul]; ring
theorem preserves_adic {n:ℕ} {a:F} (h:T^n∣a) (i:Fin 6):T^n∣der i a := by
  rcases h with ⟨b,rfl⟩; rw [formal_mul,(der i).leibniz_pow,derT]; simp

theorem qder(i:Fin 6) : MvPolynomial.pderiv i sqr=2*xd i := by
  simp [sqr,xd,map_sum,MvPolynomial.pderiv_pow,MvPolynomial.pderiv_X,Pi.single_apply,mul_ite]
theorem bder(p:Polar)(i:Fin 6): MvPolynomial.pderiv i (linear p)=MvPolynomial.C (p i) := by
  simp [linear,xd,MvPolynomial.pderiv_C_mul,MvPolynomial.pderiv_X,Pi.single_apply,mul_ite,eq_comm]
theorem cder(p:Polar)(i:Fin 6) : MvPolynomial.pderiv i (rad2 p)=c0 p*(2*xd i) := by
  simp [rad2,c0,MvPolynomial.pderiv_C_mul,qder]

@[simp] theorem derm2(i:Fin 6):MvPolynomial.pderiv i (2:M)=0 := (MvPolynomial.pderiv i).map_natCast 2
@[simp] theorem derf2(i:Fin 6):der i (2:F)=0 := (der i).map_natCast 2
@[simp] theorem c2:Polynomial.C (2:M)=(2:F):=map_ofNat _ _

theorem dD (p:Polar) (i:Fin 6) : der i (D p)= -2*Polynomial.C (MvPolynomial.C (p i))*T+
      2*Polynomial.C (c0 p)*Polynomial.C (xd i)*T^2 := by
  simp [D,arg,formal_mul,formal_sq,derT,derC,cder,bder,
    MvPolynomial.pderiv_mul,Polynomial.map_C,smul_eq_mul,Derivation.map_natCast]; ring
theorem ddD(p:Polar) (i:Fin 6) : der i (der i (D p))=2*Polynomial.C (c0 p)*T^2 := by
  rw [dD]; simp [formal_mul,formal_sq,c0,xd,MvPolynomial.pderiv_C,derT,derC]; ring

theorem grad_identity (p:Polar) : ∑i,(der i (D p))^2=4*Polynomial.C (c0 p)*T^2*D p := by
  have norm: (∑i,Polynomial.C (MvPolynomial.C (p i))^2:F)=Polynomial.C (c0 p) :=by simp [c0,qsq]
  have dv:(∑i,Polynomial.C (MvPolynomial.C (p i))*Polynomial.C (xd i):F)=Polynomial.C (linear p) :=by simp [linear]
  have xx:(∑i,Polynomial.C (xd i)^2:F)=Polynomial.C sqr:=by simp [sqr]
  have e(i:Fin 6):(der i (D p))^2=4*T^2*Polynomial.C (MvPolynomial.C (p i))^2-
      8*T^3*Polynomial.C (c0 p)*(Polynomial.C (MvPolynomial.C (p i))*Polynomial.C (xd i))+
      4*T^4*Polynomial.C (c0 p)^2*Polynomial.C (xd i)^2 :=by rw [dD]; ring
  rw [Finset.sum_congr rfl fun i _↦e i]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,norm,dv,xx]
  simp only [D,arg,rad2,map_mul,c2]
  ring

theorem lapD(p:Polar):∑i,der i (der i (D p))=12*Polynomial.C (c0 p)*T^2 := by simp [ddD]; ring

#print axioms grad_identity
end AdS5CFT4.Moduli.Multipoles.Angular
