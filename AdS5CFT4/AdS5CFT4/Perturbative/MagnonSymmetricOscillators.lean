import AdS5CFT4.Perturbative.MagnonUnitary
import AdS5CFT4.Perturbative.PPWaveFock
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! # Graded symmetric oscillator powers of the magnon representation

Use the existing checked two-boson holomorphic Fock polynomial, tensored
with the actual two-generator exterior basis. Every odd generator transfers
one quantum between Bose and Fermi modes. Their mixed primitive bracket
is verified as a polynomial differential operator on every coefficient,
including both-fermion components and zero occupations. No wavefunction,
matrix identity, trace quotient, or dynamical fusion pole is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc
open MvPolynomial
abbrev Poly:=PPWave.Fock
abbrev Wave:=Bool→Bool→Poly
def sign (i : Bool) : Poly:=if i then -1 else 1
def kr (i j : Bool) : Poly:=if i=j then 1 else 0
def theta (i : Bool) (f : Wave) (x y : Bool) : Poly:=
  if i then (if y then sign x*f x false else 0) else (if x then f false y else 0)
def erase (i : Bool) (f : Wave) (x y : Bool) : Poly:=
  if i then (if y then 0 else sign x*f x true) else (if x then 0 else f true y)
def Aop (i a : Bool) (f : Wave):=theta i (fun x y=>pderiv a (f x y))
def Bop (a i : Bool) (f : Wave) : Wave:=fun x y=>X a*erase i f x y
def bos (a b : Bool) (f : Wave) : Wave:=fun x y=>X a*pderiv b (f x y)
def fer (i j : Bool) (f : Wave) :=theta i (erase j f)
def num (f : Wave) (x y : Bool) :=bos false false f x y+bos true true f x y+fer false false f x y+fer true true f x y

theorem anti_A (i a j b : Bool) (f : Wave) (x y : Bool) :
    Aop i a (Aop j b f) x y+Aop j b (Aop i a f) x y=0:=by
  cases i <;>cases j <;>cases x <;>cases y <;>simp [Aop,theta,sign,pderiv_comm a b]
theorem anti_B (i a j b : Bool) (f : Wave) (x y : Bool) :
    Bop a i (Bop b j f) x y+Bop b j (Bop a i f) x y=0:=by
  cases i <;>cases j <;>cases x <;>cases y <;>simp [Bop,erase,sign] <;>ring
theorem mixed_AB (i a j b : Bool) (f : Wave) (x y : Bool) :
    Aop i a (Bop b j f) x y+Bop b j (Aop i a f) x y=
    kr a b*fer i j f x y+kr i j*bos b a f x y:=by
  have E : pderiv a (X b : Poly)=kr a b:=by by_cases H:a=b <;>simp [H,kr,Ne.symm]
  cases i <;>cases j <;>cases x <;>cases y <;>simp [Aop,Bop,theta,erase,sign,fer,bos,kr,pderiv_mul,E] <;>ring

def lin (a b : ℂ) (f g : Wave) : Wave:=fun x y=>C a*f x y+C b*g x y
theorem A_lin (i j : Bool) (a b : ℂ) (f g : Wave) :
    Aop i j (lin a b f g)=lin a b (Aop i j f) (Aop i j g):=by
  funext x y;cases i <;>cases x <;>cases y <;>simp [Aop,theta,sign,lin,pderiv_C_mul] <;>ring
theorem B_lin (i j : Bool) (a b : ℂ) (f g : Wave) :
    Bop i j (lin a b f g)=lin a b (Bop i j f) (Bop i j g):=by
  funext x y;cases j <;>cases x <;>cases y <;>simp [Bop,erase,sign,lin] <;>ring
end AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc
#print axioms AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc.mixed_AB
