import AdS5CFT4.Perturbative.RNSGhostSingleWick

/-! Actual flat RNS matter. In α'=2 units the derivative
boson contraction ∂X(z)∂X(w)=-η/(z-w)^2, and the fermion
contraction ψ(z)ψ(w)=η/(z-w). The signed target metric is
retained, including its time component. The standard free
Wick rule and physical stress tensors are the source inputs. -/
noncomputable section
namespace AdS5CFT4.Perturbative.RNS
open Finset

def bosonContr(s z w:ℂ):ℂ:= -s*pole 2 z w
def fermionContr(s:ℂ)(a b:ℕ)(z w:ℂ):ℂ:=s*differentiatedPole a b z w
def matterWeight(s:ℂ):ℂ:= -s/2

def bosonT(s:ℂ)(J:ℕ→ℕ→ℂ):ℂ:=matterWeight s*J 0 0
def fermionT(s:ℂ)(J:ℕ→ℕ→ℂ):ℂ:=matterWeight s*J 0 1

def bosonDouble(s z w:ℂ):ℂ:=matterWeight s^2*
    ((moveSign false 0 2*moveSign false 0 1)*bosonContr s z w*bosonContr s z w+
     (moveSign false 0 3*moveSign false 0 1)*bosonContr s z w*bosonContr s z w)

def fermionDouble(s z w:ℂ):ℂ:=matterWeight s^2*
    ((moveSign true 0 2*moveSign true 0 1)*fermionContr s 0 0 z w*fermionContr s 1 1 z w+
     (moveSign true 0 3*moveSign true 0 1)*fermionContr s 0 1 z w*fermionContr s 1 0 z w)

theorem boson_double(s z w:ℂ)(hs:s^2=1):
    bosonDouble s z w=1/2*pole 4 z w:=by
  simp [bosonDouble,bosonContr,matterWeight,crossed_sign,nested_sign,fermionSign]
  have H: s^4=1:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,hs,one_pow]
  rw [←pole_product 2 2]
  calc
    _=s^4/2*(pole 2 z w*pole 2 z w):=by ring
    _=_:=by rw [H];ring

theorem fermion_double(s z w:ℂ)(hs:s^2=1):
    fermionDouble s z w=1/4*pole 4 z w:=by
  norm_num [fermionDouble,fermionContr,differentiatedPole,derivativeFactor,matterWeight,
    crossed_sign,nested_sign,fermionSign]
  have H:s^4=1:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,hs,one_pow]
  calc
    _=s^4/4*(2*(pole 1 z w*pole 3 z w)-pole 2 z w*pole 2 z w):=by ring
    _=_:=by simp [H,pole_product];ring

/-- All four cross pair choices for identical bosonic fields,
each leaving one undifferentiated field at z and one at w. -/
def bosonSingle(s:ℂ)(r:ℕ)(J:ℕ→ℕ→ℂ):ℂ:=
  ∑ i:Fin 2,∑ j:Fin 2, matterWeight s^2*moveSign false i.val (j.val+2)*
    (if r≤2 then -s*J (2-r) 0/((2-r).factorial:ℂ) else 0)

/-- Actual four single cross Wick pairs for ψ∂ψ(z) ψ∂ψ(w).
The remaining z field is Taylor-expanded to pole order r.
Remaining fields retain z,w order; hence no extra exchange
is assumed. -/
def fermionSingle(s:ℂ)(r:ℕ)(J:ℕ→ℕ→ℂ):ℂ:=
  ∑ i:Fin 2,∑ j:Fin 2, matterWeight s^2*moveSign true i.val (j.val+2)*
    (let q:=1+i.val+j.val
     let k:=q-r
     if r≤q then s*derivativeFactor i.val j.val*
        J (1-i.val+k) (1-j.val)/(k.factorial:ℂ) else 0)

def jetDerivative(J:ℕ→ℕ→ℂ)(i j:ℕ):ℂ:=J (i+1) j+J i (j+1)

theorem boson_single_poles(s:ℂ)(hs:s^2=1)(J:ℕ→ℕ→ℂ)
    (hJ:∀i j,J i j=J j i):
    bosonSingle s 3 J=0 ∧ bosonSingle s 2 J=2*bosonT s J ∧
      bosonSingle s 1 J=bosonT s (jetDerivative J):=by
  have S:s^3=s:=by rw [pow_succ,hs,one_mul]
  have E:=hJ 0 1
  norm_num [bosonSingle,bosonT,jetDerivative,matterWeight,move_sign_pow,
    fermionSign,Fin.sum_univ_two]
  constructor
  · linear_combination -J 0 0*S
  · rw [E]
    linear_combination -J 1 0*S

theorem fermion_single_poles(s:ℂ)(hs:s^2=1)(J:ℕ→ℕ→ℂ)
    (hJ:∀i j,J i j=-J j i):
    fermionSingle s 3 J=0 ∧ fermionSingle s 2 J=2*fermionT s J ∧
      fermionSingle s 1 J=fermionT s (jetDerivative J):=by
  have S:s^3=s:=by rw [pow_succ,hs,one_mul]
  have J0:J 0 0=0:=by linear_combination (1/2:ℂ)*hJ 0 0
  have J1:J 1 1=0:=by linear_combination (1/2:ℂ)*hJ 1 1
  have E:=hJ 1 0
  have F:=hJ 2 0
  norm_num [fermionSingle,fermionT,jetDerivative,matterWeight,derivativeFactor,
    move_sign_pow,fermionSign,Fin.sum_univ_two,J0,J1,E,F]
  constructor
  · linear_combination -J 0 1*S
  · linear_combination (-J 0 2/2)*S

theorem matter_ghost_critical_dimension(d:ℕ):
    (d:ℂ)*(1/2+1/4)+ghostDoubleCoeff true 2+ghostDoubleCoeff false (3/2)=0 ↔ d=10:=by
  rw [measured_ghost_double_coeff,measured_ghost_double_coeff]
  norm_num [fermionSign]
  constructor
  · intro H
    have C:(d:ℂ)=10:=by linear_combination (4/3:ℂ)*H
    exact_mod_cast C
  · intro H;rw [H];norm_num

#print axioms boson_double
#print axioms fermion_double
#print axioms boson_single_poles
#print axioms fermion_single_poles
#print axioms matter_ghost_critical_dimension
end AdS5CFT4.Perturbative.RNS
