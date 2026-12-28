import AdS5CFT4.Protected.GlobalTwoFormRadial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Actual time jets and complete first-order selected global mode.
The original 10 increasing exterior derivative rows are matched
before reading the Hodge equation. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm
open Complex
open AdS5CFT4.Protected.KK.ThreeForm (Slot)
def phase(m:ℕ)(t:ℝ):ℂ:=Complex.exp (I*(frequency m:ℂ)*(t:ℂ))
lemma phase_deriv(m:ℕ)(t:ℝ):
 HasDerivAt (phase m) (I*(frequency m:ℂ)*phase m t) t:=by
 have H:=(((hasDerivAt_id' t).ofReal_comp).const_mul (I*(frequency m:ℂ))).cexp
 unfold phase
 convert H using 1 <;>simp [mul_comm]

def modeF(m:ℕ)(t r:ℝ):ℂ:=phase m t*coeffF m r
def modeG(m:ℕ)(t r:ℝ):ℂ:=phase m t*coeffG m r
def modeH(m:ℕ)(t r:ℝ):ℂ:=phase m t*coeffH m r

lemma time_F(m:ℕ)(t r:ℝ):deriv (fun t=>modeF m t r) t=I*(frequency m:ℂ)*modeF m t r:=by
 have H:=((phase_deriv m t).mul_const (coeffF m r)).deriv
 change deriv (fun t=>modeF m t r) t=_ at H
 rw [H];unfold modeF;ring
lemma time_G(m:ℕ)(t r:ℝ):deriv (fun t=>modeG m t r) t=I*(frequency m:ℂ)*modeG m t r:=by
 have H:=((phase_deriv m t).mul_const (coeffG m r)).deriv
 change deriv (fun t=>modeG m t r) t=_ at H
 rw [H];unfold modeG;ring
lemma time_H(m:ℕ)(t r:ℝ):deriv (fun t=>modeH m t r) t=I*(frequency m:ℂ)*modeH m t r:=by
 have H:=((phase_deriv m t).mul_const (coeffH m r)).deriv
 change deriv (fun t=>modeH m t r) t=_ at H
 rw [H];unfold modeH;ring

lemma radial_F(m:ℕ)(t r:ℝ)(M:0<m)(A:0<r)(B:r<Real.pi/2):
 deriv (modeF m t) r=phase m t*(-I*(hpDer m r:ℂ)):=by
 have H:=(((actual_radial_deriv m r M A B).ofReal_comp.const_mul (-I)).const_mul (phase m t)).deriv
 exact H
lemma radial_H(m:ℕ)(t r:ℝ)(M:0<m)(A:0<r)(B:r<Real.pi/2):
 deriv (modeH m t) r=phase m t*(hpDer m r:ℂ):=by
 have H:=(((actual_radial_deriv m r M A B).ofReal_comp).const_mul (phase m t)).deriv
 exact H

def field(m:ℕ)(t r:ℝ):Slot→ℂ:=two (modeF m t r) (modeG m t r) (modeH m t r)
def exterior(m:ℕ)(t r:ℝ):Slot→ℂ:=
 three (deriv (fun t=>modeG m t r) t-deriv (modeF m t) r)
   (deriv (fun t=>modeH m t r) t+2*modeF m t r)
   (deriv (modeH m t) r+2*modeG m t r)

theorem true_exterior_mode(m:ℕ)(t r:ℝ)(j:Fin 10):
 extRow (modeF m t r) (modeG m t r) (modeH m t r)
   (deriv (fun t=>modeF m t r) t) (deriv (fun t=>modeG m t r) t) (deriv (fun t=>modeH m t r) t)
   (deriv (modeF m t) r) (deriv (modeG m t) r) (deriv (modeH m t) r)
   (rowTriple j).1 (rowTriple j).2.1 (rowTriple j).2.2=exterior m t r (rowSlot j):=
 true_exterior_rows _ _ _ _ _ _ _ _ _ j

theorem exact_mode_equation(m:ℕ)(t r:ℝ)(M:0<m)(A:0<r)(B:r<Real.pi/2)(J:Slot):
 star (aScale r) (bScale r) (exterior m t r) J=I*(m:ℂ)*field m t r J:=by
 have Q:=global_physical_row m r A B J
 have E:exterior m t r=fun J=>phase m t*three (I*(frequency m:ℂ)*coeffG m r+I*(hpDer m r:ℂ))
   (I*(frequency m:ℂ)*coeffH m r+2*coeffF m r) ((hpDer m r:ℂ)+2*coeffG m r) J:=by
   funext J
   rw [exterior,time_G,time_H,radial_F m t r M A B,radial_H m t r M A B]
   unfold modeF modeG modeH three
   split_ifs <;>ring
 have D:field m t r J=phase m t*two (coeffF m r) (coeffG m r) (coeffH m r) J:=by
   unfold field modeF modeG modeH two
   split_ifs <;>ring
 rw [E,D]
 unfold star at Q ⊢
 linear_combination phase m t*Q

theorem nonzero_mode(m:ℕ)(t r:ℝ)(A:0<r)(B:r<Real.pi/2):
 field m t r sSlot≠0:=by
 have H:0<hp m r:=by unfold hp;positivity [sin_positive r A B,cos_positive r A B]
 have P:phase m t≠0:=Complex.exp_ne_zero _
 have S1:sSlot≠tSlot:=by decide
 have S2:sSlot≠rSlot:=by decide
 simp [field,two,S1,S2,modeH,coeffH,P,show (hp m r:ℂ)≠0 by exact_mod_cast H.ne']

#print axioms true_exterior_mode
#print axioms exact_mode_equation
#print axioms nonzero_mode
end AdS5CFT4.Protected.GlobalTwoForm
