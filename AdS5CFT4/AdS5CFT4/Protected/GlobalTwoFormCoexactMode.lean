import AdS5CFT4.Protected.GlobalTwoFormCoexactAngular
import AdS5CFT4.Protected.GlobalTwoFormCoexactRadial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! The actual polynomial coexact angular mode of degree n and
the actual radial wave jointly obey the original first-order
complex two-form equation. No assumption of the full KK spectrum. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm.Coexact
open Real Complex Finset
open AdS5CFT4.Protected.GlobalTwoForm (aScale bScale sin_positive cos_positive rowTriple rowSlot star)
open AdS5CFT4.Protected.KK.ThreeForm (Slot)
open scoped Quaternion

def phase(p m:ℕ)(t:ℝ):ℂ:=Complex.exp (I*(omega p m:ℂ)*(t:ℂ))
lemma phase_deriv(p m:ℕ)(t:ℝ):
 HasDerivAt (phase p m) (I*(omega p m:ℂ)*phase p m t) t:=by
 have J:=(((hasDerivAt_id' t).ofReal_comp).const_mul (I*(omega p m:ℂ))).cexp
 unfold phase;convert J using 1 <;>simp [mul_comm]

def modeF(p m:ℕ)(t r:ℝ):ℂ:=phase p m t*F p m r
def modeG(p m:ℕ)(t r:ℝ):ℂ:=phase p m t*G p m r
def modeH(p m:ℕ)(t r:ℝ):ℂ:=phase p m t*H p m r

lemma time_G(p m:ℕ)(t r:ℝ):deriv (fun t=>modeG p m t r) t=phase p m t*(I*(omega p m:ℂ)*G p m r):=by
 have J:=((phase_deriv p m t).mul_const (G p m r)).deriv
 change deriv (fun t=>modeG p m t r) t=_ at J
 rw [J];ring
lemma time_H(p m:ℕ)(t r:ℝ):deriv (fun t=>modeH p m t r) t=phase p m t*(I*(omega p m:ℂ)*H p m r):=by
 have J:=((phase_deriv p m t).mul_const (H p m r)).deriv
 change deriv (fun t=>modeH p m t r) t=_ at J
 rw [J];ring
lemma radial_F(p m:ℕ)(t r:ℝ)(P:0 < p)(M:0 < m)(A:0 < r)(B:r < Real.pi/2):
 deriv (modeF p m t) r=phase p m t*(-I*(radialDer p m r:ℂ)):=
 (((actual_higher_radial_deriv p m r P M A B).ofReal_comp.const_mul (-I)).const_mul (phase p m t)).deriv
lemma radial_H(p m:ℕ)(t r:ℝ)(P:0 < p)(M:0 < m)(A:0 < r)(B:r < Real.pi/2):
 deriv (modeH p m t) r=phase p m t*(radialDer p m r:ℂ):=
 ((actual_higher_radial_deriv p m r P M A B).ofReal_comp.const_mul (phase p m t)).deriv

def field(n m:ℕ)(t r:ℝ)(q:AdS4CFT3.OneLoop.Frame.H):Slot→ℂ:=
 twoAll (Y n q) (modeF (n+2) m t r) (modeG (n+2) m t r) (modeH (n+2) m t r)
def exterior(n m:ℕ)(t r:ℝ)(q:AdS4CFT3.OneLoop.Frame.H):Slot→ℂ:=
 threeAll (Y n q)
 (deriv (fun t=>modeG (n+2) m t r) t-deriv (modeF (n+2) m t) r)
 (deriv (fun t=>modeH (n+2) m t r) t+((n:ℂ)+2)*modeF (n+2) m t r)
 (deriv (modeH (n+2) m t) r+((n:ℂ)+2)*modeG (n+2) m t r)

theorem original_all_rows(n m:ℕ)(t r:ℝ)(q:AdS4CFT3.OneLoop.Frame.H)(j:Fin 10):
 extGeneral (modeF (n+2) m t r) (modeG (n+2) m t r) (modeH (n+2) m t r)
  (deriv (fun t=>modeF (n+2) m t r) t) (deriv (fun t=>modeG (n+2) m t r) t)
  (deriv (fun t=>modeH (n+2) m t r) t)
  (deriv (modeF (n+2) m t) r) (deriv (modeG (n+2) m t) r) (deriv (modeH (n+2) m t) r)
  (Y n q) (DY n q) (rowTriple j).1 (rowTriple j).2.1 (rowTriple j).2.2=
 exterior n m t r q (rowSlot j):=actual_coexact_exterior n q _ _ _ _ _ _ _ _ _ j

lemma threeAll_scale(Y:Fin 3→ℂ)(k x y z:ℂ)(J:Slot):
 threeAll Y (k*x) (k*y) (k*z) J=k*threeAll Y x y z J:=by
 unfold threeAll
 rw [mul_sum]
 apply sum_congr rfl;intro i _
 unfold threeAlong;split_ifs <;>ring

theorem actual_higher_mode(n m:ℕ)(t r:ℝ)(q:AdS4CFT3.OneLoop.Frame.H)(M:0 < m)(A:0 < r)(B:r < Real.pi/2)(J:Slot):
 star (aScale r) (bScale r) (exterior n m t r q) J=I*(m:ℂ)*field n m t r q J:=by
 let p:=n+2
 have P:0 < p:=by dsimp [p];omega
 have Q:=actual_higher_mode_row p m r A B (Y n q) J
 have R:(p:ℂ)=(n:ℂ)+2:=by simp [p]
 have T:exterior n m t r q=fun J=>phase p m t*
   threeAll (Y n q) (I*(omega p m:ℂ)*G p m r+I*(radialDer p m r:ℂ))
      (I*(omega p m:ℂ)*H p m r+(p:ℂ)*F p m r) ((radialDer p m r:ℂ)+(p:ℂ)*G p m r) J:=by
   funext J
   change exterior n m t r q J=_
   unfold exterior
   change threeAll (Y n q) _ _ _ J=_
   rw [time_G,time_H,radial_F p m t r P M A B,radial_H p m t r P M A B,←threeAll_scale]
   rw [←R];simp only [modeF,modeG,modeH,p]
   congr 1 <;>ring
 have E:field n m t r q J=phase p m t*twoAll (Y n q) (F p m r) (G p m r) (H p m r) J:=by
   unfold field modeF modeG modeH;rw [twoAll_scale]
 rw [T,E]
 unfold star at Q ⊢
 linear_combination phase p m t*Q

#print axioms original_all_rows
#print axioms actual_higher_mode
end AdS5CFT4.Protected.GlobalTwoForm.Coexact
