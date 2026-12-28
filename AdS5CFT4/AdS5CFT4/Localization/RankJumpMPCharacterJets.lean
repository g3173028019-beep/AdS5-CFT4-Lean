import AdS5CFT4.Localization.RankJumpMPFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Independent real hyperbolic shape derivative of the exact
Gegenbauer-like Fourier moments of the Nahm gamma weight. -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.RankJumpMP

def y(s:ℝ):ℝ:=sinh (s/2)/cosh (s/2)
def shape(odd:Bool)(m n:ℕ)(s:ℝ):ℝ:=mass odd m*(y s)^n/(cosh (s/2))^(exponent odd m)

theorem coshJet(s:ℝ):HasDerivAt (fun s:ℝ=>cosh (s/2)) (sinh (s/2)/2) s:=by
  have H:=((hasDerivAt_cosh (s/2)).comp s ((hasDerivAt_id s).div_const 2))
  convert H using 1
  · rfl
  · ring

theorem sinhJet(s:ℝ):HasDerivAt (fun s:ℝ=>sinh (s/2)) (cosh (s/2)/2) s:=by
  have H:=((hasDerivAt_sinh (s/2)).comp s ((hasDerivAt_id s).div_const 2))
  convert H using 1
  · rfl
  · ring

theorem yJet(s:ℝ):HasDerivAt y ((1-(y s)^2)/2) s:=by
  have H:0<cosh (s/2):=cosh_pos _
  convert (sinhJet s).div (coshJet s) H.ne' using 1
  · rfl
  · unfold y
    field_simp [H.ne'] <;> ring

theorem shape_zeroJet(odd:Bool)(m:ℕ)(s:ℝ):
    HasDerivAt (shape odd m 0) (-(exponent odd m:ℝ)/2*shape odd m 1 s) s:=by
  unfold shape
  have H:=((coshJet s).pow (exponent odd m))
  have C:cosh (s/2)≠0:=(cosh_pos _).ne'
  have D:=((hasDerivAt_const s (mass odd m)).div H (pow_ne_zero _ C))
  have E:0<exponent odd m:=by cases odd <;>simp [exponent] <;>omega
  convert D using 1
  · funext x;simp
  · simp only [pow_one,y,Pi.pow_apply]
    have F:cosh (s/2)^(exponent odd m-1)*cosh (s/2)=cosh (s/2)^(exponent odd m):=by
      rw [←pow_succ,show exponent odd m-1+1=exponent odd m by omega]
    have W:cosh (s/2)^(exponent odd m-1)=cosh (s/2)^(exponent odd m)/cosh (s/2):=
      (eq_div_iff C).2 F
    rw [W]
    field_simp [C]
    ring

theorem shape_succJet(odd:Bool)(m n:ℕ)(s:ℝ):
    HasDerivAt (shape odd m (n+1))
      (((n:ℝ)+1)/2*shape odd m n s-((exponent odd m:ℝ)+n+1)/2*shape odd m (n+2) s) s:=by
  have H:cosh (s/2)≠0:=(cosh_pos _).ne'
  have C:=((coshJet s).pow (exponent odd m))
  have E:0<exponent odd m:=by cases odd <;>simp [exponent] <;>omega
  have F:cosh (s/2)^(exponent odd m-1)*cosh (s/2)=cosh (s/2)^(exponent odd m):=by
    rw [←pow_succ,show exponent odd m-1+1=exponent odd m by omega]
  have D:=(((yJet s).pow (n+1)).const_mul (mass odd m)).div C (pow_ne_zero _ H)
  convert D using 1
  · rfl
  · simp only [shape,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Nat.succ_sub_one,Pi.pow_apply]
    have W:cosh (s/2)^(exponent odd m-1)=cosh (s/2)^(exponent odd m)/cosh (s/2):=
      (eq_div_iff H).2 F
    rw [W,show sinh (s/2)=y s*cosh (s/2) by unfold y;field_simp [H]]
    field_simp [H]
    rw [show n+2=n+1+1 by omega,pow_succ,pow_succ]
    ring

theorem shape_zero(odd:Bool)(m:ℕ):shape odd m 0 0=mass odd m:=by simp [shape,y]
theorem shape_posIndex_zero(odd:Bool)(m n:ℕ):shape odd m (n+1) 0=0:=by simp [shape,y]

#print axioms shape_zeroJet
#print axioms shape_succJet
end AdS5CFT4.Localization.RankJumpMP
