import AdS5CFT4.SUSY.PositiveCrossingBound
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The explicit protected source of BRR arXiv:1612.02363
Eq. (2.31), with q=1/c, in the interacting no-higher-spin
short spectrum. The summed closed form is the literature
input. Isolate the antisymmetric divided difference before
taking any real diagonal limit. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Filter
open scoped Topology

def p0(t:ℝ):ℝ:= -3*(t^4-6*t^2+4*t)
def p1(t:ℝ):ℝ:=2*t^4-t^3+4*t^2-18*t+12
def p0D(t:ℝ):ℝ:= -3*(4*t^3-12*t+4)
def p1D(t:ℝ):ℝ:=8*t^3-3*t^2+8*t-18
def P(z w:ℝ):ℝ:=p0 w+z*p1 w
def den(z w:ℝ):ℝ:=z^2*w*(1-w)
def ncoef(q z w:ℝ):ℝ:=2/(1-w)*(P z w/den z w-4*q)
def rcoef(q z w:ℝ):ℝ:= -2*q/(1-w)*((9*w-18)/(z^2*w)-4/z)
def mainA(q z w:ℝ):ℝ:=
  6/(z*w)*((4-2*z*w*(z^2+z*w+w^2-4)+(z+w)*(z^2+z^2*w^2+w^2-6))/
    ((1-z)^2*(1-w)^2)+3*q*(1+1/((1-z)*(1-w))))
def mainC(q z w:ℝ):ℝ:=12*(2+3*q)/(z^2*w^2)
def singularN(q z w:ℝ):ℝ:=ncoef q z w*log (1-z)

def shortOff(q z w:ℝ):ℝ:=
  mainA q z w+rcoef q z w*log (1-z)+rcoef q w z*log (1-w)+
  (singularN q z w-singularN q w z)/(z-w)+mainC q z w*log (1-z)*log (1-w)

def Dz(q t:ℝ):ℝ:=2/(1-t)*((p1 t*den t t-P t t*(2*t*t*(1-t)))/(den t t)^2)
def Dw(q t:ℝ):ℝ:=
  2/(1-t)*(( (p0D t+t*p1D t)*den t t-P t t*(t^2*(1-2*t)))/(den t t)^2)+
  2/(1-t)^2*(P t t/den t t-4*q)

lemma actual_p0_deriv(t:ℝ):HasDerivAt p0 (p0D t) t:=by
  unfold p0 p0D
  convert (((hasDerivAt_id t).pow 4).sub (((hasDerivAt_id t).pow 2).const_mul 6) |>.add
      ((hasDerivAt_id t).const_mul 4) |>.const_mul (-3)) using 1
  · funext x; simp <;> ring
  · simp; ring

lemma actual_p1_deriv(t:ℝ):HasDerivAt p1 (p1D t) t:=by
  unfold p1 p1D
  convert (((((hasDerivAt_id t).pow 4).const_mul 2).sub ((hasDerivAt_id t).pow 3) |>.add
      (((hasDerivAt_id t).pow 2).const_mul 4) |>.sub ((hasDerivAt_id t).const_mul 18)).add_const 12) using 1
  · funext x; simp <;> ring
  · simp; ring

lemma Pz_jet (t:ℝ):HasDerivAt (fun z=>P z t) (p1 t) t:=by
  simpa [P] using ((hasDerivAt_id t).mul_const (p1 t)).const_add (p0 t)

lemma Pw_jet (t:ℝ):HasDerivAt (fun w=>P t w) (p0D t+t*p1D t) t:=by
  exact (actual_p0_deriv t).add ((actual_p1_deriv t).const_mul t)

lemma denz_jet (t:ℝ):HasDerivAt (fun z=>den z t) (2*t*t*(1-t)) t:=by
  convert (((hasDerivAt_id t).pow 2).mul_const t).mul_const (1-t) using 1 <;>simp [den]

lemma denw_jet (t:ℝ):HasDerivAt (fun w=>den t w) (t^2*(1-2*t)) t:=by
  have W:HasDerivAt (fun w:ℝ=>1-w) (-1) t:=(hasDerivAt_id t).const_sub 1
  convert ((hasDerivAt_id t).const_mul (t^2)).mul W using 1
  · funext x; simp [den] <;> ring
  · simp [den];ring

lemma den_nonzero {t:ℝ}(h:0<t)(h':t<1):den t t≠0:=by unfold den; positivity

theorem actual_Dz {t:ℝ}(h:0<t)(h':t<1)(q:ℝ):
    HasDerivAt (fun z=>ncoef q z t) (Dz q t) t:=by
  convert (((Pz_jet t).div (denz_jet t) (den_nonzero h h')).sub_const (4*q)).const_mul (2/(1-t)) using 1 <;>rfl

theorem actual_Dw {t:ℝ}(h:0<t)(h':t<1)(q:ℝ):
    HasDerivAt (fun w=>ncoef q t w) (Dw q t) t:=by
  have B:HasDerivAt (fun w:ℝ=>1-w) (-1) t:=(hasDerivAt_id t).const_sub 1
  have A:HasDerivAt (fun w:ℝ=>2/(1-w)) (2/(1-t)^2) t:=by
    convert (hasDerivAt_const t (2:ℝ)).div B (sub_ne_zero.mpr h'.ne.symm) using 1 <;>simp
  convert A.mul (((Pw_jet t).div (denw_jet t) (den_nonzero h h')).sub_const (4*q)) using 1
  · rfl
  · unfold Dw
    simp only [Pi.div_apply]
    ring

theorem actual_log_jet {t:ℝ}(h':t<1):
    HasDerivAt (fun z:ℝ=>log (1-z)) (-(1-t)⁻¹) t:=by
  have B:HasDerivAt (fun w:ℝ=>1-w) (-1) t:=(hasDerivAt_id t).const_sub 1
  simpa [div_eq_mul_inv] using B.log (sub_ne_zero.mpr h'.ne.symm)

theorem numerator_jet {t:ℝ}(h:0<t)(h':t<1)(q:ℝ):
    HasDerivAt (fun z=>singularN q z t-singularN q t z)
      ((Dz q t-Dw q t)*log (1-t)-ncoef q t t/(1-t)) t:=by
  have A:HasDerivAt (fun z=>singularN q z t)
      (Dz q t*log (1-t)+ncoef q t t*(-(1-t)⁻¹)) t:=by
    convert (actual_Dz h h' q).mul (actual_log_jet h') using 1 <;>try rfl <;>ring
  have B:HasDerivAt (fun z=>singularN q t z) (Dw q t*log (1-t)) t:=
    (actual_Dw h h' q).mul_const _
  convert A.sub B using 1
  rw [div_eq_mul_inv]
  ring

#print axioms actual_Dz
#print axioms actual_Dw
#print axioms numerator_jet
end AdS5CFT4.SUSY.PositiveCrossing
