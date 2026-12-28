import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.LinearCombination

/-! Minimal independent extraction of the dimension-free
circle logarithm chart from archived SUSY/StressReggeSheet
SHA256 d88ef552427f9b8b9e7373c2414134b8004fb46df1e4e23113f37112699f137c
and SUSY/StressLogContinuation
SHA256 224dc9a848eb3325105397b55c782f6786f6f6972dfa39641249ce39c9cce741.
The definitions and the six corresponding proof bodies are
unchanged apart from namespace/import isolation. They are
not copies of the stress Regge physics. This tiny mathematical
dependency avoids rebuilding 46 cold stress/Mellin modules.
The original files remain untouched. -/
noncomputable section
namespace AdS5CFT4.SUSY.LocalCircleLog
open Filter Real
open scoped Topology

def path (r t:ℝ):ℂ:=1-r*Complex.exp ((t:ℂ)*Complex.I)
def lift (r t:ℝ):ℂ:=(Real.log r:ℝ)+(t:ℂ)*Complex.I
theorem lifted {r:ℝ}(p:0<r)(t:ℝ):Complex.exp (lift r t)=1-path r t:=by
  simp [lift,path,Complex.exp_add,←Complex.ofReal_exp,Real.exp_log p]

theorem avoids {r:ℝ}(p:0<r)(q:r<1)(t:ℝ):path r t≠0 ∧ path r t≠1:=by
  have H:‖(r:ℂ)*Complex.exp ((t:ℂ)*Complex.I)‖=r:=by
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  constructor
  · intro E;unfold path at E
    rw [←sub_eq_zero.mp E,norm_one] at H;linarith
  · intro E;unfold path at E
    have Z:(r:ℂ)*Complex.exp ((t:ℂ)*Complex.I)=0:=by linear_combination -E
    rw [Z,norm_zero] at H;linarith

theorem turns (r:ℝ):path r 0=1-r ∧ path r (2*π)=1-r ∧
    lift r 0=(Real.log r:ℂ) ∧ lift r (2*π)=(Real.log r:ℂ)+2*(π:ℂ)*Complex.I:=by
  simp [path,lift,Complex.exp_two_pi_mul_I]

def localLog (r t:ℝ)(w:ℂ):=lift r t+Complex.log ((1-w)/(1-path r t))

theorem chart_an {r:ℝ}(p:0<r)(q:r<1)(t:ℝ):AnalyticAt ℂ (localLog r t) (path r t):=by
  have H:1-path r t≠0:=sub_ne_zero.mpr (avoids p q t).2.symm
  unfold localLog
  apply analyticAt_const.add
  apply AnalyticAt.clog
  · fun_prop
  · rw [div_self H];exact Complex.one_mem_slitPlane

theorem chart_path {r:ℝ}(p:0<r)(t u:ℝ)(h:|u-t|<π):
    localLog r t (path r u)=lift r u:=by
  have T:Complex.exp ((u:ℂ)*Complex.I)=Complex.exp (((u:ℂ)-t)*Complex.I)*Complex.exp ((t:ℂ)*Complex.I):=by
    rw [←Complex.exp_add];congr 1;ring
  have K:(1-path r u)/(1-path r t)=Complex.exp (((u:ℂ)-t)*Complex.I):=by
    unfold path;rw [sub_sub_cancel,sub_sub_cancel,T]
    field_simp [Complex.ofReal_ne_zero.mpr p.ne',Complex.exp_ne_zero] <;>ring
  have im:(((u:ℂ)-t)*Complex.I).im=u-t:=by simp [Complex.mul_im]
  rw [localLog,K,Complex.log_exp (by rw [im];exact (abs_lt.mp h).1) (by rw [im];exact (abs_lt.mp h).2.le)]
  unfold lift;ring

#print axioms lifted
#print axioms avoids
#print axioms turns
#print axioms chart_an
#print axioms chart_path
end AdS5CFT4.SUSY.LocalCircleLog
