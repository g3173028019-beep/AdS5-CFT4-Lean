import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
/-! Actual mass subtraction in the static Gaussian ring determinant.
The finite remainder t−log(1+t), t≥0, is bounded at both ends by
min(t,t²/2); derive the second bound by the original logarithmic derivative.
No dimensionally regularized finite integral is used as a premise. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalRing
open Real Set Filter

def rem(t:ℝ):ℝ:=t-log (1+t)
def gap(t:ℝ):ℝ:=log (1+t)-t+t^2/2

theorem rem_nonneg {t:ℝ}(h:0≤t):0≤rem t:=by
  unfold rem;linarith [log_le_sub_one_of_pos (by linarith :0<1+t)]
theorem rem_le_linear {t:ℝ}(h:0≤t):rem t≤t:=by
  unfold rem;linarith [log_nonneg (by linarith :1≤1+t)]

theorem gap_jet {t:ℝ}(h:0≤t):HasDerivAt gap (t^2/(1+t)) t:=by
  have D:=((Real.hasDerivAt_log (show 1+t≠0 by linarith)).comp t ((hasDerivAt_id' t).const_add 1))
  have E:=((hasDerivAt_pow 2 t).div_const 2)
  unfold gap
  convert (D.sub (hasDerivAt_id' t)).add E using 1
  · funext u;rfl
  · field_simp [show 1+t≠0 by linarith,show t+1≠0 by linarith];ring

theorem rem_le_quadratic {t:ℝ}(h:0≤t):rem t≤t^2/2:=by
  have M:MonotoneOn gap (Ici (0:ℝ)):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (fun s hs=>(gap_jet hs).continuousAt.continuousWithinAt)
    · intro s hs;rw [interior_Ici] at hs;exact (gap_jet hs.le).differentiableAt.differentiableWithinAt
    · intro s hs;rw [interior_Ici] at hs;have hs0:0<s:=hs;rw [(gap_jet hs0.le).deriv];exact div_nonneg (sq_nonneg s) (by linarith)
  have E:=M (show (0:ℝ)∈Ici 0 by simp) h h
  norm_num [gap] at E
  unfold rem;linarith

def rad(m p:ℝ):ℝ:=p^2*rem (m^2/p^2)
def work(m p:ℝ):ℝ:=p^3*rem (m^2/p^2)/3

theorem rad_nonneg (m:ℝ){p:ℝ}(h:0<p):0≤rad m p:=mul_nonneg (sq_nonneg _) (rem_nonneg (by positivity))
theorem work_nonneg (m:ℝ){p:ℝ}(h:0<p):0≤work m p:=by unfold work;exact div_nonneg (mul_nonneg (pow_nonneg h.le _) (rem_nonneg (by positivity))) (by norm_num)
theorem work_uv_bound (m:ℝ){p:ℝ}(h:0<p):work m p≤p*m^2/3:=by
  unfold work
  have H:=mul_le_mul_of_nonneg_left (rem_le_linear (show 0≤m^2/p^2 by positivity)) (pow_nonneg h.le 3)
  have E:p^3*(m^2/p^2)=p*m^2:=by field_simp [h.ne'] <;>ring
  rw [E] at H
  linarith

theorem work_ir_bound(m:ℝ){p:ℝ}(h:0<p):work m p≤m^4/(6*p):=by
  unfold work
  have H:=mul_le_mul_of_nonneg_left (rem_le_quadratic (show 0≤m^2/p^2 by positivity)) (pow_nonneg h.le 3)
  have E:p^3*((m^2/p^2)^2/2)=m^4/(2*p):=by field_simp [h.ne'] <;>ring
  rw [E] at H
  have Q:(m^4/(2*p))/3=m^4/(6*p):=by ring
  rw [←Q];exact div_le_div_of_nonneg_right H (by norm_num)
#print axioms rem_le_quadratic
#print axioms work_uv_bound
#print axioms work_ir_bound
end AdS5CFT4.Gauge.ThermalRing
