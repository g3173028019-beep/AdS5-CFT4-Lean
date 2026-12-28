import AdS5CFT4.Moduli.ShapePlanePolar
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! Differentiate the actual extended bounded source under the original
Cartesian area integral, away from the UV boundary. The dominating
function is a normalized genuine kernel at a smaller fixed depth. -/
noncomputable section
namespace AdS5CFT4.Moduli.Shape
open Real Filter Set MeasureTheory AdS5CFT4.Gauge.ShearPlane
open scoped Topology
private def dn (z:ℝ)(p:ℝ×ℝ):ℝ:=(2/π)*(4*z^3/(den z p.1 p.2)^3-6*z^5/(den z p.1 p.2)^4)
private theorem diffK {s:ℝ}(sp:0<s)(p:ℝ×ℝ):HasDerivAt (fun z=>K z p.1 p.2) (dn s p) s:=by
  have h:0<den s p.1 p.2:=by unfold den;positivity
  have d:HasDerivAt (fun x=>den x p.1 p.2) (2*s) s:=by simpa [den] using (hasDerivAt_pow 2 s).add_const (p.1^2+p.2^2)
  apply (((hasDerivAt_pow 4 s).const_mul (2/π)).fun_div (d.fun_pow 3) (pow_ne_zero _ h.ne')).congr_deriv
  simp [dn];field_simp [h.ne',pi_ne_zero] <;>ring
private theorem bound_dn {a s:ℝ}(ap:0<a)(lo:a≤s)(hi:s≤4*a)(p:ℝ×ℝ):
    |dn s p|≤(640/a)*K a p.1 p.2:=by
  let A:=den a p.1 p.2;let D:=den s p.1 p.2
  have sp:=ap.trans_le lo
  have apos:0<A:=by dsimp [A,den];positivity
  have dpos:0<D:=by dsimp [D,den];positivity
  have small:s^2≤D:=le_add_of_nonneg_right (by positivity)
  have comp:A≤D:=by dsimp [A,D,den];linarith only [pow_le_pow_left₀ ap.le lo 2]
  have w:(6*s^5)/D^4≤6*s^3/D^3:=by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    convert mul_le_mul_of_nonneg_left small (show 0≤6*s^3*D^3 by positivity) using 1 <;>ring
  have k:(4*s^3/D^3+6*s^3/D^3)≤640*a^3/A^3:=by
    rw [←add_div];apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h:=mul_le_mul (pow_le_pow_left₀ sp.le hi 3) (pow_le_pow_left₀ apos.le comp 3) (pow_nonneg apos.le _) (by positivity)
    nlinarith only [h]
  rw [dn,abs_mul,abs_of_pos (show (0:ℝ)<2/π by positivity)]
  have k':|4*s^3/D^3-6*s^5/D^4|≤640*a^3/A^3:=by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    exact (add_le_add (le_refl _) w).trans k
  change (2/π)*|4*s^3/D^3-6*s^5/D^4|≤_
  convert mul_le_mul_of_nonneg_left k' (show 0≤(2:ℝ)/π by positivity) using 1 <;> unfold K <;> dsimp [A] <;>field_simp [ap.ne',pi_ne_zero] <;>ring
def extend0 (f:ℝ×ℝ→ℝ)(z:ℝ):ℝ:=∫p:ℝ×ℝ,K z p.1 p.2*f p
theorem actual_differentiation {z:ℝ}(zp:0<z)(f:ℝ×ℝ→ℝ)(c:Continuous f)(M:ℝ)(bd:∀x,|f x|≤M):
    deriv (extend0 f) z/z^3=originalNormal z f:=by
  let a:=z/2
  have ap:0<a:=by dsimp [a];positivity
  have U:Ioo a (4*a)∈𝓝 z:=Ioo_mem_nhds (by dsimp [a];linarith) (by dsimp [a];linarith)
  have KC(s:ℝ)(sp:0<s):Continuous (fun p:ℝ×ℝ=>K s p.1 p.2):=by unfold K den;fun_prop (disch:=first | positivity | intro p;positivity)
  have DC(s:ℝ)(sp:0<s):Continuous (dn s):=by unfold dn den;fun_prop (disch:=first | positivity | intro p;positivity)
  have MP:0≤M:=(abs_nonneg _).trans (bd 0)
  have KPI(s:ℝ)(sp:0<s):Integrable (fun p:ℝ×ℝ=>K s p.1 p.2):=integrable_of_integral_eq_one (kernel_unit_mass sp)
  have KP(s:ℝ)(sp:0<s)(p:ℝ×ℝ):0≤K s p.1 p.2:=by unfold K den;positivity
  let F:=fun (s:ℝ)(p:ℝ×ℝ)=>K s p.1 p.2*f p
  let DF:=fun (s:ℝ)(p:ℝ×ℝ)=>dn s p*f p
  have fm:∀ᶠ s in 𝓝 z,AEStronglyMeasurable (F s) volume:=by
    filter_upwards [U] with s hs;exact ((KC s (ap.trans hs.1)).mul c).aestronglyMeasurable
  have fi:Integrable (F z):=by
    apply ((KPI z zp).mul_const M).mono' (((KC z zp).mul c).aestronglyMeasurable)
    filter_upwards with p
    change |K z p.1 p.2*f p|≤K z p.1 p.2*M
    rw [abs_mul,abs_of_nonneg (KP z zp p)]
    exact mul_le_mul_of_nonneg_left (bd p) (KP z zp p)
  have h:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=DF) (bound:=fun p=>(640/a)*K a p.1 p.2*M) U fm fi
    ((DC z zp).mul c).aestronglyMeasurable (Eventually.of_forall (fun p s hs=>by
      change ‖dn s p*f p‖≤_;rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (bound_dn ap hs.1.le hs.2.le p) (bd p) (abs_nonneg _) (mul_nonneg (by positivity) (KP a ap p))))
    (((KPI a ap).const_mul (640/a)).mul_const M)
    (Eventually.of_forall (fun p s hs=>(diffK (ap.trans hs.1) p).mul_const (f p)))
  rw [show deriv (extend0 f) z=∫p:ℝ×ℝ,DF z p from h.2.deriv,←integral_div,originalNormal]
  apply integral_congr_ae;filter_upwards with p;rw [(diffK zp p).deriv];dsimp [DF];ring
#print axioms actual_differentiation
end AdS5CFT4.Moduli.Shape
