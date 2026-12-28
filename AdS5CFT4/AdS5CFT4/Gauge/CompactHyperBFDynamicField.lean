import AdS5CFT4.Gauge.CompactHyperBFPositive
/-! Lorentzian KG-time kinetic norm of a finite-temperature
compact-horizon BF mode. The previous constant-u trial has
divergent time norm at the bolt/horizon. Use the genuine
weighted-form profile u=(1-h²/r²)^s, s>0. This is a Lorentzian
weighted radial form-domain trial, not a smooth Euclidean saddle
or an assumed eigenfunction of the full dynamical problem. -/
noncomputable section
namespace AdS5CFT4.Gauge.CompactHyperBF
open Real Set Filter MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Localization.ReplicaBlackHole (f mass)
def tvar(h r:ℝ):ℝ:=1-h^2/r^2
def td(h r:ℝ):ℝ:=2*h^2/r^3
def dynamicField(h s r:ℝ):ℝ:=trial r*(tvar h r)^s
theorem tvar_pos {h r:ℝ}(hh:0<h)(hr:h<r):0<tvar h r:=by
  unfold tvar
  apply sub_pos.mpr
  apply (div_lt_iff₀ (sq_pos_of_pos (hh.trans hr))).mpr
  simpa using pow_lt_pow_left₀ hr hh.le (by decide:2≠0)
theorem tvar_jet(h:ℝ){r:ℝ}(hr:0<r):HasDerivAt (tvar h) (td h r) r:=by
  unfold tvar td
  apply (((hasDerivAt_const r (h^2)).div (hasDerivAt_pow 2 r) (pow_ne_zero _ hr.ne')).const_sub 1).congr_deriv
  field_simp [hr.ne'] <;>ring
theorem actual_dynamic_jet {h r:ℝ}(hh:0<h)(hr:h<r)(s:ℝ):
    HasDerivAt (dynamicField h s)
      (-2/r^3*(tvar h r)^s+trial r*(s*(tvar h r)^(s-1)*td h r)) r:=by
  have J:HasDerivAt (fun r=>tvar h r ^ s) (_:ℝ) r:=
    (tvar_jet h (hh.trans hr)).rpow_const (Or.inl (tvar_pos hh hr).ne')
  unfold dynamicField
  apply ((actual_trial_jet (hh.trans hr)).mul J).congr_deriv
  unfold trial td
  ring
theorem actual_dynamic_completed_D {h r:ℝ}(hh:0<h)(hr:h<r)(s:ℝ):
    deriv (dynamicField h s) r+2*dynamicField h s r/r=
      (2*h^2/r^5)*(s*(tvar h r)^(s-1)):=by
  rw [(actual_dynamic_jet hh hr s).deriv]
  unfold dynamicField trial td
  field_simp [(hh.trans hr).ne'] <;>ring

def radius(h t:ℝ):ℝ:=h/sqrt (1-t)
def radiusD(h t:ℝ):ℝ:=radius h t/(2*(1-t))
def A(h:ℝ):ℝ:=2*h^2-1
def B(h:ℝ):ℝ:=1-h^2
theorem radius_pos {h t:ℝ}(hh:0<h)(ht:t<1):0<radius h t:=by unfold radius;positivity
theorem radius_sq {h t:ℝ}(ht:t<1):radius h t^2=h^2/(1-t):=by
  unfold radius;rw [div_pow,sq_sqrt (sub_nonneg.mpr ht.le)]
theorem radius_ext {h t:ℝ}(hh:0<h)(ht:0<t)(ht1:t<1):h<radius h t:=by
  have P:0<sqrt (1-t):=sqrt_pos.mpr (sub_pos.mpr ht1)
  have S:sqrt (1-t)<1:=by
    apply (sq_lt_sq₀ P.le zero_le_one).mp
    rw [sq_sqrt (sub_nonneg.mpr ht1.le)];linarith
  unfold radius
  apply (lt_div_iff₀ P).mpr
  simpa using mul_lt_mul_of_pos_left S hh

theorem actual_radius_jet {h t:ℝ}(hh:0<h)(ht:t<1):HasDerivAt (radius h) (radiusD h t) t:=by
  unfold radiusD radius
  have D:=((hasDerivAt_id' t).const_sub 1).sqrt (sub_pos.mpr ht).ne'
  apply ((hasDerivAt_const t h).div D (sqrt_pos.mpr (sub_pos.mpr ht)).ne').congr_deriv
  have S:sqrt (1-t)^2=1-t:=sq_sqrt (sub_nonneg.mpr ht.le)
  field_simp [(sqrt_pos.mpr (sub_pos.mpr ht)).ne',(sub_pos.mpr ht).ne']
  nlinarith only [S,congrArg (fun x:ℝ=>h*x) S]
theorem actual_t_inverse {h t:ℝ}(hh:0<h)(ht:t<1):tvar h (radius h t)=t:=by
  unfold tvar
  rw [radius_sq ht]
  field_simp [hh.ne',(sub_pos.mpr ht).ne']
  ring
theorem actual_composed_lapse {h t:ℝ}(hh:0<h)(ht:t<1):
    f (mass h) (radius h t)=t*(A h+B h*t)/(1-t):=by
  unfold f mass A B
  rw [radius_sq ht]
  field_simp [hh.ne',(sub_pos.mpr ht).ne']
  ring
theorem actual_dynamic_value {h t:ℝ}(hh:0<h)(ht:t<1)(s:ℝ):
    dynamicField h s (radius h t)=(1/(radius h t)^2)*t^s:=by
  unfold dynamicField trial
  rw [actual_t_inverse hh ht]
#print axioms actual_dynamic_jet
#print axioms actual_dynamic_completed_D
#print axioms actual_radius_jet
#print axioms actual_composed_lapse
end AdS5CFT4.Gauge.CompactHyperBF
