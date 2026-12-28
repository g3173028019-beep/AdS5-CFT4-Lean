import AdS5CFT4.Gauge.STUShockTortoise
import AdS5CFT4.Gauge.ChaosNullShell
import AdS5CFT4.Gauge.RNChaosMaxwellShell
/-! Actual local physical Kruskal chart. The smooth coefficient at the
outer horizon is finite and nonzero even when the three charges differ.
The generic null-shell shape identity is reused from the original
five-dimensional embeddings; charge changes the physical warp derivative. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUShock
open Real Set Filter AdS5CFT4.Moduli.STU
open scoped Topology BigOperators
structure Domain(Q:Charge)(L h:ℝ):Prop where
  lp:0<L
  hp:0<h
  qp:∀i,0≤Q i
  tp:0<Temp Q L h
variable {Q:Charge}{L h:ℝ}(d:Domain Q L h)
def W(Q:Charge)(L h r:ℝ):ℝ:=exp (2*kappa Q L h*regularPart Q L h r)
def Z(Q:Charge)(L h r:ℝ):ℝ:=(h-r)*W Q L h r
def coef(Q:Charge)(L h r:ℝ):ℝ:= -(cEF Q r*radialFactor Q L h r)/(2*(kappa Q L h)^2*W Q L h r)
theorem weight_pos(Q:Charge)(L h r:ℝ):0<W Q L h r:=exp_pos _
theorem Z_horizon(Q:Charge)(L h:ℝ):Z Q L h h=0:=by simp [Z]
include d
theorem Z_strict:HasStrictDerivAt (Z Q L h) (-1) h:=by
  have ww:=((true_regular_strict d.lp d.hp d.qp d.tp le_rfl).const_mul (2*kappa Q L h)).exp
  apply (((hasStrictDerivAt_id h).const_sub h).mul ww).congr_deriv
  norm_num [W,regular_at_horizon]
def radius:ℝ→ℝ:=(Z_strict d).localInverse (Z Q L h) (-1) h (by norm_num)
theorem radius_horizon:radius d 0=h:=by
  have H:∀ᶠ r in 𝓝 h,radius d (Z Q L h r)=r:=(Z_strict d).eventually_left_inverse (by norm_num)
  simpa [Z_horizon] using H.self_of_nhds
theorem radius_jet:HasStrictDerivAt (radius d) (-1) 0:=by
  simpa [radius,Z_horizon] using (Z_strict d).to_localInverse (by norm_num:(-1:ℝ)≠0)
theorem inverse_chart:
    (∀ᶠ r in 𝓝 h,radius d (Z Q L h r)=r)∧(∀ᶠ z in 𝓝 (0:ℝ),Z Q L h (radius d z)=z):=by
  refine ⟨(Z_strict d).eventually_left_inverse (by norm_num),?_⟩
  simpa [radius,Z_horizon] using (Z_strict d).eventually_right_inverse (by norm_num:(-1:ℝ)≠0)
theorem true_chart {r:ℝ}(hr:h<r):
    Z Q L h r= -exp (2*kappa Q L h*tortoise Q L h r) ∧
      2*(kappa Q L h)^2*Z Q L h r*coef Q L h r=fEF Q (horizonM Q h) L r:=by
  have K:=kappa_pos d.lp d.hp d.qp d.tp
  have Cpos:0<cEF Q r:=by unfold cEF;positivity [root_pos Q r,d.hp.trans hr]
  constructor
  · unfold Z W tortoise
    rw [show 2*kappa Q L h*(log (r-h)/(2*kappa Q L h)+regularPart Q L h r)=
      log (r-h)+2*kappa Q L h*regularPart Q L h r by field_simp [K.ne'] <;>ring,
      exp_add,exp_log (sub_pos.mpr hr)]
    ring
  · have F:=lapse_factor (Q:=Q) d.lp d.hp (d.hp.trans hr)
    calc
      _=(r-h)*radialFactor Q L h r*cEF Q r:=by unfold Z coef;field_simp [K.ne',(weight_pos Q L h r).ne'] <;>ring
      _=_:=by rw [←F];field_simp [Cpos.ne']
def nullCoef(z:ℝ):ℝ:=coef Q L h (radius d z)
def warp(z:ℝ):ℝ:=xEF Q L (radius d z)
theorem horizon_values:
    nullCoef d 0= -cEF Q h/kappa Q L h ∧ warp d 0=xEF Q L h ∧
      HasDerivAt (warp d) (-(2*rootP Q h^2*h*c Q h/(3*L^2))) 0:=by
  have K:=kappa_pos d.lp d.hp d.qp d.tp
  refine ⟨?_,?_,?_⟩
  · rw [nullCoef,radius_horizon]
    unfold coef W
    rw [factor_horizon d.lp d.hp d.qp]
    simp [regular_at_horizon]
    field_simp [K.ne'] <;>ring
  · simp [warp,radius_horizon]
  · have H:HasDerivAt (xEF Q L) (2*rootP Q h^2*h*c Q h/(3*L^2)) (radius d 0):=by
      rw [radius_horizon];exact warp_jet d.lp d.hp d.qp
    apply (H.comp 0 (radius_jet d).hasDerivAt).congr_deriv
    ring
theorem coef_diff:DifferentiableAt ℝ (coef Q L h) h:=by
  have dd:DifferentiableAt ℝ (cEF Q) h:=by
    unfold cEF;exact differentiableAt_id.div (root_jet d.hp d.qp).differentiableAt (root_pos Q h).ne'
  have B:=radial_diff (h:=h) d.lp d.hp d.qp
  have Wd:DifferentiableAt ℝ (W Q L h) h:=
    (((true_regular_strict d.lp d.hp d.qp d.tp le_rfl).hasDerivAt.const_mul _).exp).differentiableAt
  have K:=kappa_pos d.lp d.hp d.qp d.tp
  unfold coef
  exact (dd.mul B).neg.div (Wd.const_mul _) (by positivity [weight_pos Q L h h])
theorem nullCoef_diff:DifferentiableAt ℝ (nullCoef d) 0:=by
  unfold nullCoef
  apply DifferentiableAt.comp (g:=coef Q L h) (f:=radius d)
  · rw [radius_horizon];exact coef_diff d
  · exact (radius_jet d).hasDerivAt.differentiableAt
def screenSq:ℝ:=3*deriv (warp d) 0/(2*nullCoef d 0)
theorem physical_screen:
    screenSq d=rootP Q h^2*h*c Q h*kappa Q L h/(L^2*cEF Q h):=by
  obtain ⟨A,_,B⟩:=horizon_values d
  have C:0<cEF Q h:=by unfold cEF;positivity [root_pos Q h,d.hp]
  have K:=kappa_pos d.lp d.hp d.qp d.tp
  unfold screenSq
  rw [A,B.deriv]
  field_simp [K.ne',C.ne',d.lp.ne'] <;>ring
theorem actual_null_horizon_jump (v j:ℝ)(g:Fin 3→ℝ)(D:Fin 3→Fin 3→ℝ):
    Chaos.Shell.expansion (nullCoef d 0) (warp d 0) (deriv (nullCoef d) 0) (deriv (warp d) 0) (v+j) g D-
    Chaos.Shell.expansion (nullCoef d 0) (warp d 0) (deriv (nullCoef d) 0) (deriv (warp d) 0) v 0 0
      =((∑i:Fin 3,D i i)-screenSq d*j)/(xEF Q L h):=by
  rw [Chaos.Shell.jump,←screenSq,(horizon_values d).2.1]
#print axioms inverse_chart
#print axioms true_chart
#print axioms nullCoef_diff
#print axioms actual_null_horizon_jump
end AdS5CFT4.Gauge.STUShock
