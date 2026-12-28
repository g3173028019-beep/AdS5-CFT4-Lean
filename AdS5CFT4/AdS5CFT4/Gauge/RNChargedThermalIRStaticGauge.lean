import AdS5CFT4.Gauge.RNChargedThermalIRCompact
/-! Actual EF→static chart and local gauge transformation of the
finite-temperature AdS₂ charged scalar. The apparent complex shift
of the EF UV power is precisely the radial gauge phase, not a
different gauge-invariant scaling dimension. Only exact factors
and the local gauge transformation are established; no assumed
Gauss connection formula or full retarded Green function. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNChargedThermalIR
open Real Complex Filter Set
open AdS5CFT4.Gauge.RNVector.IR (radius2)
open scoped Topology
def tort(L b y:ℝ):ℝ:=radius2 L/(2*b)*Real.log (xc b y)
def gaugePrim(L E b y:ℝ):ℝ:= -E*radius2 L*Real.log (y+b)

theorem tort_jet {L b y:ℝ}(hl:0<L)(hb:0<b)(hy:b<y):
    HasDerivAt (tort L b) (1/fIR L b y) y:=by
  have D:0<y+b:=by linarith
  have hx:0<xc b y:=(chart hb hy).1
  have B:0<y-b:=sub_pos.mpr hy
  unfold tort
  apply (((chart_jets D).1.log hx.ne').const_mul (radius2 L/(2*b))).congr_deriv
  unfold fIR xc xc1
  field_simp [D.ne',B.ne',hb.ne',(show radius2 L≠0 by unfold radius2;positivity),
    show y^2-b^2≠0 by nlinarith [mul_pos D B]] <;>ring

theorem gaugePrim_jet {L b y:ℝ}(hl:0<L)(hb:0<b)(hy:b<y)(E:ℝ):
    HasDerivAt (gaugePrim L E b) (-(E*(y-b))/fIR L b y) y:=by
  have D:0<y+b:=by linarith
  have B:0<y-b:=sub_pos.mpr hy
  unfold gaugePrim fIR
  apply ((((hasDerivAt_id' y).add_const b).log D.ne').const_mul (-E*radius2 L)).congr_deriv
  field_simp [D.ne',B.ne',(show radius2 L≠0 by unfold radius2;positivity),
    show y^2-b^2≠0 by nlinarith [mul_pos D B]] <;>ring

theorem actual_static_pair {L b y:ℝ}(hl:0<L)(hb:0<b)(hy:b<y)(dt dy E:ℝ):
    let dv:=dt+deriv (tort L b) y*dy;
    -(fIR L b y)*dv^2+2*dv*dy= -fIR L b y*dt^2+dy^2/fIR L b y ∧
      E*(y-b)*dv+deriv (gaugePrim L E b) y*dy=E*(y-b)*dt:=by
  dsimp only
  rw [(tort_jet hl hb hy).deriv,(gaugePrim_jet hl hb hy E).deriv]
  have H:0<fIR L b y:=by
    unfold fIR
    have B:0<y-b:=sub_pos.mpr hy
    have D:0<y+b:=by linarith
    apply div_pos _ (by unfold radius2;positivity)
    nlinarith [mul_pos D B]
  constructor <;>field_simp [H.ne'] <;>ring

def phaseStatic(L b E q:ℝ)(s:ℂ)(y:ℝ):ℂ:=
  Complex.exp (s*(tort L b y:ℝ)+I*(q*gaugePrim L E b y:ℝ))
def staticRadial(L b E q:ℝ)(s:ℂ)(Q:ℝ→ℂ)(y:ℝ):ℂ:=phaseStatic L b E q s y*Q y

theorem true_phase_jet {L b y:ℝ}(hl:0<L)(hb:0<b)(hy:b<y)(E q:ℝ)(s:ℂ):
    HasDerivAt (phaseStatic L b E q s)
      (phaseStatic L b E q s y*(covFreq E b q s y)/(fIR L b y:ℝ)) y:=by
  have R:=(tort_jet hl hb hy).ofReal_comp.const_mul s
  have A:=((gaugePrim_jet hl hb hy E).const_mul q).ofReal_comp.const_mul I
  unfold phaseStatic covFreq
  apply (R.fun_add A).cexp.congr_deriv
  push_cast
  ring

theorem actual_static_covariance {L b y:ℝ}(hl:0<L)(hb:0<b)(hy:b<y)(E q:ℝ)(s:ℂ)
    {Q:ℝ→ℂ}{P:ℂ}(d:HasDerivAt Q P y):
    HasDerivAt (staticRadial L b E q s Q)
       (phaseStatic L b E q s y*(P+covFreq E b q s y/(fIR L b y:ℝ)*Q y)) y:=by
  unfold staticRadial
  apply ((true_phase_jet hl hb hy E q s).fun_mul d).congr_deriv
  ring

/-- The original EF exponent h=Δ−ic has an extra local gauge
phase. The exact transformed radial wave with the same F is
(1−x)^Δ times a temperature-dependent constant phase and the
regular tortoise factor. c=qER, no UV matching premise. -/
theorem actual_power_removal {L b y:ℝ}(hl:0<L)(hb:0<b)(hy:b<y)(E q:ℝ)(s Δ:ℂ)(F:ℝ→ℂ):
    phaseStatic L b E q s y*base (Δ-I*(q*E*radius2 L:ℝ)) (xc b y)*F (xc b y)=
      Complex.exp (s*(tort L b y:ℝ)-I*(q*E*radius2 L:ℝ)*(Real.log (2*b):ℝ))*
        base Δ (xc b y)*F (xc b y):=by
  have D:0<y+b:=by linarith
  have B:0<2*b:=by positivity
  have H:1-xc b y=2*b/(y+b):=by unfold xc;field_simp [D.ne'] <;>ring
  have J:Real.log (1-xc b y)=Real.log (2*b)-Real.log (y+b):=by
    rw [H,Real.log_div B.ne' D.ne']
  unfold phaseStatic base gaugePrim
  rw [←Complex.exp_add,←Complex.exp_add]
  congr 2
  rw [J]
  push_cast
  ring

theorem actual_tort_UV {L b:ℝ}(hl:0<L)(hb:0<b):
    Tendsto (tort L b) atTop (𝓝 0):=by
  have R:Tendsto (fun y:ℝ=>y+b) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_id
  have J:Tendsto (fun y:ℝ=>2*b/(y+b)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop R
  have T:Tendsto (xc b) atTop (𝓝 1):=by
    have N:=J.const_sub (1:ℝ)
    simp only [sub_zero] at N
    apply N.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    have D:0<y+b:=by positivity
    unfold xc;field_simp [D.ne'] <;>ring
  have C:=((Real.continuousAt_log (show (1:ℝ)≠0 by norm_num)).tendsto.comp T).const_mul (radius2 L/(2*b))
  change Tendsto (fun y=>radius2 L/(2*b)*Real.log (xc b y)) atTop (𝓝 0)
  simpa [Real.log_one] using C

#print axioms actual_static_pair
#print axioms actual_static_covariance
#print axioms actual_power_removal
#print axioms actual_tort_UV
end AdS5CFT4.Gauge.RNChargedThermalIR
