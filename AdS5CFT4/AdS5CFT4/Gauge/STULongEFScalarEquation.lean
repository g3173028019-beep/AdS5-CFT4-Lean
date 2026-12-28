import AdS5CFT4.Gauge.STULongEFScalarCurrent
import AdS5CFT4.Gauge.STULongEFHorizonEquation
/-! Physical EF breathing and two Cartan scalar regularity
conditions. All three use the actual scalar density current
rather than the axion density Y. Metric-current sources and
the variation of inverse volume remain explicit. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU
def efH0(Q:Charge)(r:ℝ):ℝ:=sqrt (pPoly Q r)
def efK0(Q:Charge)(M r:ℝ):ℝ:=aPoly Q M r/r
theorem actual_scalar_ef_kernels{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    let R:=rootP Q r
    let c0:=cEF Q r
    let f:=fEF Q M 1 r
    baseVolume R c0*invK R c0=efH0 Q r∧baseVolume R c0*invF R c0 f=efK0 Q M r∧
       baseVolume R c0*invZ R=r:=by
  dsimp only
  unfold baseVolume invK invF invZ cEF fEF efH0 efK0
  have R:=root_pos Q r
  have E:=root_three rp qp
  unfold entropy0 at E
  refine ⟨?_,?_,?_⟩
  · field_simp [R.ne',rp.ne'] <;>exact E
  · field_simp [R.ne',rp.ne'] <;>ring
  · field_simp [R.ne',rp.ne'] <;>ring
theorem efK0_zero{Q:Charge}{h:ℝ}(hp:0<h):efK0 Q (horizonM Q h) h=0:=by
  unfold efK0 aPoly;rw [horizon_zero hp,zero_div]
theorem efK0_jet_horizon{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):
    HasDerivAt (efK0 Q (horizonM Q h)) (4*π*Temp Q 1 h*efH0 Q h) h:=by
  unfold efK0
  apply ((D_jet hp qp (horizonM Q h)).div (hasDerivAt_id h) hp.ne').congr_deriv
  rw [horizon_zero hp]
  unfold DD Temp efH0 entropy0
  simp only [id_eq,zero_mul,sub_zero]
  field_simp [hp.ne',pi_ne_zero,(sqrt_pos.mpr (Ppos hp qp)).ne'] <;>ring
theorem efH0_jet{Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    HasDerivAt (efH0 Q) (r*c Q r*efH0 Q r) r:=by
  unfold efH0
  apply ((P_jet rp qp).sqrt (Ppos rp qp).ne').congr_deriv
  have E:sqrt (Moduli.STU.P Q r)^2=Moduli.STU.P Q r:=sq_sqrt (Ppos rp qp).le
  field_simp [(sqrt_pos.mpr (Ppos rp qp)).ne']
  rw [E];ring
def scalarV(Q:Charge)(P:EFMode)(r:ℝ):ℂ:=(efH0 Q r:ℂ)*P.ψD r+P.Sv r
def scalarR(Q:Charge)(M:ℝ)(P:EFMode)(r:ℝ):ℂ:=
  (efK0 Q M r:ℂ)*P.ψD r+P.s*(efH0 Q r:ℂ)*P.ψ r+P.Sr r
def scalarZ(P:EFMode)(r:ℝ):ℂ:=Complex.I*P.k*(r:ℂ)*P.ψ r+P.Sz r
def scalarDivEF(Q:Charge)(M:ℝ)(P:EFMode)(r:ℝ):ℂ:=
  P.s*scalarV Q P r+deriv (scalarR Q M P) r+Complex.I*P.k*scalarZ P r
def scalarEquationEF(Q:Charge)(M:ℝ)(P:EFMode)(τ BgLap force:ℝ→ℂ)(r:ℝ):ℂ:=
  scalarDivEF Q M P r-(rhoRat Q r:ℂ)*(τ r*BgLap r+force r)
theorem actual_scalar_ef_horizon{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(P:EFMode)
    (τ BgLap force:ℝ→ℂ)
    (J:HasDerivAt P.ψ (P.ψD h) h)(K:DifferentiableAt ℝ P.ψD h)
    (S:DifferentiableAt ℝ P.Sr h):
    scalarEquationEF Q (horizonM Q h) P τ BgLap force h=
      2*(P.s+((2*π*Temp Q 1 h:ℝ):ℂ))*(efH0 Q h:ℂ)*P.ψD h+
      (P.s*((h*c Q h*efH0 Q h:ℝ):ℂ)-P.k^2*(h:ℂ))*P.ψ h+
      P.s*P.Sv h+deriv P.Sr h+Complex.I*P.k*P.Sz h-
      (rhoRat Q h:ℂ)*(τ h*BgLap h+force h):=by
  have KJ:HasDerivAt (fun t=>(efK0 Q (horizonM Q h) t:ℂ)) ((4*π*Temp Q 1 h*efH0 Q h:ℝ):ℂ) h:=
    (efK0_jet_horizon hp qp).ofReal_comp
  have HJ:HasDerivAt (fun t=>(efH0 Q t:ℂ)) ((h*c Q h*efH0 Q h:ℝ):ℂ) h:=(efH0_jet hp qp).ofReal_comp
  have E:=((KJ.fun_mul K.hasDerivAt).fun_add ((HJ.const_mul P.s).fun_mul J)).fun_add S.hasDerivAt
  unfold scalarEquationEF scalarDivEF
  rw [show scalarR Q (horizonM Q h) P=(fun r=>(efK0 Q (horizonM Q h) r:ℂ)*P.ψD r+
    P.s*(efH0 Q r:ℂ)*P.ψ r+P.Sr r) by rfl,E.deriv,efK0_zero hp]
  unfold scalarV scalarZ
  push_cast
  linear_combination (P.k^2*(h:ℂ)*P.ψ h)*Complex.I_sq
#print axioms actual_scalar_ef_kernels
#print axioms actual_scalar_ef_horizon
end AdS5CFT4.Gauge.STULongDual
