import AdS5CFT4.Gauge.TwistedIRLinear
/-! True radial exponent solutions on the selected AdS3 product
vacuum. A0=r/ℓ. In FG z=e^(−r/ℓ), the boundary powers z^Δ
are exactly the derivatives of the displayed real exponential.
This is the homogeneous indicial equation, not angular KK/QNM
completeness or a selected quantization in the BF window. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.IR
open Real
def radialMode(L Δ r:ℝ):ℝ:=exp (-(Δ/ell L)*r)
def radialModeD(L Δ r:ℝ):ℝ:= -(Δ/ell L)*radialMode L Δ r
def radialModeDD(L Δ r:ℝ):ℝ:=(Δ/ell L)^2*radialMode L Δ r
theorem actual_mode_jets(L Δ r:ℝ):
    HasDerivAt (radialMode L Δ) (radialModeD L Δ r) r∧
    HasDerivAt (radialModeD L Δ) (radialModeDD L Δ r) r:=by
  constructor
  · exact exp_jet (-(Δ/ell L)) r
  · unfold radialModeD radialModeDD
    apply ((exp_jet (-(Δ/ell L)) r).const_mul (-(Δ/ell L))).congr_deriv
    unfold radialMode;ring
theorem actual_radial_mode_equiv {L:ℝ}(hl:0<L)(m Δ r:ℝ):
    radialModeDD L Δ r+2/ell L*radialModeD L Δ r-m*radialMode L Δ r=0 ↔
      Δ*(Δ-2)=m*(ell L)^2:=by
  have E:0<ell L:=by unfold ell;positivity
  have F:radialMode L Δ r≠0:=exp_ne_zero _
  have J:radialModeDD L Δ r+2/ell L*radialModeD L Δ r-m*radialMode L Δ r=
      (Δ*(Δ-2)-m*(ell L)^2)/(ell L)^2*radialMode L Δ r:=by
    unfold radialModeDD radialModeD
    field_simp [E.ne'];ring
  rw [J,mul_eq_zero,or_iff_left F,div_eq_zero_iff,or_iff_left (pow_ne_zero _ E.ne'),sub_eq_zero]
theorem actual_IR_homogeneous_modes {L:ℝ}(hl:0<L)(Δ r:ℝ):
    (radialModeDD L Δ r+2/ell L*radialModeD L Δ r-breathingMass L*radialMode L Δ r=0↔Δ=10/3∨Δ= -(4/3))∧
    (radialModeDD L Δ r+2/ell L*radialModeD L Δ r-scalarMass L*radialMode L Δ r=0↔Δ=4/3∨Δ=2/3):=by
  rw [actual_radial_mode_equiv hl,actual_radial_mode_equiv hl]
  exact ⟨(actual_dimensions hl).1 Δ,(actual_dimensions hl).2.1 Δ⟩
#print axioms actual_mode_jets
#print axioms actual_IR_homogeneous_modes
end AdS5CFT4.Gauge.TwistedMagnetic.IR
