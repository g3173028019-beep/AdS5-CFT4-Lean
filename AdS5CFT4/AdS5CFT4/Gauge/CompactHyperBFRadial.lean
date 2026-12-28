import AdS5CFT4.Moduli.RenyiRebuiltBFSafe
/-! Compact hyperbolic horizon quotient Σ=H³/Γ. The constant
angular mode is square-integrable here (finite volume input),
unlike normalizable L² modes on noncompact H³. Work at L=1,
standard zero-log-source BF boundary condition m²=−4.
Reuse actual measured hyperbolic radial derivative identity,
but remove the angular Hardy cost appropriate only to H³. -/
noncomputable section
namespace AdS5CFT4.Gauge.CompactHyperBF
open Real MeasureTheory Set Filter
open scoped Interval Topology
open AdS5CFT4.Localization.ReplicaBlackHole (H mass f fd f_der smooth_eq hpos nonextreme exterior one factor)

def bare(m:ℝ)(φ:ℝ→ℝ)(r:ℝ):ℝ:=r^3*f m r*(deriv φ r)^2-4*r^3*φ r^2
def square(m:ℝ)(φ:ℝ→ℝ)(r:ℝ):ℝ:=
    r^3*f m r*(deriv φ r+2*φ r/r)^2+4*m/r*φ r^2
def work:=AdS5CFT4.Moduli.RenyiRebuilt.radialWork
/-- Exact compact angular-zero-mode identity, not the old
noncompact λ≥1 form. -/
theorem actual_identity {m r:ℝ}{φ:ℝ→ℝ}(hr:0<r)(dφ:DifferentiableAt ℝ φ r):
    HasDerivAt (work m φ) (square m φ r-bare m φ r) r:=by
  have A:=AdS5CFT4.Moduli.RenyiRebuilt.radial_id (m:=m) hr dφ
  unfold work
  apply A.congr_deriv
  unfold square bare AdS5CFT4.Moduli.RenyiRebuilt.radialSq AdS5CFT4.Moduli.RenyiRebuilt.radialBare
  ring
def ct(m:ℝ)(φ:ℝ→ℝ)(r:ℝ):ℝ:=2*r^3*sqrt (f m r)*φ r^2
def action(h R:ℝ)(φ:ℝ→ℝ):ℝ:=(∫r in h..R,bare (mass h) φ r)+ct (mass h) φ R
theorem actual_bolt_zero {h:ℝ}(hh:0<h)(φ:ℝ→ℝ):work (mass h) φ h=0:=by
  unfold work AdS5CFT4.Moduli.RenyiRebuilt.radialWork
  rw [factor hh]
  ring
theorem finite_completion {h R:ℝ}(hh:0<h)(hR:h≤R)(φ:ℝ→ℝ)
    (D:∀r>0,DifferentiableAt ℝ φ r)
    (hb:IntervalIntegrable (bare (mass h) φ) volume h R)
    (hs:IntervalIntegrable (square (mass h) φ) volume h R):
    action h R φ=(∫r in h..R,square (mass h) φ r)+ct (mass h) φ R-work (mass h) φ R:=by
  -- use the exact ordinary derivative on the closed positive interval
  have E:(∫r in h..R,square (mass h) φ r-bare (mass h) φ r)=work (mass h) φ R-work (mass h) φ h:=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hs.sub hb)
    intro r hr
    have rp:0<r:=hh.trans_le (by rw [uIcc_of_le hR] at hr;exact hr.1)
    exact actual_identity rp (D r rp)
  rw [intervalIntegral.integral_sub hs hb,actual_bolt_zero hh φ,sub_zero] at E
  unfold action
  linarith

/-- Original BF counterterm, evaluated on the selected finite
induced boundary metric with zero logarithmic source. -/
theorem actual_boundary_remainder {q R:ℝ}(hq:0<q)(hR:H q<R)(φ:ℝ→ℝ):
    ct (mass (H q)) φ R-work (mass (H q)) φ R=
    2*(sqrt (f (mass (H q)) R/R^2)-f (mass (H q)) R/R^2)*(R^2*φ R)^2:=by
  have rp:0<R:=(hpos hq).trans hR
  have F:0<f (mass (H q)) R:=exterior hq hR
  unfold ct work AdS5CFT4.Moduli.RenyiRebuilt.radialWork
  rw [sqrt_div F.le,sqrt_sq rp.le]
  field_simp [rp.ne'] <;>ring
theorem actual_q_mass_sign {q:ℝ}(hq:0<q):
    (0≤mass (H q)↔q≤1) ∧ (mass (H q)<0↔1<q) ∧ (mass (H q)=0↔q=1):=by
  have hp:=hpos hq
  have B:=nonextreme hq
  have S:=smooth_eq hq
  have E:q-1=(1-H q)*(2*H q+1)/(2*(H q)^2-1):=by
    apply (eq_div_iff B.ne').mpr
    linear_combination S
  have a:0<2*H q+1:=by positivity
  have D:mass (H q)=(H q)^2*(H q+1)*(H q-1):=by unfold mass;ring
  have c:0<(H q)^2*(H q+1):=by positivity
  have Qsign:0≤mass (H q)↔q≤1:=by
    rw [D,mul_nonneg_iff_of_pos_left c,sub_nonneg]
    constructor
    · intro h
      have N:(1-H q)*(2*H q+1)≤0:=mul_nonpos_of_nonpos_of_nonneg (by linarith) a.le
      have Z: q-1≤0:=by rw [E];exact div_nonpos_of_nonpos_of_nonneg N B.le
      linarith
    · intro h
      have N: q-1≤0:=by linarith
      rw [E,div_le_iff₀ B,zero_mul] at N
      have Z:1-H q≤0:=by
        by_contra! Z
        exact not_lt_of_ge N (mul_pos Z a)
      linarith
  refine ⟨Qsign,by simpa only [not_le] using not_congr Qsign,?_⟩
  rw [D,mul_eq_zero,or_iff_right c.ne',sub_eq_zero]
  constructor
  · intro z;rw [z] at E;norm_num at E;linarith
  · intro z;subst q;exact one
#print axioms actual_identity
#print axioms finite_completion
#print axioms actual_boundary_remainder
#print axioms actual_q_mass_sign
end AdS5CFT4.Gauge.CompactHyperBF
