import AdS5CFT4.Gauge.BFThermalMixedFluxSource
import AdS5CFT4.Moduli.BFScreenEnergy
/-! Genuine critical thermal BF field as a ground-state transform.
Trial shape w multiplies the positive exact regular Y0. The original
BF mass energy and counterterm are integrated on each finite cutoff,
with the horizon contribution exactly zero. Logarithmic boundary
counterterm and mixed finite term are treated in the next leaf. -/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Moduli.BFScreen
structure Shape where
  w:ℝ→ℝ
  d:ℝ→ℝ
  jet:∀z∈Ioc (0:ℝ) 1,HasDerivAt w (d z) z
  dc:ContinuousOn d (Ioc (0:ℝ) 1)
def field(A:Shape)(z:ℝ):ℝ:=horizonY z*A.w z
def fieldD(A:Shape)(z:ℝ):ℝ:=horizonD z*A.w z+horizonY z*A.d z
def groundDensity(A:Shape)(z:ℝ):ℝ:=z*f z*horizonY z^2*(A.d z)^2
def groundBoundary(A:Shape)(z:ℝ):ℝ:=horizonFlux z*horizonY z*(A.w z)^2
theorem field_jet(A:Shape){z:ℝ}(hz:z∈Ioc (0:ℝ) 1):HasDerivAt (field A) (fieldD A z) z:=
  (horizonY_jet (horizon_interval_disk hz)).mul (A.jet z hz)
theorem actual_ground_jet(A:Shape){z:ℝ}(hz:z∈Ioc (0:ℝ) 1):
    HasDerivAt (groundBoundary A) (reg z (field A z) (fieldD A z)-groundDensity A z) z:=by
  have T:=(((actual_horizon_zero_momentum hz).mul (horizonY_jet (horizon_interval_disk hz))).mul ((A.jet z hz).pow 2))
  unfold groundBoundary reg field fieldD groundDensity
  apply T.congr_deriv
  unfold flux
  simp only [Pi.pow_apply,Pi.mul_apply]
  norm_num
  ring
theorem actual_mixed_cutoff(A:Shape){e:ℝ}(he:e∈Ioo (0:ℝ) 1):
    cutoff (field A) (fieldD A) e=
      (∫z in e..1,groundDensity A z)-groundBoundary A e:=by
  have W:ContinuousOn A.w (Icc e 1):=fun z hz=>(A.jet z ⟨he.1.trans_le hz.1,hz.2⟩).continuousAt.continuousWithinAt
  have WD:ContinuousOn A.d (Icc e 1):=A.dc.mono (fun z hz=>⟨he.1.trans_le hz.1,hz.2⟩)
  have Y:ContinuousOn horizonY (Icc e 1):=fun z hz=>(horizonY_jet (horizon_interval_disk ⟨he.1.trans_le hz.1,hz.2⟩)).continuousAt.continuousWithinAt
  have D:ContinuousOn horizonD (Icc e 1):=fun z hz=>(horizonD_jet (horizon_interval_disk ⟨he.1.trans_le hz.1,hz.2⟩)).continuousAt.continuousWithinAt
  have U:ContinuousOn (field A) (Icc e 1):=Y.mul W
  have UD:ContinuousOn (fieldD A) (Icc e 1):=(D.mul W).add (Y.mul WD)
  have X:ContinuousOn (fun z:ℝ=>z) (Icc e 1):=continuous_id.continuousOn
  have F:ContinuousOn f (Icc e 1):=continuousOn_const.sub (X.pow 4)
  have Z:∀z∈Icc e 1,z≠0:=fun z hz=>(he.1.trans_le hz.1).ne'
  have B:ContinuousOn (fun z=>bare z (field A z) (fieldD A z)) (Icc e 1):=
    ((F.div X Z).mul (((U.const_mul 2).add (X.mul UD)).pow 2)).sub ((continuousOn_const.div X Z).mul (U.pow 2))
  have R:ContinuousOn (fun z=>reg z (field A z) (fieldD A z)) (Icc e 1):=
    ((X.mul F).mul (UD.pow 2)).add (((X.pow 3).const_mul 4).mul (U.pow 2))
  have G:ContinuousOn (groundDensity A) (Icc e 1):=((X.mul F).mul (Y.pow 2)).mul (WD.pow 2)
  have H:ContinuousOn (groundBoundary A) (Icc e 1):=(((X.mul F).mul D).mul Y).mul (W.pow 2)
  have Q:ContinuousOn (uvBoundary (field A)) (Icc e 1):=(F.const_mul 2).mul (U.pow 2)
  have I0:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he.2.le Q
    (fun z hz=>uvBoundary_deriv (he.1.trans hz.1) (field_jet A ⟨he.1.trans hz.1,hz.2.le⟩))
      ((B.sub R).intervalIntegrable_of_Icc he.2.le)
  rw [intervalIntegral.integral_sub (B.intervalIntegrable_of_Icc he.2.le) (R.intervalIntegrable_of_Icc he.2.le)] at I0
  have I1:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he.2.le H
    (fun z hz=>actual_ground_jet A ⟨he.1.trans hz.1,hz.2.le⟩)
    ((R.sub G).intervalIntegrable_of_Icc he.2.le)
  rw [intervalIntegral.integral_sub (R.intervalIntegrable_of_Icc he.2.le) (G.intervalIntegrable_of_Icc he.2.le)] at I1
  have E0:uvBoundary (field A) 1=0:=by simp [uvBoundary,f]
  have E1:groundBoundary A 1=0:=by unfold groundBoundary;rw [show horizonFlux 1=0 from horizon_flux_zero];ring
  unfold cutoff
  linarith
theorem actual_ground_nonneg(A:Shape){e:ℝ}(he:e∈Ioo (0:ℝ) 1):
    0≤∫z in e..1,groundDensity A z:=by
  apply intervalIntegral.integral_nonneg he.2.le
  intro z hz
  have Z:0≤z:=he.1.le.trans hz.1
  have F:0≤f z:=sub_nonneg.mpr (pow_le_one₀ Z hz.2)
  unfold groundDensity
  positivity
#print axioms actual_ground_jet
#print axioms actual_mixed_cutoff
#print axioms actual_ground_nonneg
end AdS5CFT4.Gauge.MassThermal
