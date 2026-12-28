import AdS5CFT4.Gauge.STUOpticalMatrixFamily
/-! Restore the actual homogeneous metric shift by the Einstein
momentum constraint with zero UV metric source. Its radial kernel
is integrable at both endpoints even for arbitrary unequal charges. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUOptical
open Real Complex Filter Set Matrix AdS5CFT4.Moduli.STU
open scoped Topology BigOperators
def shiftWeight(P:Params)(u:ℝ):ℝ:=2*sqrt (horizonM P.Q P.h)*u^3/(P.h^4*G P u)
def shiftD(P:Params)(s:ℂ)(a:CV)(u:ℝ):ℂ:=
  (shiftWeight P u:ℂ)*STURCurrentMode.overlapC P.Q (rawA P s (seed P s a) u)
def shift(P:Params)(s:ℂ)(a:CV)(u:ℝ):ℂ:=∫t in 0..u,shiftD P s a t
theorem shiftD_cont(P:Params)(s:ℂ)(a:CV):Continuous (shiftD P s a):=by
  have C:Continuous (shiftWeight P):=by
    unfold shiftWeight
    have N:Continuous (fun u:ℝ=>2*sqrt (horizonM P.Q P.h)*u^3):=continuous_const.mul (continuous_id.pow 3)
    have D:Continuous (fun u:ℝ=>P.h^4*G P u):=continuous_const.mul (Gcont P)
    exact N.div D (fun u=>mul_ne_zero (pow_ne_zero _ P.hp.ne') (Gpos P u).ne')
  unfold shiftD STURCurrentMode.overlapC
  apply (continuous_ofReal.comp C).mul
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (rawA_cont P s _ i)
theorem actual_shift_jet(P:Params)(s:ℂ)(a:CV)(u:ℝ):
    HasDerivAt (shift P s a) (shiftD P s a u) u:=by
  have C:=shiftD_cont P s a
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _) (C.stronglyMeasurableAtFilter ..) C.continuousAt
theorem shift_zero(P:Params)(s:ℂ)(a:CV):shift P s a 0=0:=by simp [shift]
theorem shift_cont(P:Params)(s:ℂ)(a:CV):Continuous (shift P s a):=
  continuous_iff_continuousAt.mpr (fun u=>(actual_shift_jet P s a u).continuousAt)
theorem actual_shift_constraint(P:Params)(s:ℂ)(a:CV){u:ℝ}(hu:0<u):
    shiftD P s a u=(P.h/u^2:ℝ)*∑i:I,
      (STUIncoherent.coefficient P.Q (horizonM P.Q P.h) (P.h/u) i:ℂ)*rawA P s (seed P s a) u i:=by
  have r:0<P.h/u:=div_pos P.hp hu
  have M:=horizonM_pos P.hp P.qp
  have G0:AdS5CFT4.Moduli.STU.P P.Q (P.h/u)=(P.h/u)^6*G P u:=by
    unfold G STUTensor.g AdS5CFT4.Moduli.STU.P B STUTensor.a
    field_simp [P.hp.ne',hu.ne'] <;>ring
  have C (i:I) :STUIncoherent.coefficient P.Q (horizonM P.Q P.h) (P.h/u) i=
    2*(P.h/u)*sqrt (horizonM P.Q P.h)*b P i/AdS5CFT4.Moduli.STU.P P.Q (P.h/u):=(STUIncoherent.physical_coefficients M r P.qp i).2.1
  unfold shiftD STURCurrentMode.overlapC shiftWeight
  simp_rw [C,G0]
  simp only [Fin.sum_univ_three,b]
  push_cast
  field_simp [ofReal_ne_zero.mpr P.hp.ne',ofReal_ne_zero.mpr hu.ne',ofReal_ne_zero.mpr (Gpos P u).ne'] <;>ring
#print axioms actual_shift_jet
#print axioms actual_shift_constraint
end AdS5CFT4.Gauge.STUOptical
