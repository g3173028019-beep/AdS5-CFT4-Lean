import AdS5CFT4.Gauge.ShearRealUVSource
/-! Actual Euclidean UV source, with the sign flip imposed by ω=iQ.
The resonant logarithm has the same coefficient, the quadratic source
coefficient and the frequency term change sign. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Euclidean
open Real Set RealFrequency
def sourceE (Q s:ℝ):ℝ:=source Q s-2*alpha Q*s^2
def sourceED (Q s:ℝ):ℝ:=sourceD Q s-4*alpha Q*s
def sourceEDD (Q s:ℝ):ℝ:=sourceDD Q s-4*alpha Q
theorem sourceE_cont (Q:ℝ):Continuous (sourceE Q):=
  (source_cont Q).sub (continuous_const.mul (continuous_id.pow 2))
theorem sourceED_cont (Q:ℝ):Continuous (sourceED Q):=
  (sourceD_cont Q).sub (continuous_const.mul continuous_id)
theorem sourceE_d (Q:ℝ) {s:ℝ} (h:0<s):HasDerivAt (sourceE Q) (sourceED Q s) s:=by
  apply ((source_d Q h).sub (((hasDerivAt_id' s).pow 2).const_mul (2*alpha Q))).congr_deriv
  unfold sourceED;ring
theorem sourceEDD_d (Q:ℝ) {s:ℝ} (h:0<s):HasDerivAt (sourceED Q) (sourceEDD Q s) s:=by
  apply ((sourceDD_d Q h).sub ((hasDerivAt_id' s).const_mul (4*alpha Q))).congr_deriv
  unfold sourceEDD;simp
def massE (Q s:ℝ):ℝ:= -(mass Q s)
def regMassE (Q s:ℝ):ℝ:= -16*s^2/black s+massE Q s
theorem regMassE_eq (Q:ℝ) {s:ℝ} (h:0<s):regMassE Q s=4*drift s/s+massE Q s:=by
  unfold regMassE drift;field_simp [h.ne'];ring
def residueE (Q s:ℝ):ℝ:= -Q^2*beta Q*Real.log s
   -4/black s*(-2*alpha Q+beta Q*s*(4*rlog s+s))
   -Q^2*(2-s^4)/(black s)^2*sourceE Q s
theorem sourceE_residue (Q:ℝ) {s:ℝ} (h:s∈Ioo (0:ℝ) 1):
    sourceEDD Q s+(drift s-3/s)*sourceED Q s+massE Q s*sourceE Q s=s^4*residueE Q s:=by
  have f:0<black s:=bpos ⟨h.1.le,h.2⟩
  unfold sourceEDD sourceDD drift sourceED sourceD massE mass residueE sourceE source rlog alpha beta
  field_simp [h.1.ne',f.ne']
  unfold black;ring
theorem sourceE_at_zero (Q:ℝ):sourceE Q 0=1:=by simp [sourceE,source_at_zero]
theorem sourceED_at_zero (Q:ℝ):sourceED Q 0=0:=by simp [sourceED,sourceD_at_zero]
#print axioms sourceE_residue
#print axioms sourceE_d
#print axioms sourceEDD_d
end AdS5CFT4.Gauge.ShearSpectral.Euclidean

