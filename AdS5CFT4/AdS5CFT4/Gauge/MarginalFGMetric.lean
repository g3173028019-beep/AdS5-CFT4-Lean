import AdS5CFT4.Gauge.TTTMetricJet
/-! Quadratic marginal scalar on an arbitrary curved boundary.
Work in a Euclidean normal orthonormal frame at the point. In
ρ=z², the pure-gravity Einstein coefficient equation is
Ric+2h+tr(h)I=0: the radial Gauss–Codazzi Ricci contribution is
−h, and the standard conformal Ricci correction 3h+tr(h)I. The
coefficient relation is the local Einstein input (not existence
of a global filling). The actual inverse and determinant first
jets, hence the matter kinetic density, are independently proved. -/
noncomputable section
namespace AdS5CFT4.Gauge.MarginalFG
open Real Matrix Filter
open AdS5CFT4.Gauge.GravitonCubic (I M metric inv vol)
open scoped BigOperators Topology
def schouten(Ric:M):M:=(1/2:ℝ)•(Ric-(Ric.trace/6)•1)
def H(Ric:M):M:= -schouten Ric
def J(Ric:M):ℝ:=Ric.trace/6
def W2(Ric:M):M:=schouten Ric-(J Ric/2)•1
def inverseDensity(Ric:M)(t:ℝ)(i j:I):ℝ:=vol (H Ric) t*inv (H Ric) t i j
theorem trace_one_4:(1:M).trace=4:=by simp
theorem trace_schouten(Ric:M):(schouten Ric).trace=J Ric:=by
  unfold schouten J
  rw [Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_smul,trace_one_4]
  simp only [smul_eq_mul]
  ring
theorem actual_Einstein_second {Ric h:M}(E:Ric+(2:ℝ)•h+h.trace•1=0):
    h=H Ric:=by
  have T:=congrArg Matrix.trace E
  simp only [Matrix.trace_add,Matrix.trace_smul,trace_one_4,Matrix.trace_zero,smul_eq_mul] at T
  have t:h.trace= -J Ric:=by unfold J;linarith
  rw [t] at E
  ext i j
  have P:=congrArg (fun G:M=>G i j) E
  unfold H schouten J at *
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.neg_apply,Matrix.zero_apply] at P ⊢
  linarith
theorem true_vol_jet(Ric:M):HasDerivAt (vol (H Ric)) (-J Ric/2) 0:=by
  have D:=AdS5CFT4.Gauge.GravitonCubic.volume_jet (H Ric)
  rw [show (H Ric).trace= -J Ric by unfold H;rw [Matrix.trace_neg,trace_schouten]] at D
  exact D
theorem true_inverse_density_jet(Ric:M)(i j:I):HasDerivAt
    (fun t=>inverseDensity Ric t i j) (W2 Ric i j) 0:=by
  unfold inverseDensity
  apply ((true_vol_jet Ric).mul (AdS5CFT4.Gauge.GravitonCubic.actual_inverse_jet (H Ric) i j)).congr_deriv
  rw [AdS5CFT4.Gauge.GravitonCubic.vol_zero,AdS5CFT4.Gauge.GravitonCubic.inv_zero]
  simp [W2,H,Matrix.sub_apply,Matrix.smul_apply]
  ring
theorem W2_actual_curvature(Ric:M)(i j:I):
    W2 Ric i j=1/2*(Ric i j-Ric.trace/3*(1:M) i j):=by
  unfold W2 schouten J
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring
theorem actual_density_limit(Ric:M)(i j:I):
    Tendsto (fun t=>(inverseDensity Ric t i j-(1:M) i j)/t) (𝓝[>] (0:ℝ)) (𝓝 (W2 Ric i j)):=by
  have D:=true_inverse_density_jet Ric i j
  rw [hasDerivAt_iff_tendsto_slope_zero] at D
  have T:=D.mono_left (show 𝓝[>] (0:ℝ)≤𝓝[{0}ᶜ] 0 from nhdsWithin_mono _ (by intro t ht;exact ne_of_gt ht))
  simpa [inverseDensity,slope,div_eq_mul_inv,mul_comm] using T
#print axioms actual_Einstein_second
#print axioms true_inverse_density_jet
#print axioms actual_density_limit
end AdS5CFT4.Gauge.MarginalFG
