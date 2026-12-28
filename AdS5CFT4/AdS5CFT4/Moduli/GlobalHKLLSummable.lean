import AdS5CFT4.Moduli.GlobalHKLLSupport
/-! Absolute boundary-weighted packet extension of the true finite
center reconstruction. It is a precise selected linear function
class, not a statement about arbitrary operator distributions,
full interacting Hilbert spaces or quantum bulk microcausality. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG.HKLL
open Real Filter Set Finset MeasureTheory
open scoped BigOperators Interval Topology

def packetBound(A B:ℕ→ℝ)(n:ℕ):ℝ:=|boundaryAmp n| *(|A n|+|B n|)
def infiniteBoundary(A B:ℕ→ℝ)(t:ℝ):ℝ:=∑'n, boundaryTrace n (A n) (B n) t
def infiniteCenter(A B:ℕ→ℝ)(t:ℝ):ℝ:=∑'n,centerTrace n (A n) (B n) t

theorem amplitude_abs(n:ℕ):1≤|boundaryAmp n|:=by
  have nn:0≤(n:ℝ):=by positivity
  rw [true_boundary_amplitude,abs_div,abs_mul,abs_pow]
  norm_num
  rw [abs_of_nonneg (by positivity : 0≤(n:ℝ)+2)]
  linarith

theorem timeMode_bound(n:ℕ)(a b t:ℝ):
    |timeMode n a b t|≤|a|+|b|:=by
  unfold timeMode
  exact (abs_add_le _ _).trans (by
    rw [abs_mul,abs_mul]
    exact add_le_add
      (by simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg a))
      (by simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg b)))

theorem boundary_packet_bound(A B:ℕ→ℝ)(n:ℕ)(t:ℝ):
    ‖boundaryTrace n (A n) (B n) t‖≤packetBound A B n:=by
  unfold boundaryTrace packetBound
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (timeMode_bound n _ _ t) (abs_nonneg _)

theorem center_packet_bound(A B:ℕ→ℝ)(n:ℕ)(t:ℝ):
    ‖centerTrace n (A n) (B n) t‖≤packetBound A B n:=by
  unfold centerTrace bulkMode packetBound
  rw [center_mode_value,one_mul,Real.norm_eq_abs]
  exact (timeMode_bound n _ _ t).trans (by
    simpa using mul_le_mul_of_nonneg_right (amplitude_abs n) (show 0≤|A n|+|B n| by positivity))

theorem boundary_summable {A B:ℕ→ℝ}(S:Summable (packetBound A B))(t:ℝ):
    Summable (fun n=>boundaryTrace n (A n) (B n) t):=
  S.of_norm_bounded (fun n=>boundary_packet_bound A B n t)

theorem center_summable {A B:ℕ→ℝ}(S:Summable (packetBound A B))(t:ℝ):
    Summable (fun n=>centerTrace n (A n) (B n) t):=
  S.of_norm_bounded (fun n=>center_packet_bound A B n t)

theorem uniform_boundary_packet {A B:ℕ→ℝ}(S:Summable (packetBound A B))(s:Finset ℕ)(t:ℝ):
    ‖finiteBoundary A B s t‖≤∑'n,packetBound A B n:=by
  unfold finiteBoundary
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun i _=>boundary_packet_bound A B i t)).trans
    (S.sum_le_tsum s (fun i _=>by unfold packetBound;positivity)))

theorem actual_infinite_HKLL {A B:ℕ→ℝ}(S:Summable (packetBound A B))(t:ℝ):
    smear (infiniteBoundary A B) t=infiniteCenter A B t:=by
  let bound:=∑'n,packetBound A B n
  have I:Integrable (fun u=>log (cos u)) ((MeasureTheory.MeasureSpace.volume : Measure ℝ).restrict (Ioc lo hi)):=by
    have H:IntervalIntegrable (fun u=>log (cos u)) (MeasureTheory.MeasureSpace.volume : Measure ℝ) lo hi:=intervalIntegrable_log_cos
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by unfold lo hi;linarith [Real.pi_pos])).mp H
  have C (N:ℕ):Continuous (fun u=>finiteBoundary A B (range N) (t+u)):=by
    unfold finiteBoundary boundaryTrace timeMode
    fun_prop
  have L:=tendsto_integral_of_dominated_convergence (μ:=(MeasureTheory.MeasureSpace.volume : Measure ℝ).restrict (Ioc lo hi))
    (F:=fun N:ℕ=>fun u=>log (cos u)*finiteBoundary A B (range N) (t+u))
    (f:=fun u=>log (cos u)*infiniteBoundary A B (t+u))
    (fun u=>‖log (cos u)‖*bound)
    (fun N=>I.aestronglyMeasurable.mul (C N).aestronglyMeasurable)
    (I.norm.mul_const bound)
    (fun N=>Eventually.of_forall (fun u=>by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (uniform_boundary_packet S (range N) (t+u)) (norm_nonneg _)))
    (Eventually.of_forall (fun u=>by
      have D: Tendsto (fun N=>finiteBoundary A B (range N) (t+u)) atTop
        (𝓝 (infiniteBoundary A B (t+u))):=(boundary_summable S (t+u)).hasSum.tendsto_sum_nat
      exact D.const_mul _))
  have le:lo≤hi:=by unfold lo hi;linarith [Real.pi_pos]
  have T:=L.const_mul (-4/Real.pi)
  have E:Tendsto (fun N=>smear (finiteBoundary A B (range N)) t) atTop
      (𝓝 (smear (infiniteBoundary A B) t)):=by
    simpa only [smear,intervalIntegral.integral_of_le le] using T
  have F:Tendsto (fun N=>finiteCenter A B (range N) t) atTop (𝓝 (infiniteCenter A B t)):=
    (center_summable S t).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique E (F.congr' (Eventually.of_forall (fun N=>(actual_finite_HKLL A B (range N) t).symm)))

#print axioms boundary_packet_bound
#print axioms uniform_boundary_packet
#print axioms actual_infinite_HKLL
end AdS5CFT4.Moduli.GlobalKG.HKLL
