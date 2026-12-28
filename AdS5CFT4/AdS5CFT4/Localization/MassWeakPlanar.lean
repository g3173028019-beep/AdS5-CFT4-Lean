import AdS5CFT4.Localization.MassWeakAbsolute
import AdS5CFT4.Localization.JointHermiteMassPlanar
/-! # Actual convergent all-order planar integrated response
The true planar gap measure has compact support |z|≤4. The bound
4|u|<1 therefore permits the weak kernel power series under the
genuine two-semicircle measure, with an actual summable L1 norm.
This is an ordered N→∞ planar statement, not finite-N convergence
of the Gaussian weak series with its unbounded support.
-/
noncomputable section
open Real Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.MassWeakSeries
open MassKernel MassLaplacianKernel

def gapMoment(k:ℕ):ℝ:=PlanarGap.average (fun z↦z^(2*(k+1)))
def planarCoeff(k:ℕ)(u:ℝ):ℝ:=(-1)^k*A k*u^(2*(k+1))*MassKernel.moment (2*k+3)*gapMoment k

theorem planar_each_int(k:ℕ)(u:ℝ):
    Integrable (fun a:ℝ×ℝ↦seriesTerm k (u*(a.1-a.2))) PlanarGap.plane:=by
  have P:=PlanarGap.gap_power_int (2*(k+1))
  have D:=P.const_mul ((-1)^k*A k*u^(2*(k+1))*MassKernel.moment (2*k+3))
  apply D.congr;filter_upwards with a
  unfold seriesTerm;rw [mul_pow];ring
theorem planar_each(k:ℕ)(u:ℝ):
    (∫a:ℝ×ℝ,seriesTerm k (u*(a.1-a.2)) ∂PlanarGap.plane)=planarCoeff k u:=by
  unfold planarCoeff gapMoment PlanarGap.average
  calc
    _=∫a:ℝ×ℝ,((-1)^k*A k*u^(2*(k+1))*MassKernel.moment (2*k+3))*(a.1-a.2)^(2*(k+1)) ∂PlanarGap.plane:=by
      apply integral_congr_ae;filter_upwards with a;unfold seriesTerm;rw [mul_pow];ring
    _=_:=by rw [integral_const_mul]

theorem actual_planar_series(u:ℝ)(U:4*|u|<1):
    PlanarGap.average (fun z↦J (u*z))=∑'k,planarCoeff k u:=by
  let R:=4*|u|
  have R0:0 ≤ R:=by unfold R;positivity
  have R1:R<1:=U
  have B:∀ᵐa:ℝ×ℝ ∂PlanarGap.plane,|u*(a.1-a.2)|≤R:=by
    filter_upwards [PlanarGap.gap_support] with a h
    rw [abs_mul];unfold R; nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg u)]
  have MA(k:ℕ): (∫a:ℝ×ℝ,‖seriesTerm k (u*(a.1-a.2))‖ ∂PlanarGap.plane)≤
      (A k*R^2*(R^2)^k)*MassKernel.moment 3:=by
    calc
      _≤∫_a:ℝ×ℝ,(A k*R^2*(R^2)^k)*MassKernel.moment 3 ∂PlanarGap.plane:=by
        apply integral_mono_ae (planar_each_int k u).norm (integrable_const _)
        filter_upwards [B] with a b
        rw [Real.norm_eq_abs];exact series_abs_bound k b
      _=_:=by simp
  have H:Summable (fun k↦∫a:ℝ×ℝ,‖seriesTerm k (u*(a.1-a.2))‖ ∂PlanarGap.plane):=
    ((k_majorant R0 R1).mul_right (MassKernel.moment 3)).of_nonneg_of_le
      (fun k↦integral_nonneg (fun _↦norm_nonneg _)) MA
  unfold PlanarGap.average
  calc
    _=∫a:ℝ×ℝ,∑'k,seriesTerm k (u*(a.1-a.2)) ∂PlanarGap.plane:=by
      apply integral_congr_ae;filter_upwards [B] with a b
      exact (actual_series (b.trans_lt R1)).tsum_eq.symm
    _=∑'k,∫a:ℝ×ℝ,seriesTerm k (u*(a.1-a.2)) ∂PlanarGap.plane:=by
      exact (integral_tsum_of_summable_integral_norm (fun k↦planar_each_int k u) H).symm
    _=_:=by simp_rw [planar_each]
#print axioms actual_planar_series
end AdS5CFT4.Localization.MassWeakSeries
