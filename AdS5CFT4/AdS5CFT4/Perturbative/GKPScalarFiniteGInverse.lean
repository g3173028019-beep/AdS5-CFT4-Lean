import AdS5CFT4.Perturbative.GKPScalarFiniteGWeak
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform weak-but-finite coupling physical momentum-inverse chart.
Not a strong-coupling monotonicity assertion: the true full integral
derivative is bounded using the measured locally uniform vacuum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def holeSlopeCap:ℝ:=vacuumLocalCap 0*(∫t in Ioi (0:ℝ),holeWeight t)

theorem actual_hole_slope_bound:
    ∀ᶠ g in 𝓝 (0:ℝ),∀u:ℝ,
      |∫t in Ioi (0:ℝ),holePder g u t|≤holeSlopeCap:=by
  filter_upwards [actual_vacuum_locally_bounded 0] with g G u
  have E:∀ᵐ t:ℝ ∂volume.restrict (Ioi (0:ℝ)),
      ‖holePder g u t‖≤vacuumLocalCap 0*holeWeight t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    unfold holePder
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (holeWeight_nonneg T)]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (holeWeight_nonneg T)) (abs_cos_le_one _)).trans
      (mul_le_mul_of_nonneg_right (G t) (holeWeight_nonneg T))
  have J:=norm_integral_le_of_norm_le (holeWeight_L1.const_mul (vacuumLocalCap 0)) E
  simpa only [Real.norm_eq_abs,integral_const_mul,holeSlopeCap] using J

theorem actual_hole_momentum_chart:
    ∀ᶠ g in 𝓝 (0:ℝ),∀u:ℝ,1<deriv (holeMomentum g) u:=by
  have T:Tendsto (fun g:ℝ=>8*g^2*holeSlopeCap) (𝓝 0) (𝓝 0):=by
    have L:Continuous (fun g:ℝ=>8*g^2*holeSlopeCap):=by fun_prop
    simpa only [zero_pow (by decide:2≠0),mul_zero,zero_mul] using L.continuousAt (x:=(0:ℝ)).tendsto
  have A:∀ᶠ g in 𝓝 (0:ℝ),8*g^2*holeSlopeCap<1:=T (Iio_mem_nhds zero_lt_one)
  filter_upwards [actual_hole_slope_bound,A] with g B H u
  have V:=mul_le_mul_of_nonneg_left ((le_abs_self _).trans (B u)) (show 0≤8*g^2 by positivity)
  rw [(actual_GKP_momentum_derivative g u).deriv]
  linarith

theorem actual_hole_momentum_zero(g:ℝ):holeMomentum g 0=0:=by
  unfold holeMomentum holePcorrection
  simp

theorem actual_hole_momentum_bijection:
    ∀ᶠ g in 𝓝 (0:ℝ),Function.Bijective (holeMomentum g):=by
  filter_upwards [actual_hole_momentum_chart] with g G
  have D:StrictMono (holeMomentum g):=strictMono_of_deriv_pos (fun u=>zero_lt_one.trans (G u))
  have E:StrictMono (fun u=>holeMomentum g u-u):=by
    apply strictMono_of_deriv_pos
    intro u
    have H:= (actual_GKP_momentum_derivative g u).sub (hasDerivAt_id u)
    rw [←(actual_GKP_momentum_derivative g u).deriv] at H
    change 0<deriv (holeMomentum g-id) u
    rw [H.deriv];linarith [G u]
  have C:Continuous (holeMomentum g):=continuous_iff_continuousAt.mpr (fun u=>(actual_GKP_momentum_derivative g u).continuousAt)
  refine ⟨D.injective,?_⟩
  intro k
  let R:=|k|+1
  have R0:0<R:=by dsimp [R];positivity
  have M:holeMomentum g (-R)< -R:=by
    have T:holeMomentum g (-R)- -R<holeMomentum g 0-0:=E (neg_neg_of_pos R0)
    rw [actual_hole_momentum_zero] at T
    linarith
  have N:R<holeMomentum g R:=by
    have T:holeMomentum g 0-0<holeMomentum g R-R:=E R0
    rw [actual_hole_momentum_zero,sub_zero] at T
    linarith
  have P:k∈Icc (holeMomentum g (-R)) (holeMomentum g R):=by
    have A:=abs_le.mp (show |k|≤R by dsimp [R];linarith)
    exact ⟨by linarith [A.1,M],by linarith [A.2,N]⟩
  obtain ⟨u,_,V⟩:=intermediate_value_Icc (by linarith: -R≤R) C.continuousOn P
  exact ⟨u,V⟩

#print axioms actual_hole_momentum_bijection
end AdS5CFT4.Perturbative.BES.Cusp
