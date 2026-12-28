import AdS5CFT4.SUSY.MarginalShortResidueSeries
/-! True high-seed parameter continuity across the same
regular complex disk, with the separate positive majorant. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Complex Filter Set Blocks
open scoped Topology
theorem actual_highGauss_limit{h0:ℝ}(hh:0<h0)(s:ℝ){z:ℂ}(hz:‖z‖<1):
 Tendsto (fun g:ℝ=>(gauss (h0+g+s:ℝ) (h0+g+s:ℝ) (2*((h0+g:ℝ):ℂ))).sum z)
    rightZero (𝓝 ((gauss (h0+s:ℝ) (h0+s:ℝ) (2*(h0:ℂ))).sum z)):=by
 have S:=actual_mixedGauss_real_summable hh (|s|+1) (norm_nonneg z) hz
 have C (n:ℕ):Tendsto (fun g:ℝ=>(coeff (h0+g) s n:ℂ)*z^n) rightZero
     (𝓝 ((coeff h0 s n:ℝ)*z^n)):=by
   have V:Tendsto (fun t:ℝ=>h0+t) rightZero (𝓝 h0):=by
      have C:ContinuousAt (fun t:ℝ=>h0+t) 0:=continuousAt_const.add continuousAt_id
      simpa only [add_zero] using C.tendsto.mono_left nhdsWithin_le_nhds
   have M:Tendsto (fun t:ℝ=>coeff (h0+t) s n) rightZero (𝓝 (coeff h0 s n)):=
      (mixedCoeff_contAt hh s n).tendsto.comp V
   have J:Tendsto (fun t:ℝ=>(coeff (h0+t) s n:ℂ)) rightZero (𝓝 (coeff h0 s n:ℂ)):=
      Complex.continuous_ofReal.continuousAt.tendsto.comp M
   exact J.mul_const _
 have H:=tendsto_tsum_of_dominated_convergence S C (by
   filter_upwards [wall_interval_eventually] with g hg n
   have P:0<h0+g:=by linarith [hg.1]
   rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (coeff_nonneg P s n),norm_pow]
   exact mul_le_mul_of_nonneg_right (highCoeff_major hh hg.1.le hg.2 s n) (pow_nonneg (norm_nonneg z) n))
 rw [(actual_mixedGauss_sum hh s hz).tsum_eq] at H
 apply H.congr'
 filter_upwards [wall_interval_eventually] with g hg
 exact (actual_mixedGauss_sum (show 0<h0+g by linarith [hg.1]) s hz).tsum_eq

#print axioms actual_highGauss_limit
end AdS5CFT4.SUSY.MarginalSpin
