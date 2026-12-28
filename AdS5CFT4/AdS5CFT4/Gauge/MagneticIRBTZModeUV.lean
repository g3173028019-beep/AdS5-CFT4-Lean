import AdS5CFT4.Gauge.MagneticIRBTZModeSource

/-! The actual massive normalizable branch, independent of assuming an
asymptotic hypergeometric branch. Both components have the decaying
r^(−ν) power bound, and the gauge-invariant radial profile has leading
coefficient one. This excludes the divergent source branch in the
selected IR boundary condition. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticIR.Wave
open Real Filter Set MeasureTheory
open scoped Topology

theorem profile_ratio {H nu:ℝ} (hH:0<H) :
    Tendsto (fun r:ℝ=>r^nu*profile H nu r) atTop (𝓝 1) := by
  have h:Tendsto (fun r:ℝ=>H/r) atTop (𝓝 0):=by
    have a:= (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul H
    simpa [div_eq_mul_inv] using a
  have H1:Tendsto (fun r:ℝ=>1+H/r) atTop (𝓝 1):=by simpa using h.const_add 1
  have c:ContinuousAt (fun t:ℝ=>t⁻¹) 1:=continuousAt_inv₀ one_ne_zero
  have h2:Tendsto (fun r:ℝ=>r/(r+H)) atTop (𝓝 1):=by
    have E:=c.tendsto.comp H1
    apply (show Tendsto (fun r:ℝ=>(1+H/r)⁻¹) atTop (𝓝 1) by simpa [Function.comp_def] using E).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    field_simp [hr.ne',show r+H≠0 by positivity]
  have cc:ContinuousAt (fun t:ℝ=>t^nu) 1:=continuousAt_id.rpow_const (Or.inl one_ne_zero)
  have D:=cc.tendsto.comp h2
  rw [one_rpow] at D
  apply D.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have hp:0<r+H:=by positivity
  change (r/(r+H))^nu=r^nu*profile H nu r
  unfold profile
  rw [div_rpow hr.le hp.le,rpow_neg hp.le]
  ring

theorem A_normalizable_bound {ell H nu R:ℝ} (he:0<ell) (hH:0<H) (hn:0<nu) (hR:0<R) :
    |A ell H nu R|≤ell/nu*R^(-nu) := by
  have J:=af_integrable he hH hn hR
  have K:IntegrableOn (fun t:ℝ=>ell*t^(-nu-1)) (Ioi R):=
    (integrableOn_Ioi_rpow_of_lt (a:=-nu-1) (by linarith) hR).const_mul ell
  have E:∀ᵐ t ∂volume.restrict (Ioi R),af ell H nu t≤ell*t^(-nu-1):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp:=hR.trans ht
    calc
      af ell H nu t ≤ ell/t*t^(-nu):=by
        unfold af profile
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hp (by linarith) (neg_nonpos.mpr hn.le)) (by positivity)
      _ = ell*t^(-nu-1):=by rw [show -nu-1=-nu+(-1) by ring,rpow_add hp,rpow_neg_one];ring
  have F:0≤∫ t in Ioi R,af ell H nu t:=by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp:=hR.trans ht
    unfold af profile
    positivity
  have H0:=integral_mono_ae J K E
  rw [A,abs_neg,abs_of_nonneg F]
  refine H0.trans_eq ?_
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -nu-1< -1) hR]
  rw [show -nu-1+1=-nu by ring]
  ring

theorem C_normalizable_bound {H nu mu R:ℝ} (hH:0<H) (hn:0<nu) (hR:0<R) (hm:mu≠0) :
    |C H nu mu R|≤1/|mu| * R^(-nu) := by
  have P:0≤profile H nu R:=rpow_nonneg (by positivity) _
  unfold C
  rw [abs_div,abs_neg,abs_of_nonneg P]
  have C0:=rpow_le_rpow_of_nonpos hR (by linarith : R≤R+H) (neg_nonpos.mpr hn.le)
  exact (div_le_div_of_nonneg_right C0 (abs_nonneg mu)).trans_eq (by ring)

#print axioms profile_ratio
#print axioms A_normalizable_bound
#print axioms C_normalizable_bound
end AdS5CFT4.Gauge.MagneticIR.Wave
