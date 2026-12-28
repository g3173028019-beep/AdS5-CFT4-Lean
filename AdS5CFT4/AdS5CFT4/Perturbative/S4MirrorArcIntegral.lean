import AdS5CFT4.Perturbative.S4MirrorArcBounds
import Mathlib.MeasureTheory.Integral.CircleIntegral
/-! # Actual upper semicircle remainder tends to zero.
The curve is Mathlib's circleMap with independently checked derivative.
All denominator factors are nonzero at sufficiently large radius by
the literal Q4 bounds. The genuine complex arc integral is bounded by
O(r⁻¹⁵) and vanishes. No dynamical-residue sum or residue theorem is
inserted as an axiom. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Real Complex Filter MeasureTheory
open scoped Topology

def arc(Q r:ℝ):ℂ:=∫θ in 0..π,rationalKernel Q (circleMap 0 r θ)*(circleMap 0 r θ*I)
theorem actual_arc_jet(r θ:ℝ):HasDerivAt (circleMap 0 r) (circleMap 0 r θ*I) θ:=hasDerivAt_circleMap 0 r θ

theorem large_D_ne {Q:ℝ}(H:1≤Q){q:ℂ}(L:2*(Q+3)≤‖q‖):D Q q≠0:=by
  have P:0<‖q‖:=by linarith
  exact norm_pos_iff.mp ((show 0<(‖q‖/2)^2 by positivity).trans_le (D_lower (by linarith) (by linarith)))
theorem large_R_ne {Q:ℝ}(H:1≤Q){q:ℂ}(L:2*(Q+3)≤‖q‖):R Q q≠0:=by
  have P:0<‖q‖:=by linarith
  exact norm_pos_iff.mp ((show 0<(‖q‖/4)^16 by positivity).trans_le (R_lower H L))

theorem arc_norm {Q r:ℝ}(H:1≤Q)(L:2*(Q+3)≤r)(θ:ℝ):‖circleMap 0 r θ‖=r:=by
  rw [norm_circleMap_zero,abs_of_pos (by linarith)]

theorem arc_continuous {Q r:ℝ}(H:1≤Q)(L:2*(Q+3)≤r):
    Continuous (fun θ:ℝ=>rationalKernel Q (circleMap 0 r θ)*(circleMap 0 r θ*I)):=by
  have A:Continuous (fun θ:ℝ=>(16:ℂ)*(Q:ℂ)^2*numFactor Q (circleMap 0 r θ)^2):=by unfold numFactor D A;fun_prop
  have B:Continuous (fun θ:ℝ=>D Q (circleMap 0 r θ)^4):=by unfold D;fun_prop
  have C:Continuous (fun θ:ℝ=>R Q (circleMap 0 r θ)):=by unfold R P;fun_prop
  have N(θ:ℝ):2*(Q+3)≤‖circleMap 0 r θ‖:=by rwa [arc_norm H L]
  have G:Continuous (fun θ:ℝ=>rationalKernel Q (circleMap 0 r θ)):=
    A.div (B.mul C) (fun θ=>mul_ne_zero (pow_ne_zero 4 (large_D_ne H (N θ))) (large_R_ne H (N θ)))
  exact G.mul ((continuous_circleMap 0 r).mul continuous_const)

theorem arc_point_bound {Q r:ℝ}(H:1≤Q)(L:2*(Q+3)≤r)(θ:ℝ):
    ‖rationalKernel Q (circleMap 0 r θ)*(circleMap 0 r θ*I)‖≤(2:ℝ)^50*Q^2/r^15:=by
  have Rpos:0<r:=by linarith
  have N:=arc_norm H L θ
  have B:=rational_large_bound H (q:=circleMap 0 r θ) (by rwa [N])
  rw [N] at B
  rw [norm_mul,norm_mul,N,norm_I,mul_one]
  calc
    _≤((2:ℝ)^50*Q^2/r^16)*r:=mul_le_mul_of_nonneg_right B Rpos.le
    _=_:=by field_simp [Rpos.ne'] <;>ring

theorem arc_bound {Q r:ℝ}(H:1≤Q)(L:2*(Q+3)≤r):
    ‖arc Q r‖≤π*(2:ℝ)^50*Q^2/r^15:=by
  have J:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=π) (C:=(2:ℝ)^50*Q^2/r^15)
    (f:=fun θ=>rationalKernel Q (circleMap 0 r θ)*(circleMap 0 r θ*I))
    (fun θ _=>arc_point_bound H L θ)
  unfold arc
  rw [sub_zero,abs_of_nonneg Real.pi_pos.le] at J
  convert J using 1 <;>ring

theorem arc_limit {Q:ℝ}(H:1≤Q):Tendsto (arc Q) atTop (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have B:Tendsto (fun r:ℝ=>π*(2:ℝ)^50*Q^2/r^15) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,←inv_pow] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 15 |>.const_mul (π*(2:ℝ)^50*Q^2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds B
    (Eventually.of_forall (fun _=>norm_nonneg _))
    ((eventually_ge_atTop (2*(Q+3))).mono (fun r h=>arc_bound H h))

/-- The exceptional filled Q=1 kernel equals the generic rational
expression on every sufficiently large arc by exact factor cancellation. -/
theorem one_large_eq {q:ℂ}(L:8≤‖q‖):rationalKernel 1 q=oneKernel q:=by
  have R0:0<‖q‖:=by linarith
  have A0:‖q‖/4>0:=by positivity
  have B:(‖q‖/4)^4≤‖P (q/2)‖:=by
    simpa only [add_zero] using shifted_P_lower (q:=q) (w:=0) (by rw [norm_zero];linarith)
  have C:(‖q‖/4)^4≤‖P (q/2+I)‖:=by
    rw [←show (q+2*I)/2=q/2+I by ring]
    apply shifted_P_lower
    rw [norm_mul,norm_I,mul_one]
    norm_num
    linarith
  have D:(‖q‖/4)^4≤‖P (q/2-I)‖:=by
    rw [←show (q+(-2)*I)/2=q/2-I by ring]
    apply shifted_P_lower
    rw [norm_mul,norm_I,mul_one]
    norm_num
    linarith
  exact one_cancel (large_D_ne (by norm_num:1≤(1:ℝ)) (by linarith))
    (norm_pos_iff.mp ((pow_pos A0 4).trans_le B))
    (norm_pos_iff.mp ((pow_pos A0 4).trans_le C))
    (norm_pos_iff.mp ((pow_pos A0 4).trans_le D))

theorem one_arc_eq {r:ℝ}(H:8≤r):
    arc 1 r=∫θ in 0..π,oneKernel (circleMap 0 r θ)*(circleMap 0 r θ*I):=by
  unfold arc
  apply intervalIntegral.integral_congr
  intro θ _
  change rationalKernel (1:ℂ) (circleMap 0 r θ)*(circleMap 0 r θ*I)=oneKernel (circleMap 0 r θ)*(circleMap 0 r θ*I)
  rw [one_large_eq (by rw [norm_circleMap_zero,abs_of_pos (by linarith)];exact H)]

end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.arc_limit
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.one_arc_eq
