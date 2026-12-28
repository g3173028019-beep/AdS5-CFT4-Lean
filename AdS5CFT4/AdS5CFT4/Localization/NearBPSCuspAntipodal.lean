import AdS5CFT4.Localization.NearBPSCuspWeakLimit
import AdS5CFT4.Localization.NearBPSCuspPlanarLimit
/-! True ordered limits of the already measured finite-angle BPS
variation. The antipodal endpoint is approached from interior
angles; this is not a claim about the exact non-BPS φ=π cusp.
The effective coupling κλ, not λ alone, controls the double scaling. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.NearBPSCusp
lemma factor_zero_pi:factor π=0:=by unfold factor;field_simp [pi_ne_zero] <;> ring
lemma effective_antipodal {lam:ℝ}(L:0<lam):
    Tendsto (fun φ↦effective lam φ) (𝓝[<] π) (𝓝[>] 0):=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have C:Continuous (effective lam):=by unfold effective factor;fun_prop
    have T:=C.continuousAt (x:=π) |>.tendsto
    rw [show effective lam π=0 by unfold effective;rw [factor_zero_pi,mul_zero]] at T
    exact T.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds pi_pos).filter_mono nhdsWithin_le_nhds] with φ P Q
    have A:|φ|<π:=by rw [abs_of_pos Q];exact P
    exact mul_pos L (factor_pos A)
/-- Fixed finite λ and rank. The near-BPS coefficient stays finite
at the interior approach to the antipodal angle. -/
theorem fixed_antipodal(N:ℕ)(N0:0<N){lam:ℝ}(L:0<lam):
    Tendsto (H N lam) (𝓝[<] π) (𝓝 ((1-1/(N:ℝ)^2)*lam/(8*π))):=by
  have A:=((weak_responseSU N0).comp (effective_antipodal L))
  have B:Tendsto (fun φ:ℝ↦2*φ*lam) (𝓝[<] π) (𝓝 (2*π*lam)):=
    ((continuous_const.mul continuous_id).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have J:=B.mul A
  rw [show 2*π*lam*((1-1/(N:ℝ)^2)/(16*π^2))=(1-1/(N:ℝ)^2)*lam/(8*π) by
    field_simp [pi_ne_zero];ring] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin,(lt_mem_nhds pi_pos).filter_mono nhdsWithin_le_nhds] with φ P Q
  have A:|φ|<π:=by rw [abs_of_pos Q];exact P
  change (2*φ*lam)*(circleResponse (circleSU N) (effective lam φ)/(effective lam φ))=H N lam φ
  unfold H effective
  field_simp [L.ne',(factor_pos A).ne']
  <;>ring
def layerAngle(lam L:ℝ):ℝ:=π*sqrt (1-L/lam)
lemma layer_factor{lam L:ℝ}(A:0<lam)(B:L≤lam):
    factor (layerAngle lam L)=L/lam:=by
  have C:0≤1-L/lam:=sub_nonneg.2 ((div_le_one A).2 B)
  unfold factor layerAngle
  rw [mul_pow,sq_sqrt C]
  field_simp [pi_ne_zero]
  ring
lemma angle_limit(L:ℝ):Tendsto (fun lam↦layerAngle lam L) atTop (𝓝 π):=by
  have Z:Tendsto (fun lam:ℝ↦L/lam) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have U:=((tendsto_const_nhds (x:=(1:ℝ))).sub Z).sqrt.const_mul π
  simpa [layerAngle] using U
lemma layer_positive{lam L:ℝ}(L0:0<L)(A:L<lam):
    |layerAngle lam L|<π:=by
  have l:0<lam:=L0.trans A
  have J:0<1-L/lam:=sub_pos.2 ((div_lt_one l).2 A)
  have K:1-L/lam<1:=by linarith [div_pos L0 l]
  unfold layerAngle
  rw [abs_of_pos (mul_pos pi_pos (sqrt_pos.2 J))]
  have R:sqrt (1-L/lam)<1:=by
    have R0:=sqrt_nonneg (1-L/lam)
    nlinarith [sq_sqrt J.le]
  simpa using mul_lt_mul_of_pos_left R pi_pos
/-- Exact scaling from actual finite-angle response at fixed effective
coupling Λ>0, including the full finite-rank derivative. -/
theorem layer_finiteN(N:ℕ){L:ℝ}(L0:0<L):
    Tendsto (fun lam:ℝ↦H N lam (layerAngle lam L)/lam) atTop
      (𝓝 (2*π/L*circleResponse (circleSU N) L)):=by
  have J:=((angle_limit L).const_mul 2).div_const L |>.mul_const (circleResponse (circleSU N) L)
  apply J.congr'
  filter_upwards [eventually_gt_atTop L] with lam A
  have P:=L0.trans A
  change 2*layerAngle lam L/L*circleResponse (circleSU N) L=H N lam (layerAngle lam L)/lam
  unfold H effective
  rw [layer_factor P A.le,show lam*(L/lam)=L by field_simp [P.ne']]
  field_simp [P.ne',L0.ne']
  <;>ring
/-- The like ordered scaling of the true planar response, which retains
finite Λ rather than substituting its large-Λ strong asymptotic. -/
theorem layer_planar{L:ℝ}(L0:0<L):
    Tendsto (fun lam:ℝ↦planarH lam (layerAngle lam L)/lam) atTop
      (𝓝 (2*π/L*circleResponse (fun s↦besselRatio (s/4)) L)):=by
  have J:=((angle_limit L).const_mul 2).div_const L |>.mul_const (circleResponse (fun s↦besselRatio (s/4)) L)
  apply J.congr'
  filter_upwards [eventually_gt_atTop L] with lam A
  have P:=L0.trans A
  change 2*layerAngle lam L/L*circleResponse (fun s↦besselRatio (s/4)) L=planarH lam (layerAngle lam L)/lam
  unfold planarH effective
  rw [layer_factor P A.le,show lam*(L/lam)=L by field_simp [P.ne']]
  field_simp [P.ne',L0.ne']
  <;>ring
#print axioms fixed_antipodal
#print axioms layer_finiteN
#print axioms layer_planar
end AdS5CFT4.Localization.NearBPSCusp
