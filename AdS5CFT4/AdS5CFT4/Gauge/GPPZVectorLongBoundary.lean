import AdS5CFT4.Gauge.GPPZVectorLongMode
import AdS5CFT4.Moduli.RGGPPZTensorNormLimit
/-! Actual temporal longitudinal Proca equation follows from the real
radial equation plus the contracted divergence constraint, not an
extra postulate. Selected lowest branch has vanishing canonical
boundary vector source and bounded regular IR profile. -/
noncomputable section
namespace AdS5CFT4.Gauge.GPPZVector
open Real Filter Set AdS5CFT4.Moduli.RGWall.GPPZ
open scoped Topology

theorem low_actual_temporal_row {L u:ℝ}(lp:0<L)(up:0<u):
    deriv (fun r=>exp (2*warp L r)*(deriv (lowb L) r+lowω L*lowc L r)) u-
      Bmass L u*lowb L u=0:=by
  have W:lowω L≠0:=(low_omega lp).1.ne'
  have N: (fun r=>exp (2*warp L r)*(deriv (lowb L) r+lowω L*lowc L r))
      =ᶠ[𝓝 u](fun r=>lowC L r/lowω L):=(eventually_gt_nhds up).mono fun r rp=>by
        obtain ⟨C,H,R⟩:=actual_low_reconstruction lp rp
        unfold radialRow at R
        field_simp [W,lp.ne'] at C ⊢
        nlinarith only [C,R]
  rw [N.deriv_eq]
  change deriv (fun r=>gap L r/lowω L) u-Bmass L u*lowb L u=0
  rw [((gap_jet L u).div_const _).deriv]
  have H:deriv (lowC L) u=2*Z L u^2/L:=(gap_jet L u).deriv
  have C:conservedRow L u (lowω L) (lowb L u) (2*Z L u^2/L)=0:=by
    rw [←H];exact (actual_low_reconstruction lp up).2.1
  unfold conservedRow at C
  field_simp [W,lp.ne'] at C ⊢
  nlinarith only [C]

theorem low_actual_UV {L:ℝ}(lp:0<L):
    Tendsto (lowb L) atTop (𝓝 0) ∧ Tendsto (lowc L) atTop (𝓝 0) ∧
    Tendsto (fun u=>lowb L u/Z L u^2) atTop (𝓝 (L/(2*lowω L))) :=by
  have W:lowω L≠0:=(low_omega lp).1.ne'
  have Zh:=z_UV lp
  have V:=Tensor.gap_UV lp
  refine ⟨?_,?_,?_⟩
  · change Tendsto (fun u=>L/(2*lowω L)*gap L u*Z L u^2) atTop (𝓝 0)
    simpa using (V.const_mul (L/(2*lowω L))).mul (Zh.pow 2)
  · change Tendsto (fun u=>L^2/4*gap L u*Z L u^2) atTop (𝓝 0)
    simpa using (V.const_mul (L^2/4)).mul (Zh.pow 2)
  · have P: (fun u=>lowb L u/Z L u^2)=(fun u=>L/(2*lowω L)*gap L u):=by
      funext u;unfold lowb;field_simp [(z_pos L u).ne'] <;>ring
    rw [P]
    simpa using V.const_mul (L/(2*lowω L))

theorem low_actual_IR {L:ℝ}(lp:0<L):
    Tendsto (lowb L) (𝓝[>] (0:ℝ)) (𝓝 0) ∧ Tendsto (lowc L) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have Zc:Continuous (Z L):=by unfold Z;fun_prop
  have T:=Zc.continuousAt.tendsto.mono_left (@nhdsWithin_le_nhds ℝ _ (0:ℝ) (Ioi 0))
  -- explicitly avoid confusing the scalar function with the continuity witness
  have T':Tendsto (AdS5CFT4.Moduli.RGWall.GPPZ.Z L) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    simpa [AdS5CFT4.Moduli.RGWall.GPPZ.Z] using T
  have V:=Tensor.gap_IR L
  constructor
  · change Tendsto (fun u=>L/(2*lowω L)*gap L u*AdS5CFT4.Moduli.RGWall.GPPZ.Z L u^2) (𝓝[>] (0:ℝ)) (𝓝 0)
    simpa using (V.const_mul (L/(2*lowω L))).mul (T'.pow 2)
  · change Tendsto (fun u=>L^2/4*gap L u*AdS5CFT4.Moduli.RGWall.GPPZ.Z L u^2) (𝓝[>] (0:ℝ)) (𝓝 0)
    simpa using (V.const_mul (L^2/4)).mul (T'.pow 2)
#print axioms low_actual_temporal_row
#print axioms low_actual_UV
#print axioms low_actual_IR
end AdS5CFT4.Gauge.GPPZVector
