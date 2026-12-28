import AdS5CFT4.Perturbative.MirrorLargeLengthGeometry
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Mirror
open Real Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-! Derive the local coefficient from the exact rationalized radial
difference and the true arsinh derivative, avoiding the former heavy
composite differentiation/elaboration at the cold target. -/
theorem mirror_gap_quadratic{g:ℝ}(G:0<g){Q:ℕ}(N:0<Q):
    Tendsto (fun v:ℝ=>mirrorGap g Q v/v^2) (𝓝[≠] 0) (𝓝 (gapCurvature g Q)):=by
  let q:ℝ:=Q
  let x0:=q/(4*g)
  let r:=massRadius Q
  let x:=fun v:ℝ=>r v/(4*g)
  have q0:0<q:=Nat.cast_pos.mpr N
  have r0:r 0=q:=by unfold r q massRadius;rw [zero_pow (by decide:2≠(0:ℕ)),add_zero,sqrt_sq_eq_abs,abs_of_nonneg (Nat.cast_nonneg Q)]
  have R:Continuous r:=by unfold r massRadius;fun_prop
  have RT:Tendsto r (𝓝[≠] 0) (𝓝 q):=by
    rw [←r0]
    exact (R.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have X:Tendsto x (𝓝[≠] 0) (𝓝[≠] x0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨RT.div_const _,?_⟩
    filter_upwards [self_mem_nhdsWithin] with v V
    change v≠0 at V
    change x v≠x0
    intro E
    have I:r v=q:=by
      change r v/(4*g)=q/(4*g) at E
      field_simp [G.ne'] at E
      exact E
    have K:=radius_square Q v
    change (r v)^2=q^2+v^2 at K
    rw [I] at K
    nlinarith [sq_pos_of_ne_zero V]
  have S: Tendsto (fun v=>2*((arsinh (x v)-arsinh x0)/(x v-x0))) (𝓝[≠] 0)
       (𝓝 (2*(sqrt (1+x0^2))⁻¹)):=by
    have T:=((hasDerivAt_arsinh x0).tendsto_slope.comp X).const_mul 2
    simpa only [Function.comp_def,slope_fun_def_field] using T
  have B: Tendsto (fun v=> (4*g*(r v+q))⁻¹) (𝓝[≠] 0) (𝓝 ((4*g*(q+q))⁻¹)):=by
    exact (((RT.add_const q).const_mul (4*g)).inv₀ (by positivity))
  have T:=S.mul B
  have E:sqrt (1+x0^2)=sqrt (q^2+16*g^2)/(4*g):=by
    have P:0≤sqrt (q^2+16*g^2)/(4*g):=by positivity
    apply (sq_eq_sq₀ (sqrt_nonneg _) P).mp
    rw [sq_sqrt (show 0≤1+x0^2 by positivity)]
    unfold x0
    simp only [div_pow,sq_sqrt (show 0≤q^2+16*g^2 by positivity)]
    field_simp [G.ne'] <;>ring
  have A:2*(sqrt (1+x0^2))⁻¹*(4*g*(q+q))⁻¹=gapCurvature g Q:=by
    rw [E]
    unfold gapCurvature
    change _=1/(q*sqrt (q^2+16*g^2))
    have P:0<sqrt (q^2+16*g^2):=by positivity
    field_simp [G.ne',q0.ne',P.ne'] <;>ring
  rw [A] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with v V
  change v≠0 at V
  have K:=radius_square Q v
  change (r v)^2=q^2+v^2 at K
  have C:0<r v+q:=add_pos (radius_pos N v) q0
  have D:r v-q≠0:=by
    intro J
    have U:=sub_eq_zero.mp J
    rw [U] at K
    nlinarith [sq_pos_of_ne_zero V]
  have Z:x v-x0=(r v-q)/(4*g):=by unfold x x0;ring
  have W:(r v-q)*(r v+q)=v^2:=by nlinarith only [K]
  change 2*((arsinh (x v)-arsinh x0)/(x v-x0))*(4*g*(r v+q))⁻¹=mirrorGap g Q v/v^2
  rw [Z]
  have P:mirrorGap g Q v=2*(arsinh (x v)-arsinh x0):=by
    unfold mirrorGap
    rw [mirrorEnergy_zero]
    change 2*arsinh (x v)-2*arsinh x0=_
    ring
  rw [P,←W]
  field_simp [D,C.ne',G.ne'] <;>ring

#print axioms mirror_gap_quadratic
end AdS5CFT4.Perturbative.MagnonRep.Mirror
