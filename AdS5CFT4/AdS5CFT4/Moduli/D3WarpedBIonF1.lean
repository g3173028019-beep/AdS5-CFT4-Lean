import AdS5CFT4.Moduli.D3WarpedBIonWorld
/-! Independent straight F1 in the original D3 metric.
The radial worldsheet uses t and physical transverse depth z;
the same perpendicular physical scalar induces a rank-one
√H perturbation. Warped base determinant is exactly −1.
No worldvolume electric field is used on this F1. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BIon.WarpedSpectator
open Real Matrix Filter Set
open scoped Matrix Topology

def f1Matrix(h ε wt wz:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
    !![-(sqrt h)⁻¹+sqrt h*ε^2*wt^2,sqrt h*ε^2*wt*wz;
      sqrt h*ε^2*wt*wz,sqrt h+sqrt h*ε^2*wz^2]

def f1Lag(T h ε wt wz:ℝ):ℝ:=T*(1-sqrt (-(f1Matrix h ε wt wz).det))

theorem actual_f1_original_det {h:ℝ}(hp:0<h)(ε wt wz:ℝ):
    -(f1Matrix h ε wt wz).det=1+ε^2*(wz^2-h*wt^2):=by
  simp only [f1Matrix,Matrix.det_fin_two_of]
  rw [←sq_sqrt hp.le,sqrt_sq (sqrt_nonneg _)]
  field_simp [(sqrt_pos.mpr hp).ne']
  ring

theorem f1_zero {h:ℝ}(hp:0<h)(T wt wz:ℝ):f1Lag T h 0 wt wz=0:=by
  unfold f1Lag;rw [actual_f1_original_det hp];norm_num

def f1Quad(T h wt wz:ℝ):ℝ:=T/2*(h*wt^2-wz^2)

theorem actual_f1_changing_warp(T wt wz:ℝ)(h:ℝ→ℝ)(hc:ContinuousAt h 0)(hp:0<h 0):
    Tendsto (fun ε=>(f1Lag T (h ε) ε wt wz-f1Lag T (h 0) 0 wt wz)/ε^2)
      (𝓝[≠] 0) (𝓝 (f1Quad T (h 0) wt wz)):=by
  let Q:=fun ε:ℝ=>h ε*wt^2-wz^2
  let R:=fun ε:ℝ=>1-ε^2*Q ε
  have cQ:ContinuousAt Q 0:=by unfold Q;fun_prop
  have cR:ContinuousAt R 0:=by unfold R;fun_prop
  have R0:R 0=1:=by unfold R;norm_num
  let G:=fun ε:ℝ=>T*Q ε/(sqrt (R ε)+1)
  have cG:ContinuousAt G 0:=(cQ.const_mul T).div (cR.sqrt.add continuousAt_const) (by rw [R0];norm_num)
  have E:G 0=f1Quad T (h 0) wt wz:=by unfold G Q f1Quad;rw [R0,sqrt_one];ring
  rw [←E]
  apply cG.continuousWithinAt.tendsto.congr'
  have hh:∀ᶠ ε in 𝓝[≠](0:ℝ),0<h ε:=nhdsWithin_le_nhds (hc.tendsto.eventually (lt_mem_nhds hp))
  have rr:∀ᶠ ε in 𝓝[≠](0:ℝ),0<R ε:=
    nhdsWithin_le_nhds (cR.tendsto.eventually (lt_mem_nhds (by rw [R0];norm_num)))
  filter_upwards [hh,rr,self_mem_nhdsWithin] with ε he re hn
  rw [f1_zero hp,sub_zero]
  unfold f1Lag
  rw [actual_f1_original_det he,
    show 1+ε^2*(wz^2-h ε*wt^2)=R ε by unfold R Q;ring]
  have S:(1-sqrt (R ε))*(sqrt (R ε)+1)=ε^2*Q ε:=by
    have D:=sq_sqrt re.le
    unfold R at D ⊢
    nlinarith only [D]
  have den:0<sqrt (R ε)+1:=by positivity
  rw [show 1-sqrt (R ε)=ε^2*Q ε/(sqrt (R ε)+1) from (eq_div_iff den.ne').mpr S]
  unfold G
  field_simp [den.ne',show ε≠0 from hn]
  <;>ring

theorem actual_same_source_f1(T wt wz C y:ℝ){z:ℝ}(zp:0<z)(cp:0<C):
    Tendsto (fun ε=>(f1Lag T (movingH C z y ε) ε wt wz-f1Lag T (movingH C z y 0) 0 wt wz)/ε^2)
      (𝓝[≠] 0) (𝓝 (f1Quad T (H C z) wt wz)):=by
  have L:=actual_f1_changing_warp T wt wz (movingH C z y) (moving_H_cont C y zp)
    (by rw [moving_H_zero];unfold H;positivity)
  rw [moving_H_zero] at L
  simpa only [moving_H_zero] using L

/-- The only excess over the independently obtained F1 action in
this coordinate is the finite local D3 radial-spread time term.
At fixed T,Q the spatial kinetic coefficients agree exactly. -/
theorem actual_world_f1_difference(T Q Xinf C z wt wz:ℝ):
    worldDensity T Q Xinf C z wt wz-f1Quad (4*π*T*Q) (H C z) wt wz=
      2*π*T*Q*(Q^2/(Xinf-z)^4)*wt^2:=by
  unfold worldDensity f1Quad
  ring

theorem charge_one_readout {gs α:ℝ}(gp:0<gs)(ap:0<α):
    let T:=Probe4.tension3 gs α
    let Q:=electricCoeff gs α 0 1 0
    0<Q ∧ 4*π*T*Q=stringTension α:=by
  dsimp only
  refine ⟨?_,?_⟩
  · unfold electricCoeff
    norm_num
    positivity [tension3_pos gp ap,stringScale_pos ap]
  · simpa using normalized_electric_tension gp ap 0 1 0

theorem actual_kinetic_ratio {C Xinf:ℝ}(cp:0<C)(xp:0<Xinf)(Q:ℝ):
    Tendsto (fun z=>(H C z+Q^2/(Xinf-z)^4)/H C z) (𝓝[>] 0) (𝓝 1):=by
  let G:=fun z:ℝ=>1+Q^2*z^4/((Xinf-z)^4*(z^4+C))
  have D:Continuous (fun z:ℝ=>(Xinf-z)^4*(z^4+C)):=by fun_prop
  have gc:ContinuousAt G 0:=by
    have A:Continuous (fun z:ℝ=>Q^2*z^4):=by fun_prop
    exact (A.continuousAt.div D.continuousAt (by change (Xinf-0)^4*(0^4+C)≠0;positivity)).const_add 1
  have E:G 0=1:=by unfold G;norm_num
  rw [←E]
  apply gc.continuousWithinAt.tendsto.congr'
  have NN:∀ᶠ z in 𝓝[>] (0:ℝ),z<Xinf:=nhdsWithin_le_nhds (gt_mem_nhds xp)
  filter_upwards [NN,self_mem_nhdsWithin] with z hz zp
  have Z:0<z:=zp
  have HH:0<H C z:=by unfold H;positivity
  unfold G H
  field_simp [Z.ne',(sub_pos.mpr hz).ne',show z^4+C≠0 by positivity]
  <;>ring

#print axioms actual_f1_original_det
#print axioms actual_f1_changing_warp
#print axioms actual_world_f1_difference
#print axioms charge_one_readout
#print axioms actual_kinetic_ratio
end AdS5CFT4.Moduli.D3BIon.WarpedSpectator
