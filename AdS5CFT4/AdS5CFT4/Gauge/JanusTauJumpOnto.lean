import AdS5CFT4.Gauge.JanusTauJumpRange
/-! Explicit near-critical parameter sequence gives arbitrary large
regular finite jumps; the continuous real integral and IVT then
supply every required finite positive jump. Sign reversal of true
dilaton momentum produces every negative jump without changing
the geometry. This closes the path-existence input of the target
semicircle endpoint construction. -/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTau
open AdS5CFT4.Protected.DilatonJanus Real Set Filter MeasureTheory
open scoped Topology Interval

theorem jump_unbounded(M:ℝ):∃t:ℝ,1≤t∧t<4/3∧M<normalizedJump t:=by
  let e:=exp (-2*(|M|+1))/2
  have e0:0<e:=by unfold e;positivity
  have e1:e≤1/2:=by
    unfold e
    have H:exp (-2*(|M|+1))≤1:=exp_le_one_iff.mpr (by linarith [abs_nonneg M])
    linarith
  let t:ℝ:=4/(3+e^2)
  have t0:0<t:=by unfold t;positivity
  have t1:7/6≤t:=by
    unfold t;apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left e1 e0.le]
  have t4:t<4/3:=by
    unfold t;apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [sq_pos_of_pos e0]
  have ht:1≤t:=by linarith
  have L:lowerQ t=e^2:=by
    unfold lowerQ t
    field_simp [show 3+e^2≠0 by positivity];ring
  have H:=actual_log_lower ht t4 e0 e1 L.le
  have I:(∫v in e..(1/2:ℝ),1/v)=2*(|M|+1):=by
    simp only [one_div]
    rw [integral_inv_of_pos e0 (by norm_num:0<(2:ℝ)⁻¹),show (2:ℝ)⁻¹=1/2 by norm_num]
    have j:(1/2:ℝ)/e=exp (2*(|M|+1)):=by
      unfold e
      rw [show -2*(|M|+1)= -(2*(|M|+1)) by ring,exp_neg]
      field_simp [(exp_pos _).ne']
    rw [j,log_exp]
  rw [I] at H
  have Q:1/7≤lam t:=by
    have j:=lam_mono (s:=7/6) (by norm_num) t1
    norm_num [lam] at j;exact j
  have R:2≤2*sqrt (24*lam t):=by
    have e:sqrt 1≤sqrt (24*lam t):=sqrt_le_sqrt (by linarith)
    rw [sqrt_one] at e;linarith
  have p:0≤(∫v in (0:ℝ)..1,normKernel t v):=by linarith [H,abs_nonneg M]
  refine ⟨t,ht,t4,?_⟩
  unfold normalizedJump
  have K:=mul_le_mul_of_nonneg_right R p
  linarith only [K,H,le_abs_self M,abs_nonneg M]

theorem positive_jump_onto {q:ℝ}(hq:0≤q):∃B:Branch,B.jump=q:=by
  obtain ⟨t,ht,hu,H⟩:=jump_unbounded q
  have C:=normalized_cont ht hu
  have L:normalizedJump 1≤q:=by rw [normalized_zero];exact hq
  obtain ⟨v,hv,hEq⟩:=intermediate_value_Icc ht C ⟨L,H.le⟩
  have H4:v<4/3:=hv.2.trans_lt hu
  refine ⟨positiveBranch v hv.1 H4,?_⟩
  rw [actual_normalized_jump hv.1 H4]
  exact hEq

def flip(B:Branch):Branch:={B with c:= -B.c,charge:=by rw [neg_sq,B.charge]}
theorem flip_y(B:Branch): (flip B).y=B.y:=rfl
theorem flip_r(B:Branch):(flip B).radius=B.radius:=rfl
theorem flip_Q(B:Branch):(flip B).Q=B.Q:=rfl
theorem flip_slope(B:Branch)(x:ℝ):(flip B).scalarSlope x= -B.scalarSlope x:=by
  unfold Branch.scalarSlope
  rw [flip_y,flip_Q]
  change -B.c*B.y x/sqrt (B.Q x)=_
  ring
theorem flip_scalar(B:Branch)(x:ℝ):(flip B).scalar x= -B.scalar x:=by
  unfold Branch.scalar
  simp_rw [flip_slope,intervalIntegral.integral_neg]
theorem flip_jump(B:Branch):(flip B).jump= -B.jump:=by
  unfold Branch.jump
  rw [flip_r,flip_scalar,flip_scalar];ring
theorem arbitrary_jump(q:ℝ):∃B:Branch,B.jump=q:=by
  by_cases h:0≤q
  · exact positive_jump_onto h
  · obtain ⟨B,e⟩:=positive_jump_onto (show 0≤ -q by linarith)
    exact ⟨flip B,by rw [flip_jump,e];ring⟩
#print axioms jump_unbounded
#print axioms positive_jump_onto
#print axioms arbitrary_jump
end AdS5CFT4.Gauge.JanusTau
