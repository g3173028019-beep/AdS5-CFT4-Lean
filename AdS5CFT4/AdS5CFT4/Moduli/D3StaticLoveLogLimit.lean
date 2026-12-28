import AdS5CFT4.Moduli.D3StaticLoveLogJet

/-! True asymptotic residual control. Any actual ℓ=2 solution admitting
a normalized two-term/log expansion with weighted C² little-o remainder
has these universal coefficients. The horizon-to-infinity connection
and the finite nonlogarithmic response are not taken as hypotheses that
fix the answer. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.StaticLove
open Real Filter Set
open scoped Topology

def logResidual (B a b c r:ℝ):ℝ:=
    scalarOp2 B r (logAnsatz a b c r) (logSlope a b c r) (logSecond a b c r)

theorem const_div_four (c:ℝ):Tendsto (fun r:ℝ=>c/r^4) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (4:ℕ)≠0))

theorem log_div_four:Tendsto (fun r:ℝ=>Real.log r/r^4) atTop (𝓝 0):=by
  have A:Tendsto (fun r:ℝ=>Real.log r/r) atTop (𝓝 0):=by
    simpa using tendsto_pow_log_div_mul_add_atTop (1:ℝ) 0 1 one_ne_zero
  have C:Tendsto (fun r:ℝ=>1/r^3) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (3:ℕ)≠0))
  have L:=A.mul C
  rw [zero_mul] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  field_simp [rp.ne'] <;> ring

theorem log_tail_small (B b c:ℝ):
    Tendsto (fun r:ℝ=>B*(12*b-36*c-36*b*Real.log r)/r^4) atTop (𝓝 0):=by
  have L:=(const_div_four (12*b-36*c)).sub (log_div_four.const_mul (36*b))
  simp only [mul_zero,sub_zero] at L
  have L2:=L.const_mul B
  rw [mul_zero] at L2
  apply L2.congr
  intro r
  ring

theorem scaled_log_residual (B a b c:ℝ):
    Tendsto (fun r:ℝ=>r^3*logResidual B a b c r-(-4*B-16*a)*r^4) atTop
      (𝓝 (-4*B*a-8*b)):=by
  have L:=(log_tail_small B b c).const_add (-4*B*a-8*b)
  rw [add_zero] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  unfold logResidual
  rw [log_true_residual B a b c rp]
  field_simp [rp.ne'] <;>ring

theorem leading_log_coeff (B a b c:ℝ)
    (R:Tendsto (fun r:ℝ=>r^3*logResidual B a b c r) atTop (𝓝 0)):
    a= -B/4 ∧ b=B^2/8:=by
  have S:=scaled_log_residual B a b c
  have A:=R.sub S
  have D:Tendsto (fun r:ℝ=>(-4*B-16*a)*r^4) atTop (𝓝 (0-(-4*B*a-8*b))):=by
    apply A.congr
    intro r
    ring
  have T:=D.mul (const_div_four 1)
  rw [mul_zero] at T
  have C:Tendsto (fun _:ℝ=>-4*B-16*a) atTop (𝓝 0):=by
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    field_simp [rp.ne'] <;> ring
  have c0:=tendsto_nhds_unique C tendsto_const_nhds
  have aa:a= -B/4:=by linarith
  rw [show -4*B-16*a=0 by linarith] at S
  simp only [zero_mul,sub_zero] at S
  have e:=tendsto_nhds_unique R S
  constructor
  · exact aa
  · rw [aa] at e
    nlinarith

theorem remainder_scaled_small (B:ℝ)(u v w:ℝ→ℝ)
    (U:Tendsto (fun r=>r^6*u r) atTop (𝓝 0))
    (V:Tendsto (fun r=>r^7*v r) atTop (𝓝 0))
    (W:Tendsto (fun r=>r^8*w r) atTop (𝓝 0)):
    Tendsto (fun r=>r^3*scalarOp2 B r (u r) (v r) (w r)) atTop (𝓝 0):=by
  have A:=((const_div_four B).const_sub 1).mul W
  have C:=((const_div_four B).const_sub 5).mul V
  have L:=(A.add C).sub (U.const_mul 12)
  simp only [sub_zero,mul_zero,add_zero] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  unfold scalarOp2 p
  field_simp [rp.ne'] <;>ring

theorem actual_log_normalized_necessity (B a b c:ℝ)(u v w:ℝ→ℝ)
    (UJ:∀r>0,HasDerivAt u (v r) r)(VJ:∀r>0,HasDerivAt v (w r) r)
    (eq:∀ᶠ r in atTop,residual 2 B (fun s=>(u s:ℂ)) r=0)
    (U:Tendsto (fun r=>r^6*(u r-logAnsatz a b c r)) atTop (𝓝 0))
    (V:Tendsto (fun r=>r^7*(v r-logSlope a b c r)) atTop (𝓝 0))
    (W:Tendsto (fun r=>r^8*(w r-logSecond a b c r)) atTop (𝓝 0)):
    a= -B/4 ∧ b=B^2/8:=by
  apply leading_log_coeff B a b c
  have L:=(remainder_scaled_small B _ _ _ U V W).neg
  rw [neg_zero] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),eq] with r rp hr
  have Z:scalarOp2 B r (u r) (v r) (w r)=0:=by
    rw [actual_scalarOp2 B u v rp UJ (VJ r rp)] at hr
    exact_mod_cast hr
  change -(r^3*scalarOp2 B r (u r-logAnsatz a b c r) (v r-logSlope a b c r)
    (w r-logSecond a b c r))=r^3*logResidual B a b c r
  unfold logResidual scalarOp2 at *
  linear_combination -r^3*Z

#print axioms leading_log_coeff
#print axioms remainder_scaled_small
#print axioms actual_log_normalized_necessity
end AdS5CFT4.Moduli.FullBlackD3.StaticLove
