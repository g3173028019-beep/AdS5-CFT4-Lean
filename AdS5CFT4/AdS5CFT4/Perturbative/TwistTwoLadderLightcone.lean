import AdS5CFT4.Perturbative.TwistTwoLadderLanden
import AdS5CFT4.Perturbative.KonishiLadderOriginalDiagonal

/-! Selected actual analytic lightcone roots 0<x<1/2 fixed and
real y→0+. This is the continued real two-root chart, not a
Euclidean coincident conjugate-root path. Compare original
physical graph representation and highest logarithm without
assuming its value from the OPE spectrum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiLadder
open Real Set Filter BES
open scoped Topology

theorem log_inverse_zero:Tendsto (fun r:ℝ=>(log r)⁻¹) (𝓝[>] 0) (𝓝 0):=
  tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero

theorem log_near_nonzero:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),log r≠0:=
  (tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (0:ℝ))).mono
    (fun _ h=>ne_of_lt h)

theorem li_continuousAt(s:ℕ){x:ℝ}(P:|x|<1):
    ContinuousAt (Li (s+1)) x:=(actual_li_derivative s P).continuousAt

theorem small_divided(s:ℕ)(x:ℝ)(X:x≠0)(Y:ℝ→ℝ)
    (C:Tendsto Y (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun r=>divided s x (Y r)) (𝓝[>] 0) (𝓝 (Li (s+1) x/x)):=by
  have A: Tendsto (fun r=>Li (s+1) (Y r)) (𝓝[>] 0) (𝓝 0):=by
    simpa [li_zero,Function.comp_def] using (li_continuousAt s (x:=0) (by norm_num)).tendsto.comp C
  have B: Tendsto (fun r=>x-Y r) (𝓝[>] 0) (𝓝 x):=by
    simpa using (tendsto_const_nhds (x:=x)).sub C
  have D:Tendsto (fun r=>Li (s+1) x-Li (s+1) (Y r)) (𝓝[>] 0) (𝓝 (Li (s+1) x)):=by
    simpa using (tendsto_const_nhds (x:=Li (s+1) x)).sub A
  exact D.div B X

theorem li_cont_closed(s:ℕ)(S:1<s):ContinuousOn (Li s) (Icc 0 1):=by
  unfold Li
  apply continuousOn_tsum (fun n=>(by fun_prop:Continuous (fun x:ℝ=>x^(n+1)*zTerm s n)).continuousOn)
    (zetaSum S).summable
  intro n x X
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg X.1 _),abs_of_nonneg (zUnit s n).1]
  exact mul_le_of_le_one_left (zUnit s n).1 (pow_le_one₀ X.1 X.2)

theorem one_sub_within:
    Tendsto (fun r:ℝ=>1-r) (𝓝[>] 0) (𝓝[Icc 0 1] (1:ℝ)):=by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have C:Continuous (fun r:ℝ=>1-r):=by fun_prop
    simpa using C.continuousAt (x:=0) |>.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin,small_right] with r R S
    exact ⟨by linarith,by linarith [show 0<r from R]⟩

theorem endpoint_divided(s:ℕ)(S:0<s)(x:ℝ)(X:x≠1):
    Tendsto (fun r=>divided s x (1-r)) (𝓝[>] 0) (𝓝 ((Li (s+1) x-Li (s+1) 1)/(x-1))):=by
  have A:=((li_cont_closed (s+1) (by omega)) 1 (by norm_num)).tendsto.comp one_sub_within
  have B: Tendsto (fun r:ℝ=>x-(1-r)) (𝓝[>] 0) (𝓝 (x-1)):=by
    have C:Continuous (fun r:ℝ=>x-(1-r)):=by fun_prop
    simpa using C.continuousAt (x:=0) |>.tendsto.mono_left nhdsWithin_le_nhds
  exact ((tendsto_const_nhds (x:=Li (s+1) x)).sub A).div B (sub_ne_zero.mpr X)

theorem off1_scaled(x:ℝ)(X:x≠0)(Y:ℝ→ℝ)(C:Tendsto Y (𝓝[>] 0) (𝓝 0))
    (L:Tendsto (fun r=>log (x*Y r)/log r) (𝓝[>] 0) (𝓝 1)):
    Tendsto (fun r=>off1 x (Y r)/log r) (𝓝[>] 0) (𝓝 (-Li 1 x/x)):=by
  have A:=small_divided 1 x X Y C
  have B:=small_divided 0 x X Y C
  have H:=((A.mul log_inverse_zero).const_mul 2).sub (L.mul B)
  simp only [mul_zero,one_mul,zero_sub] at H
  convert H using 1
  · funext r;unfold off1;ring
  · ring

theorem off2_scaled(x:ℝ)(X:x≠0)(Y:ℝ→ℝ)(C:Tendsto Y (𝓝[>] 0) (𝓝 0))
    (L:Tendsto (fun r=>log (x*Y r)/log r) (𝓝[>] 0) (𝓝 1)):
    Tendsto (fun r=>off2 x (Y r)/(log r)^2) (𝓝[>] 0) (𝓝 (Li 2 x/(2*x))):=by
  have A:=small_divided 3 x X Y C
  have B:=small_divided 2 x X Y C
  have D:=small_divided 1 x X Y C
  have H:=((A.mul (log_inverse_zero.pow 2)).const_mul 6).sub
    (((L.mul log_inverse_zero).mul B).const_mul 3) |>.add (((L.pow 2).mul D).div_const 2)
  simp only [zero_pow (by decide:2≠0),mul_zero,one_pow,one_mul,zero_sub,
    sub_self,zero_add] at H
  convert H using 1
  · funext r;unfold off2;ring
  · ring

theorem direct_log_ratio(x:ℝ)(X:0<x):
    Tendsto (fun r=>log (x*r)/log r) (𝓝[>] 0) (𝓝 1):=by
  have H:=(log_inverse_zero.const_mul (log x)).const_add 1
  simp only [mul_zero,add_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,log_near_nonzero] with r R N
  rw [log_mul X.ne' (show 0<r from R).ne']
  field_simp <;> ring

theorem crossed_log_ratio(x:ℝ)(X:0<x)(U:x<1/2):
    Tendsto (fun r=>log (landArg x*landArg r)/log r) (𝓝[>] 0) (𝓝 1):=by
  have N:landArg x≠0:=div_ne_zero (neg_ne_zero.mpr X.ne') (by linarith)
  have H:=(((tendsto_const_nhds (x:=log (landArg x))).sub log_one_sub_tendsto).mul
    log_inverse_zero).const_add 1
  simp only [mul_zero,add_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,small_right,log_near_nonzero] with r R S T
  have R0:0<r:=R
  rw [log_mul N (show landArg r≠0 from div_ne_zero (neg_ne_zero.mpr R0.ne') (sub_pos.mpr S).ne'),
    show landArg r=crossed r by rfl,crossed_log r R S]
  field_simp
  <;> ring

theorem endpoint_scaled(x:ℝ)(X:0<x)(U:x<1/2):
    Tendsto (fun r=>off2 (1-x) (1-r)/(log r)^2) (𝓝[>] 0) (𝓝 0):=by
  have A:=endpoint_divided 3 (by decide) (1-x) (by linarith)
  have B:=endpoint_divided 2 (by decide) (1-x) (by linarith)
  have D:=endpoint_divided 1 (by decide) (1-x) (by linarith)
  have C:Tendsto (fun r=>log ((1-x)*(1-r))) (𝓝[>] 0) (𝓝 (log (1-x))):=by
    have L:ContinuousAt (fun r:ℝ=>log ((1-x)*(1-r))) 0:=by fun_prop (disch:=linarith)
    simpa using L.tendsto.mono_left nhdsWithin_le_nhds
  have E:=((A.const_mul 6).sub ((C.mul B).const_mul 3)).add (((C.pow 2).div_const 2).mul D)
  have H:=E.mul (log_inverse_zero.pow 2)
  simp only [zero_pow (by decide:2≠0),mul_zero] at H
  apply H.congr'
  exact Eventually.of_forall (fun r=>by unfold off2;ring)

#print axioms off2_scaled
#print axioms crossed_log_ratio
#print axioms endpoint_scaled
end AdS5CFT4.Perturbative.KonishiLadder
