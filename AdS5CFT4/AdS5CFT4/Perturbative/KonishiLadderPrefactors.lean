import AdS5CFT4.Perturbative.KonishiLadderCrossedLimit

/-! The crossed graph rational prefactor and the disconnected product of boxes
cannot be dropped merely because they have finite limits: their logarithmic
errors must vanish. These uniform estimates justify the actual OPE constant. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiLadder
open Real Set Filter
open scoped Topology

theorem r_zero:Tendsto (fun r:ℝ=>r) (𝓝[>] 0) (𝓝 0):=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem r_leading_zero:
    Tendsto (fun r=>r*leading r) (𝓝[>] 0) (𝓝 0):=by
  have H:=((r_zero.const_mul 6).sub (r_log_zero.const_mul 6)).add (r_log2_zero.const_mul 2)
  simp only [mul_zero,sub_self,add_zero] at H
  apply H.congr'
  exact Eventually.of_forall (fun r=>by unfold leading;ring)

theorem cross_leading_error:
    Tendsto (fun r=>leading (crossed r)-leading r) (𝓝[>] 0) (𝓝 0):=by
  have J:=r_log_zero.mul log_one_sub_slope
  simp only [zero_mul] at J
  have L:Tendsto (fun r=>log r*log (1-r)) (𝓝[>] 0) (𝓝 0):=by
    apply J.congr'
    filter_upwards [self_mem_nhdsWithin] with r R
    field_simp [show r≠0 from (show 0<r from R).ne']
  have H:=((log_one_sub_tendsto.const_mul 6).sub (L.const_mul 4)).add
    ((log_one_sub_tendsto.pow 2).const_mul 2)
  simp only [mul_zero,sub_self,zero_pow (by decide:2≠0),add_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,small_right] with r R S
  unfold leading
  rw [crossed_log r R S]
  ring

theorem crossed_physical_limit:
    Tendsto (fun r=>phi2 (crossed r)/(1-r)^2-leading r) (𝓝[>] 0) (𝓝 0):=by
  have C:Tendsto (fun r:ℝ=>1/(1-r)^2) (𝓝[>] 0) (𝓝 1):=by
    have D:ContinuousAt (fun r:ℝ=>1/(1-r)^2) 0:=by fun_prop (disch:=norm_num)
    simpa using D.tendsto.mono_left nhdsWithin_le_nhds
  have U:Tendsto (fun r:ℝ=>(2-r)/(1-r)^2) (𝓝[>] 0) (𝓝 2):=by
    have D:ContinuousAt (fun r:ℝ=>(2-r)/(1-r)^2) 0:=by fun_prop (disch:=norm_num)
    simpa using D.tendsto.mono_left nhdsWithin_le_nhds
  have A:=C.mul (crossed_small.add cross_leading_error)
  have H:=A.add (U.mul r_leading_zero)
  simp only [mul_zero,zero_add,add_zero] at H
  apply H.congr'
  filter_upwards [small_right] with r S
  unfold leading
  field_simp [show 1-r≠0 from (sub_pos.mpr S).ne']
  <;> ring

def boxLeading(r:ℝ):ℝ:=2-2*log r

theorem box_weighted_error:
    Tendsto (fun r=>(phi1 r-boxLeading r)*log r) (𝓝[>] 0) (𝓝 0):=by
  have A:=weighted_d_error 1 _ r_zero log r_log_zero
  have B:=weighted_d_error 0 _ r_zero (fun r=>(log r)^2) r_log2_zero
  have H:=(A.const_mul 2).sub (B.const_mul 2)
  simp only [mul_zero,sub_self] at H
  apply H.congr'
  exact Eventually.of_forall (fun r=>by unfold phi1 boxLeading;ring)

theorem box_square_error:
    Tendsto (fun r=>(phi1 r)^2-(boxLeading r)^2) (𝓝[>] 0) (𝓝 0):=by
  have A:Tendsto (fun r=>phi1 r-boxLeading r) (𝓝[>] 0) (𝓝 0):=one_small
  have H:=((A.pow 2).add (A.const_mul 4)).sub (box_weighted_error.const_mul 4)
  simp only [mul_zero,zero_pow (by decide:2≠0),add_zero,sub_self] at H
  apply H.congr'
  exact Eventually.of_forall (fun r=>by unfold boxLeading;ring)

theorem box_square_prefactor:
    Tendsto (fun r=>(1-r+r^2)*(phi1 r)^2-(boxLeading r)^2) (𝓝[>] 0) (𝓝 0):=by
  have C:Tendsto (fun r:ℝ=>1-r+r^2) (𝓝[>] 0) (𝓝 1):=by
    have D:Continuous (fun r:ℝ=>1-r+r^2):=by fun_prop
    simpa using D.continuousAt (x:=0) |>.tendsto.mono_left nhdsWithin_le_nhds
  have V:=((r_zero.const_mul 4).sub (r_log_zero.const_mul 8)).add (r_log2_zero.const_mul 4)
  simp only [mul_zero,sub_self,add_zero] at V
  have H:= (C.mul box_square_error).add ((r_zero.sub
    (show Tendsto (fun _ : ℝ=>(1:ℝ)) (𝓝[>] 0) (𝓝 1) from tendsto_const_nhds)).mul V)
  simp only [mul_zero,add_zero] at H
  apply H.congr'
  exact Eventually.of_forall (fun r=>by unfold boxLeading;ring)

#print axioms crossed_physical_limit
#print axioms box_square_prefactor
end AdS5CFT4.Perturbative.KonishiLadder
