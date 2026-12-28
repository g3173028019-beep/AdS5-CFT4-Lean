import AdS5CFT4.Perturbative.KonishiLadderDiagonal

/-! The finite ladder value when the two roots tend to one, and
the actual negative crossed root −r/(1−r). The full source OPE
constant requires both, not just the leading double logarithm. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiLadder
open Real Set Filter BES
open scoped Topology

theorem small_right : ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ), r<1 :=
  (show ∀ᶠ r:ℝ in 𝓝 (0:ℝ), r<1 from Iio_mem_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds

theorem endpoint_d(s:ℕ)(H:1<s):
    Tendsto (fun r=>D s (1-r)) (𝓝[>] 0) (𝓝 (zeta s)):=by
  have L:Tendsto (fun r:ℝ=>1-r) (𝓝[>] 0) (𝓝 1):=by
    have C:Continuous (fun r:ℝ=>1-r):=by fun_prop
    simpa using C.continuousAt (x:=0) |>.tendsto.mono_left (nhdsWithin_le_nhds)
  have X:Tendsto (fun r:ℝ=>1-r) (𝓝[>] 0) (𝓝[Icc 0 1] (1:ℝ)):=by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨L,?_⟩
    filter_upwards [self_mem_nhdsWithin, small_right] with r R T
    exact ⟨by linarith,by linarith [show 0<r from R]⟩
  rw [←d_one]
  exact ((d_cont_endpoint s H) 1 (by norm_num)).tendsto.comp X

theorem log_one_sub_tendsto:Tendsto (fun r:ℝ=>log (1-r)) (𝓝[>] 0) (𝓝 0):=by
  have T:ContinuousAt (fun r:ℝ=>log (1-r)) 0:=
    (Real.continuousAt_log (by norm_num:1-(0:ℝ)≠0)).comp
      (show ContinuousAt (fun r:ℝ=>1-r) 0 by fun_prop)
  simpa using T.tendsto.mono_left nhdsWithin_le_nhds

theorem log_one_sub_slope:
    Tendsto (fun r:ℝ=>log (1-r)/r) (𝓝[>] 0) (𝓝 (-1)):=by
  have T:HasDerivAt (fun r:ℝ=>log (1-r)) (-1) 0:=by
    convert (Real.hasDerivAt_log (by norm_num:1-(0:ℝ)≠0)).comp 0
      ((hasDerivAt_id 0).const_sub 1) using 1 <;> first | rfl | norm_num
  simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using T.tendsto_slope_zero_right

theorem endpoint_d1_bound {r:ℝ}(R:0<r)(S:r<1):
    0≤D 1 (1-r) ∧ D 1 (1-r)≤1/r:=by
  have P:|1-r|<1:=by rw [abs_of_pos (sub_pos.mpr S)];linarith
  have N:0≤1-r:=(sub_pos.mpr S).le
  unfold D
  refine ⟨tsum_nonneg (fun n=>mul_nonneg (pow_nonneg N _) (zUnit 1 n).1),?_⟩
  rw [←show ∑'n:ℕ,(1-r)^n=1/r by simpa using (hasSum_geometric_of_lt_one N (by linarith:1-r<1)).tsum_eq]
  exact (d_summable 1 P).tsum_le_tsum
    (fun n=>mul_le_of_le_one_right (pow_nonneg N _) (zUnit 1 n).2)
    (summable_geometric_of_lt_one N (by linarith))

theorem endpoint_l2:
    Tendsto (fun r=>phi2 (1-r)) (𝓝[>] 0) (𝓝 (6*zeta 3)):=by
  have A:=endpoint_d 3 (by decide)
  have B:=log_one_sub_tendsto.mul (endpoint_d 2 (by decide))
  have E:Tendsto (fun r=>(log (1-r))^2*D 1 (1-r)) (𝓝[>] 0) (𝓝 0):=by
    have F:=log_one_sub_slope.pow 2
    have G:Tendsto (fun r:ℝ=>r*(log (1-r)/r)^2) (𝓝[>] 0) (𝓝 0):=by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul F
    apply squeeze_zero'
    · filter_upwards [self_mem_nhdsWithin,small_right] with r R T
      exact mul_nonneg (sq_nonneg _) (endpoint_d1_bound R T).1
    · filter_upwards [self_mem_nhdsWithin,small_right] with r R T
      calc
        _≤(log (1-r))^2*(1/r):=mul_le_mul_of_nonneg_left (endpoint_d1_bound R T).2 (sq_nonneg _)
        _=r*(log (1-r)/r)^2:=by field_simp [show r≠0 from (show 0<r from R).ne']
    · exact G
  have F:=((A.const_mul 6).sub (B.const_mul 6)).add (E.const_mul 2)
  simpa [phi2,mul_assoc] using F

def crossed(r:ℝ):ℝ:= -r/(1-r)
def leading(r:ℝ):ℝ:=6-6*log r+2*(log r)^2

theorem crossed_to_zero:Tendsto crossed (𝓝[>] 0) (𝓝 0):=by
  have C:ContinuousAt crossed 0:=by unfold crossed;fun_prop (disch := norm_num)
  simpa [crossed] using C.tendsto.mono_left nhdsWithin_le_nhds

theorem crossed_log(r:ℝ)(R:0<r)(S:r<1):log (crossed r)=log r-log (1-r):=by
  unfold crossed
  rw [log_div (neg_ne_zero.mpr R.ne') (sub_pos.mpr S).ne',log_neg_eq_log]

theorem crossed_small:
    Tendsto (fun r=>phi2 (crossed r)-(6-6*log (crossed r)+2*(log (crossed r))^2)) (𝓝[>] 0) (𝓝 0):=by
  have C:Tendsto (fun r:ℝ=>-1/(1-r)) (𝓝[>] 0) (𝓝 (-1)):=by
    have D:ContinuousAt (fun r:ℝ=>-1/(1-r)) 0:=by fun_prop (disch := norm_num)
    simpa using D.tendsto.mono_left nhdsWithin_le_nhds
  have R:Tendsto (fun r:ℝ=>r) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have Y:=log_one_sub_tendsto
  have V:=C.mul (r_log_zero.sub (R.mul Y))
  have W:=C.mul ((r_log2_zero.sub ((r_log_zero.mul Y).const_mul 2)).add (R.mul (Y.pow 2)))
  apply signed_small crossed crossed_to_zero
  · simp only [zero_mul,mul_zero,sub_self] at V
    apply V.congr'
    filter_upwards [self_mem_nhdsWithin,small_right] with r R T
    rw [crossed_log r R T]
    unfold crossed
    ring
  · simp only [zero_mul,mul_zero,sub_self,zero_add] at W
    apply W.congr'
    filter_upwards [self_mem_nhdsWithin,small_right] with r R T
    rw [crossed_log r R T]
    unfold crossed
    ring

#print axioms endpoint_l2
#print axioms crossed_small
end AdS5CFT4.Perturbative.KonishiLadder
