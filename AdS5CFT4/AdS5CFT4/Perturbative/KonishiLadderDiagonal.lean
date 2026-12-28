import AdS5CFT4.Perturbative.KonishiLadderPolylog
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Literal diagonal derivatives of the Drummond 1207.3824 Eq3.26
one- and two-loop single-valued ladder polynomials, in the real
interval |x|<1 with x≠0. Actual series derivatives from the previous
leaf are essential; coefficients are not fixed by expected OPE
asymptotics. Small signed roots are controlled uniformly, allowing
the negative crossed channel. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiLadder
open Real Set Filter
open scoped Topology

def phi1(x:ℝ):ℝ:=2*D 1 x-2*log x*D 0 x
def phi2(x:ℝ):ℝ:=6*D 3 x-6*log x*D 2 x+2*(log x)^2*D 1 x

theorem tail_at_zero(s:ℕ):ContinuousAt (tailD s) 0:=
  (tail_cont_unit s 0 (by norm_num)).continuousAt
    (Icc_mem_nhds (by norm_num) (by norm_num))

theorem r_log_zero:Tendsto (fun r:ℝ=>r*log r) (𝓝[>] 0) (𝓝 0):=by
  simpa only [rpow_one,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero (r:=1) zero_lt_one

theorem r_log2_zero:Tendsto (fun r:ℝ=>r*(log r)^2) (𝓝[>] 0) (𝓝 0):=by
  have H:Tendsto (fun r:ℝ=>(log r)*(sqrt r)) (𝓝[>] 0) (𝓝 0):=by
    simpa [sqrt_eq_rpow] using tendsto_log_mul_rpow_nhdsGT_zero (r:=(1:ℝ)/2) (by norm_num)
  have T:=H.pow 2
  rw [zero_pow (by decide:2≠0)] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with r R
  have P:0<r:=R
  rw [mul_pow,sq_sqrt P.le,mul_comm]

theorem weighted_d_error(s:ℕ)(x:ℝ→ℝ)(C:Tendsto x (𝓝[>] 0) (𝓝 0))
    (w:ℝ→ℝ)(H:Tendsto (fun r=>x r*w r) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun r=>(D s (x r)-1)*w r) (𝓝[>] 0) (𝓝 0):=by
  have T: Tendsto (fun r=>tailD s (x r)) (𝓝[>] 0) (𝓝 (tailD s 0)):=(tail_at_zero s).tendsto.comp C
  have V:=H.mul T
  rw [zero_mul] at V
  apply V.congr'
  filter_upwards [C.eventually (Ioo_mem_nhds (by norm_num:-1<(0:ℝ)) (by norm_num:(0:ℝ)<1))] with r R
  rw [d_split s (abs_lt.mpr R)]
  ring

theorem d_small_error(s:ℕ)(x:ℝ→ℝ)(C:Tendsto x (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun r=>D s (x r)-1) (𝓝[>] 0) (𝓝 0):=by
  simpa using weighted_d_error s x C (fun _=>1) (by simpa using C)

theorem signed_small(x:ℝ→ℝ)(C:Tendsto x (𝓝[>] 0) (𝓝 0))
    (W:Tendsto (fun r=>x r*log (x r)) (𝓝[>] 0) (𝓝 0))
    (V:Tendsto (fun r=>x r*(log (x r))^2) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun r=>phi2 (x r)-(6-6*log (x r)+2*(log (x r))^2)) (𝓝[>] 0) (𝓝 0):=by
  have A:=d_small_error 3 x C
  have B:=weighted_d_error 2 x C (fun r=>log (x r)) W
  have E:=weighted_d_error 1 x C (fun r=>(log (x r))^2) V
  have H:=((A.const_mul 6).sub (B.const_mul 6)).add (E.const_mul 2)
  simp only [mul_zero,sub_self,add_zero] at H
  apply H.congr'
  exact Eventually.of_forall (fun r=>by unfold phi2;ring)

theorem one_small:
    Tendsto (fun r=>phi1 r-(2-2*log r)) (𝓝[>] 0) (𝓝 0):=by
  have C:Tendsto (fun r:ℝ=>r) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:=d_small_error 1 _ C
  have B:=weighted_d_error 0 _ C (fun r=>log r) r_log_zero
  have H:=(A.const_mul 2).sub (B.const_mul 2)
  simp only [mul_zero,sub_self] at H
  apply H.congr'
  exact Eventually.of_forall (fun r=>by unfold phi1;ring)

theorem two_small:
    Tendsto (fun r=>phi2 r-(6-6*log r+2*(log r)^2)) (𝓝[>] 0) (𝓝 0):=
  signed_small id (tendsto_id.mono_left nhdsWithin_le_nhds) r_log_zero r_log2_zero

#print axioms r_log2_zero
#print axioms signed_small
#print axioms two_small
end AdS5CFT4.Perturbative.KonishiLadder
