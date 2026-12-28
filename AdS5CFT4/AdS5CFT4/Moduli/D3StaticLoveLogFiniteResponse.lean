import AdS5CFT4.Moduli.D3StaticLoveLogUVSecond
import Mathlib.Analysis.Calculus.LHopital

/-! From the true horizon series and its logarithmic second derivative,
use two actual derivative identities and one-sided L'Hôpital. This
proves the finite response in physical r units, not solely a formal
resonance condition. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.StaticLove
open Real Filter Set
open scoped Topology

def depRem(z:ℝ):ℝ:=g0 (1-z)-4/π+z/π+z^2*log z/(8*π)
def depRemD(z:ℝ):ℝ:= -g1 (1-z)+1/π+(2*z*log z+z)/(8*π)
def depRemDD(z:ℝ):ℝ:=g2 (1-z)+(2*log z+3)/(8*π)
def finiteDep:ℝ:=g2Finite+3/(8*π)

theorem flip_limit:Tendsto (fun z:ℝ=>1-z) (𝓝[>]0) (𝓝[<]1):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have C:ContinuousAt (fun z:ℝ=>1-z) 0:=by fun_prop
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz
    exact sub_lt_self _ (show 0<z from hz)

theorem dep_jet {z:ℝ}(hz:z∈Ioo (0:ℝ) 1):HasDerivAt depRem (depRemD z) z:=by
  have q:|1-z|<1:=by rw [abs_of_nonneg (sub_nonneg.mpr hz.2.le)];linarith [hz.1]
  have H:=(g_jets q).1.comp z ((hasDerivAt_id z).const_sub 1)
  have K:=((hasDerivAt_pow 2 z).mul (Real.hasDerivAt_log hz.1.ne')).div_const (8*π)
  apply ((((H.sub_const (4/π)).add ((hasDerivAt_id z).div_const π)).add K)).congr_deriv
  unfold depRemD
  field_simp [hz.1.ne',pi_ne_zero]
  ring

theorem dep_D_jet {z:ℝ}(hz:z∈Ioo (0:ℝ) 1):HasDerivAt depRemD (depRemDD z) z:=by
  have q:|1-z|<1:=by rw [abs_of_nonneg (sub_nonneg.mpr hz.2.le)];linarith [hz.1]
  have H:=(g_jets q).2.comp z ((hasDerivAt_id z).const_sub 1)
  have K:=((((hasDerivAt_id z).const_mul 2).mul (Real.hasDerivAt_log hz.1.ne')).add
    (hasDerivAt_id z)).div_const (8*π)
  apply ((H.neg.add_const (1/π)).add K).congr_deriv
  unfold depRemDD
  simp only [id_eq]
  field_simp [hz.1.ne',pi_ne_zero]
  ring

theorem z_log_zero:Tendsto (fun z:ℝ=>z*log z) (𝓝[>]0) (𝓝 0):=by
  simpa [rpow_one,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one

theorem z_zero:Tendsto (fun z:ℝ=>z) (𝓝[>]0) (𝓝 0):=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds

theorem dep_zero:Tendsto depRem (𝓝[>]0) (𝓝 0):=by
  have L:=(((actual_g0_endpoint.comp flip_limit).sub_const (4/π)).add
    (z_zero.div_const π)).add ((z_zero.mul z_log_zero).div_const (8*π))
  simp only [sub_self,zero_div,add_zero,mul_zero] at L
  apply L.congr
  intro z
  unfold depRem
  simp only [Function.comp_apply]
  ring

theorem dep_D_zero:Tendsto depRemD (𝓝[>]0) (𝓝 0):=by
  have L:=((actual_g1_endpoint.comp flip_limit).neg.add_const (1/π)).add
    (((z_log_zero.const_mul 2).add z_zero).div_const (8*π))
  simp only [neg_add_cancel,mul_zero,add_zero,zero_div,zero_add] at L
  exact L.congr (fun z=>by unfold depRemD;simp only [Function.comp_apply];ring)

theorem dep_DD_finite:Tendsto depRemDD (𝓝[>]0) (𝓝 finiteDep):=by
  have L:=(actual_g2_log_finite.comp flip_limit).add_const (3/(8*π))
  apply L.congr
  intro z
  unfold depRemDD
  simp only [Function.comp_apply,show 1-(1-z)=z by ring]
  ring

theorem dep_D_ratio:Tendsto (fun z=>depRemD z/z) (𝓝[>]0) (𝓝 finiteDep):=by
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=depRemDD) (g':=fun _=>1)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with z hz
    exact dep_D_jet hz
  · filter_upwards with z;exact hasDerivAt_id z
  · filter_upwards;norm_num
  · exact dep_D_zero
  · exact z_zero
  · simpa using dep_DD_finite

theorem dep_true_finite:Tendsto (fun z=>depRem z/z^2) (𝓝[>]0) (𝓝 (finiteDep/2)):=by
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=depRemD) (g':=fun z=>2*z)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with z hz
    exact dep_jet hz
  · filter_upwards with z;simpa using hasDerivAt_pow 2 z
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz
    exact mul_ne_zero (by norm_num) (show 0<z from hz).ne'
  · exact dep_zero
  · simpa using z_zero.pow 2
  · apply (dep_D_ratio.div_const 2).congr
    intro z
    ring

def unitLogMode(B r:ℝ):ℝ:=π/4*regularLogMode B r
def finiteRadial(B:ℝ):ℝ:=π*B^2*finiteDep/8-B^2*log B/32

theorem positive_depth_atTop {B:ℝ}(bp:0<B):Tendsto (fun r:ℝ=>B/r^4) atTop (𝓝[>]0):=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨const_div_four B,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  exact div_pos bp (pow_pos rp 4)

theorem actual_unit_tidal_log_response {B:ℝ}(bp:0<B):
    Tendsto (fun r:ℝ=>r^6*(unitLogMode B r-r^2+B/(4*r^2))-B^2/8*log r)
      atTop (𝓝 (finiteRadial B)):=by
  have L:=((dep_true_finite.comp (positive_depth_atTop bp)).const_mul (π*B^2/4)).sub_const
    (B^2*log B/32)
  have C:π*B^2/4*(finiteDep/2)-B^2*log B/32=finiteRadial B:=by unfold finiteRadial;ring
  rw [C] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  unfold unitLogMode regularLogMode depRem logArg
  simp only [Function.comp_apply]
  rw [log_div bp.ne' (pow_ne_zero 4 rp.ne'),log_pow]
  field_simp [bp.ne',rp.ne',pi_ne_zero]
  ring

#print axioms dep_true_finite
#print axioms actual_unit_tidal_log_response
end AdS5CFT4.Moduli.FullBlackD3.StaticLove
