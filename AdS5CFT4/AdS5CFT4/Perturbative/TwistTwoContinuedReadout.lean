import AdS5CFT4.Perturbative.TwistTwoContinuedHalf
import AdS5CFT4.Perturbative.TwistTwoContinuedNested
/-! # First BFKL singularity of the literal two-loop gauge eigenvalue
All series refer to the selected standard continuation from even
integer spin. The first pole cancellation follows from the actual
harmonic and shifted Euler tails; no arbitrary interpolant uniqueness,
higher-loop kernel, or QSC continuation is asserted. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwo
open Real Filter Set Finset
open scoped Topology BigOperators

def continuedOne(w:ℝ):ℝ:=8*(HC w-1/w)
def continuedTwo(w:ℝ):ℝ:=-16*(comb3 w-2*nestedCont w+2*(HC w-1/w)*comb2 w)

theorem continued_one_pole:Tendsto (fun w=>w*continuedOne w) nearZero (𝓝 (-8)):=by
  have H0:Tendsto (fun w:ℝ=>HC w) nearZero (𝓝 0):=by
    simpa [H] using HC_shift_cont 0
  have W:Tendsto (fun w:ℝ=>w) nearZero (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have Q:=((H0.mul W).sub_const 1).const_mul 8
  norm_num at Q
  apply Q.congr'
  filter_upwards [pos_near] with w WP
  unfold continuedOne
  field_simp [WP.ne'] <;>ring

theorem continued_two_finite:Tendsto continuedTwo nearZero (𝓝 (64*Z 3)):=by
  have P:Tendsto HC nearZero (𝓝 0):=by
    change Tendsto (fun w:ℝ=>HC w) nearZero (𝓝 0)
    simpa [H] using HC_shift_cont 0
  have M:=(P.mul comb2_limit).const_mul 2
  rw [zero_mul,mul_zero] at M
  have Q:=(((comb3_limit.sub (nested_regularized.const_mul 2)).add M).sub
    (comb2_first.const_mul 2)).const_mul (-16)
  rw [show (-16:ℝ)*((-(3/2)*Z 3-2*(-(9/4)*Z 3))+0-2*((7/2)*Z 3))=64*Z 3 by ring] at Q
  apply Q.congr'
  filter_upwards [pos_near] with w W
  change -16*(comb3 w-2*(nestedCont w-Z 2/w)+2*(HC w*comb2 w)-2*((comb2 w+Z 2)/w))=_
  unfold continuedTwo
  field_simp [W.ne'] <;>ring

theorem continued_two_no_poles:
    Tendsto (fun w=>w*continuedTwo w) nearZero (𝓝 0)∧
    Tendsto (fun w=>w^2*continuedTwo w) nearZero (𝓝 0)∧
    Tendsto (fun w=>w^3*continuedTwo w) nearZero (𝓝 0):=by
  have H: Tendsto (fun w:ℝ=>w) nearZero (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨?_,?_,?_⟩
  · simpa using H.mul continued_two_finite
  · simpa using (H.pow 2).mul continued_two_finite
  · simpa using (H.pow 3).mul continued_two_finite

end AdS5CFT4.Perturbative.TwistTwo
#print axioms AdS5CFT4.Perturbative.TwistTwo.continued_two_finite
