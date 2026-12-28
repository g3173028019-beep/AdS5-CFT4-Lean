import AdS5CFT4.Localization.DefectQuarticDynamicDictionary
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # Ordered OPE limit of the actual selected tree channel
The finite small-χ remainder and logarithmic coefficient are
computed from the genuine contact result, not from a bootstrap
ansatz. This is one tensor δ₁₂δ₃₄, hence not by itself the
singlet superconformal multiplet's full OPE extraction.
-/
open Real Set Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticOPE
open DefectQuarticDynamicDictionary DefectQuarticDynamicPieces

def rem(t:ℝ):ℝ:=(log (1-t)+t+t^2/2+t^3/3)/t^3
theorem rem_bound{t:ℝ}(T0:0<t)(T1:t<1):|rem t|≤t/(1-t):=by
  have H:=abs_log_sub_add_sum_range_le (show |t|<1 by rwa [abs_of_pos T0]) 3
  norm_num [Finset.sum_range_succ,abs_of_pos T0] at H
  unfold rem
  rw [abs_div,abs_of_pos (pow_pos T0 _)]
  apply (div_le_iff₀ (pow_pos T0 _)).mpr
  calc _=|t+t^2/2+t^3/3+log (1-t)|:=by rw [show log (1-t)+t+t^2/2+t^3/3=t+t^2/2+t^3/3+log (1-t) by ring]
    _≤t^4/(1-t):=H
    _=t/(1-t)*t^3:=by ring

theorem rem_limit:Tendsto rem (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have C:ContinuousAt (fun t:ℝ ↦t/(1-t)) 0:=by fun_prop (disch:=norm_num)
  have H:Tendsto (fun t:ℝ ↦t/(1-t)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have Z:∀ᶠt:ℝ in 𝓝[>] 0,0<t ∧t<1:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num: (0:ℝ)<1))] with t A B
    exact ⟨A,B⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using H.neg) H
  · filter_upwards [Z] with t T;exact (abs_le.mp (rem_bound T.1 T.2)).1
  · filter_upwards [Z] with t T;exact (abs_le.mp (rem_bound T.1 T.2)).2

def reg(t:ℝ):ℝ:=(2*t^4+t^3+5*t^2-9*t-5)/(12*(1-t))
def logCoeff(t:ℝ):ℝ:=(t-2)/(2*(1-t)^2)
def remCoeff(t:ℝ):ℝ:= -(1-t)*(t^2+t+2)/2
theorem small_identity{t:ℝ}(T0:0<t)(T1:t<1):
    closed t+log t=reg t+logCoeff t*(log t*t)+remCoeff t*rem t:=by
  unfold closed reg logCoeff remCoeff rem a1 w1
  field_simp [T0.ne',(sub_pos.mpr T1).ne'] <;>ring
theorem actual_OPE_limit:Tendsto (fun t:ℝ ↦closed t+log t) (𝓝[>] (0:ℝ)) (𝓝 (-5/12)):=by
  have R:ContinuousAt reg 0:=by unfold reg;fun_prop (disch:=norm_num)
  have L:ContinuousAt logCoeff 0:=by unfold logCoeff;fun_prop (disch:=norm_num)
  have M:ContinuousAt remCoeff 0:=by unfold remCoeff;fun_prop
  have R0:Tendsto reg (𝓝[>] (0:ℝ)) (𝓝 (-5/12)):=by
    simpa [reg] using R.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have L0:Tendsto logCoeff (𝓝[>] (0:ℝ)) (𝓝 (-1)):=by
    simpa [logCoeff] using L.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have M0:Tendsto remCoeff (𝓝[>] (0:ℝ)) (𝓝 (-1)):=by
    simpa [remCoeff] using M.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have Z:Tendsto (fun t:ℝ ↦log t*t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have E:∀ᶠt:ℝ in 𝓝[>] 0,0<t ∧t<1:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with t A B
    exact ⟨A,B⟩
  have T:= (R0.add (L0.mul Z)).add (M0.mul rem_limit)
  norm_num at T
  rw [neg_div]
  apply T.congr'
  filter_upwards [E] with t U
  exact (small_identity U.1 U.2).symm

#print axioms rem_limit
#print axioms actual_OPE_limit
end AdS5CFT4.Localization.DefectQuarticOPE
