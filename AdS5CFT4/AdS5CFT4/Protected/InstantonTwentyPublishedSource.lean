import AdS5CFT4.Protected.InstantonTwentyPoleAndMoment
/-! Restore only the explicitly displayed unnormalized SU(2)
semiclassical measure factor of BGKR hep-th/9807033v3 Eq.34.
It is a literature input, not a fresh absolute collective-coordinate
normalization calculation. The gYM^8 e^{-8π²/g²+iθ} fugacity remains
a common multiplicative factor. -/
noncomputable section
namespace AdS5CFT4.Protected.InstantonTwentyOPE
open Real Filter Set
open scoped Topology

def bgkrWeight:ℝ:=3^4/(2^27*π^10)
def publishedLog:ℝ:= -(27/(7*2^29*π^8))
theorem weight_times_coefficient:
 bgkrWeight*(-(π^2/84))=publishedLog:=by
 unfold bgkrWeight publishedLog
 field_simp [Real.pi_ne_zero]
 ring

theorem neutral_published_log:
 Tendsto (fun u:ℝ=>bgkrWeight*(neutral u 1/(u^2*log u))) (𝓝[>] 0)
  (𝓝 publishedLog):=by
 have H:=neutral_log.const_mul bgkrWeight
 rw [weight_times_coefficient] at H
 exact H
theorem charged_published_log:
 Tendsto (fun u:ℝ=>bgkrWeight*(charged u 1/(u^4*log u))) (𝓝[>] 0)
  (𝓝 publishedLog):=by
 have H:=charged_log.const_mul bgkrWeight
 rw [weight_times_coefficient] at H
 exact H

#print axioms neutral_published_log
#print axioms charged_published_log
end AdS5CFT4.Protected.InstantonTwentyOPE
