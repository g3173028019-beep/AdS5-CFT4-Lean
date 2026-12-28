import AdS5CFT4.Protected.InstantonTwentyOPEChannels
import AdS5CFT4.Protected.GlobalQuarticContactDictionary
/-! True real parameter integral at V=1, not a prescribed
Mellin residue. The first logarithm occurs at different powers
in the two standard physical OPE prefactors. -/
noncomputable section
namespace AdS5CFT4.Protected.InstantonTwentyOPE
open Real MeasureTheory Filter Set
open AdS5CFT4.Protected.Witten.Contact.Four.Mellin
open scoped Topology

theorem raw_D_log:
 Tendsto (fun u:ℝ=>contactProfile 4 u 1/(-log u)) (𝓝[>] 0)
  (𝓝 (π^2/84)):=by
 convert AdS5CFT4.Protected.GlobalQuartic.actual_D_log 3 (by norm_num) using 1 <;>norm_num

theorem physical_power_log(k:ℕ):
 Tendsto (fun u:ℝ=>u^k*contactProfile 4 u 1/(u^k*log u)) (𝓝[>] 0)
   (𝓝 (-(π^2/84))):=by
 have H:Tendsto (fun u:ℝ=> -(contactProfile 4 u 1/(-log u))) (𝓝[>] 0) (𝓝 (-(π^2/84))):=raw_D_log.neg
 refine H.congr' ?_
 filter_upwards [self_mem_nhdsWithin, (show Iio (1:ℝ)∈𝓝[>] (0:ℝ) from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num)))] with u hu hu'
 have hU:0<u:=hu
 have L:log u≠0:=(log_neg hU hu').ne
 field_simp [pow_ne_zero k hU.ne',L]

theorem neutral_log:
 Tendsto (fun u:ℝ=>neutral u 1/(u^2*log u)) (𝓝[>] 0)
   (𝓝 (-(π^2/84))):=physical_power_log 2
theorem charged_log:
 Tendsto (fun u:ℝ=>charged u 1/(u^4*log u)) (𝓝[>] 0)
   (𝓝 (-(π^2/84))):=physical_power_log 4

/-- Every strictly lower power has zero coefficient even after
division by its actual OPE power. This is a pointwise analytic
short-distance limit of the measured contact integral. -/
theorem lower_power_absence(k j:ℕ)(H:j<k):
 Tendsto (fun u:ℝ=>u^k*contactProfile 4 u 1/u^j) (𝓝[>] 0) (𝓝 0):=by
 have P:0<((k-j:ℕ):ℝ):=by exact_mod_cast Nat.sub_pos_of_lt H
 have L:Tendsto (fun u:ℝ=> -log u*u^(k-j)) (𝓝[>] 0) (𝓝 0):=by
   simpa [Real.rpow_natCast,neg_mul] using (tendsto_log_mul_rpow_nhdsGT_zero P).neg
 have S:=raw_D_log.mul L
 rw [mul_zero] at S
 refine S.congr' ?_
 filter_upwards [self_mem_nhdsWithin,(show Iio (1:ℝ)∈𝓝[>] (0:ℝ) from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num)))] with u hu hu'
 have hU:0<u:=hu
 have Hk:u^k=u^j*u^(k-j):=by rw [←pow_add];congr 1;omega
 rw [Hk]
 field_simp [pow_ne_zero j hU.ne',(log_neg hU hu').ne] <;>ring

theorem neutral_no_lower(j:ℕ)(H:j<2):
 Tendsto (fun u:ℝ=>neutral u 1/u^j) (𝓝[>] 0) (𝓝 0):=lower_power_absence 2 j H
theorem charged_no_lower(j:ℕ)(H:j<4):
 Tendsto (fun u:ℝ=>charged u 1/u^j) (𝓝[>] 0) (𝓝 0):=lower_power_absence 4 j H

#print axioms raw_D_log
#print axioms neutral_log
#print axioms charged_log
#print axioms lower_power_absence
end AdS5CFT4.Protected.InstantonTwentyOPE
