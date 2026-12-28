import AdS5CFT4.Localization.ReplicaEinstein
import AdS5CFT4.Localization.ReplicaString
import AdS5CFT4.Localization.QuarkSphereWard
/-! # Holographic spherical defect entropy and the unequal-replica probe
SU versus U differ at finite rank and normalized/unnormalized traces
differ by log N. Here the rank limit precedes strong coupling. The log
correction is from the gauge side; only √λ/3 is obtained by classical F1. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.QuarkReplicaMatch
open ReplicaBlackHole ReplicaString QuarkSphereWard
def renyi (u n : ℝ) := (logReplica u n-n*logReplica u 1)/(1-n)
def regular (u n : ℝ) := 2*n*u/(√(1+8*n^2)+4*n-1)
theorem renyi_exact {n : ℝ} (n0 : 0<n) (ne : n≠1) (u : ℝ) : renyi u n=regular u n := by
  have s:=sq_sqrt (show 0≤1+8*n^2 by positivity)
  have h : 1≤√(1+8*n^2) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg n])
  have d : √(1+8*n^2)+4*n-1≠0 := by linarith
  unfold renyi regular;rw [logReplica,logReplica,one];unfold H
  generalize E : √(1+8*n^2)=w at s h d ⊢
  rw [div_eq_div_iff (sub_ne_zero.mpr ne.symm) d]
  field_simp [n0.ne'];nlinarith only [congrArg (fun y : ℝ ↦ u*y) s]
theorem replica_limit (u : ℝ) : Tendsto (renyi u) (𝓝[≠] (1:ℝ)) (𝓝 (entropy u)) := by
  have C : ContinuousAt (regular u) 1 := by unfold regular;fun_prop (disch:=norm_num)
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:={(1:ℝ)}ᶜ))
  rw [sphere,show regular u 1=u/3 by norm_num [regular];ring] at *
  apply T.congr';filter_upwards [self_mem_nhdsWithin,(lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with n hn n0
  exact (renyi_exact n0 (by simpa using hn) u).symm
theorem actual_strong :
    Tendsto (fun l : ℝ ↦S (fun t ↦besselRatio (t/4)) l-entropy (√l)+(3/4)*log l) atTop
      (𝓝 (1+log (√(2/π)))) := by simpa only [sphere] using strong
theorem leading :
    Tendsto (fun l : ℝ ↦S (fun t ↦besselRatio (t/4)) l/√l) atTop (𝓝 (1/3)) := by
  have A:=strong.div_atTop Real.tendsto_sqrt_atTop
  have B:=((isLittleO_log_rpow_atTop (by norm_num : 0<(1/2:ℝ))).tendsto_div_nhds_zero).const_mul (3/4:ℝ)
  simp only [←Real.sqrt_eq_rpow,mul_zero] at B
  have C:=(A.sub B).add_const (1/3:ℝ)
  simp only [zero_sub,neg_zero,zero_add] at C
  apply C.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl;field_simp [(sqrt_pos.mpr hl).ne'] <;>ring
#print axioms actual_strong
#print axioms replica_limit
end AdS5CFT4.Localization.QuarkReplicaMatch


