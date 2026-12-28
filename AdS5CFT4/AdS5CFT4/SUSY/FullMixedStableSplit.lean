import AdS5CFT4.SUSY.FullMixedStableRecovery
import AdS5CFT4.SUSY.FullMixedPlanarExpansion
import Mathlib.Tactic.Module
/-! On the true stable-rank graded SU trace quotient, the
planar and nonplanar maps separately descend. The rank-free
kernel permits comparison at two different physical integer
ranks, where the original H₂ is already verified. Subtracting
these two true actions isolates the nonplanar term. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open scoped Classical BigOperators
def stableKernel (K L m:ℕ):Submodule ℂ (TraceCoord K L m):=
  traceKernel K L (m+2) m
abbrev StableQuot (K L m:ℕ):=TraceCoord K L m ⧸ stableKernel K L m

theorem stable_kernel_eq {K L N m:ℕ}(h:m+2≤N):
    traceKernel K L N m=stableKernel K L m:=by
  ext v
  change traceSynthesis (N:=N) v=0↔traceSynthesis (N:=m+2) v=0
  exact stable_kernel_rank_free h le_rfl v

lemma relation_transfer {K L N m:ℕ}(h:m+2≤N)(v:TraceCoord K L m)
    (H:v∈stableKernel K L m):traceSynthesis (N:=N) v=0:=by
  change v∈traceKernel K L N m
  rwa [stable_kernel_eq h]
lemma physical_coordinate_rel {K L N m:ℕ}(r:m+2≤N)(h:LPair K L→LPair K L→ℂ)
    (v:TraceCoord K L m)(H:v∈stableKernel K L m):
    coordinateH N h v∈stableKernel K L m:=by
  have H0:traceSynthesis (N:=N) v=0:=relation_transfer r v H
  have E:traceSynthesis (N:=N) (coordinateH N h v)=0:=coordinate_kernel_stable h v H0
  have J:coordinateH N h v∈traceKernel K L N m:=E
  rwa [stable_kernel_eq r] at J

theorem independent_split_invariance {K L m:ℕ}(h:LPair K L→LPair K L→ℂ)
    (v:TraceCoord K L m)(H:v∈stableKernel K L m):
    planarH h v∈stableKernel K L m∧nonplanarH h v∈stableKernel K L m:=by
  let P:=traceSynthesis (N:=m+2) (planarH h v)
  let Q:=traceSynthesis (N:=m+2) (nonplanarH h v)
  let a:ℂ:=((m+2:ℕ):ℂ)⁻¹
  let b:ℂ:=((m+3:ℕ):ℂ)⁻¹
  have A:P+a • Q=0:=by
    have T:=physical_coordinate_rel (N:=m+2) le_rfl h v H
    change traceSynthesis (N:=m+2) (coordinateH (m+2) h v)=0 at T
    rw [coordinate_exact_largeN (by omega),LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul] at T
    exact T
  have B:P+b • Q=0:=by
    have T:=physical_coordinate_rel (N:=m+3) (by omega) h v H
    change traceSynthesis (N:=m+2) (coordinateH (m+3) h v)=0 at T
    rw [coordinate_exact_largeN (by omega),LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul] at T
    exact T
  have E:(a-b) • Q=0:=by
    calc
      _=(P+a • Q)-(P+b • Q):=by module
      _=0:=by rw [A,B,sub_zero]
  have D:a-b≠0:=by
    intro Z
    have T:=sub_eq_zero.mp Z
    have J:((m+2:ℕ):ℂ)=((m+3:ℕ):ℂ):=inv_injective T
    have C:(m+2:ℕ)=m+3:=by exact_mod_cast J
    omega
  have Q0:Q=0:=(smul_eq_zero.mp E).resolve_left D
  rw [Q0,smul_zero,add_zero] at A
  exact ⟨A,Q0⟩

def stablePlanarH {K L m:ℕ}(h:LPair K L→LPair K L→ℂ):Module.End ℂ (StableQuot K L m):=
  (stableKernel K L m).mapQ (stableKernel K L m) (planarH h)
    (fun v H=>(independent_split_invariance h v H).1)
def stableNonplanarH {K L m:ℕ}(h:LPair K L→LPair K L→ℂ):Module.End ℂ (StableQuot K L m):=
  (stableKernel K L m).mapQ (stableKernel K L m) (nonplanarH h)
    (fun v H=>(independent_split_invariance h v H).2)
def stableReadAt {K L N m:ℕ}(h:m+2≤N):StableQuot K L m→ₗ[ℂ]Mix K L N:=
  (stableKernel K L m).liftQ traceSynthesis (fun v H=>relation_transfer h v H)

lemma stable_read_mk {K L N m:ℕ}(h:m+2≤N)(v:TraceCoord K L m):
    stableReadAt h ((stableKernel K L m).mkQ v)=traceSynthesis (N:=N) v:=rfl

theorem stable_read_injective {K L N m:ℕ}(h:m+2≤N):
    Function.Injective (stableReadAt (K:=K) (L:=L) h):=by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro v H
  obtain ⟨w,rfl⟩:∃w,(stableKernel K L m).mkQ w=v:=(stableKernel K L m).mkQ_surjective v
  change stableReadAt h ((stableKernel K L m).mkQ w)=0 at H
  rw [stable_read_mk] at H
  change w∈LinearMap.ker (stableKernel K L m).mkQ
  rw [Submodule.ker_mkQ,←stable_kernel_eq h]
  exact H

theorem actual_stable_rank_action {K L N m:ℕ}(r:m+2≤N)(h:LPair K L→LPair K L→ℂ)
    (v:StableQuot K L m):
    stableReadAt r (stablePlanarH h v+(N:ℂ)⁻¹ • stableNonplanarH h v)=H h (stableReadAt r v):=by
  obtain ⟨w,rfl⟩:∃w,(stableKernel K L m).mkQ w=v:=(stableKernel K L m).mkQ_surjective v
  change stableReadAt r ((stableKernel K L m).mkQ (planarH h w)+
    (N:ℂ)⁻¹ • (stableKernel K L m).mkQ (nonplanarH h w))=_
  simp only [map_add,map_smul,stable_read_mk]
  exact (actual_H_exact_largeN (by omega) h w).symm

#print axioms independent_split_invariance
#print axioms stable_read_injective
#print axioms actual_stable_rank_action
end AdS5CFT4.SUSY.FullMixed
