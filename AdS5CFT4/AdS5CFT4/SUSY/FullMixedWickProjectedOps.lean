import AdS5CFT4.SUSY.FullMixedSUWordCut
import AdS5CFT4.SUSY.FullMixedWickRouting

/-! Both true SU-projected legs are measured; the adjoint of
a trace-free creator is its trace-free remover. The two
color projections contract to exactly the same SU covariance
by idempotence of the original trace-free matrix-unit map,
not by replacing projected entries with independent modes. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset Matrix BigOperators
open SL2Finite (Ix PE E)
open scoped Classical

def suRemove {K L N:ℕ}(p:MMode K L N):Op K L N:=
  ∑r:Ix N,PE (1/(N:ℂ)) p.2 r.1 r.2 • remove (p.1,r)

lemma PE_real_read {N:ℕ}(p r:Ix N):star (PE (1/(N:ℂ)) p r.1 r.2)=
    PE (1/(N:ℂ)) p r.1 r.2:=by
  have e (i j:Fin N):star (E p i j:ℂ)=E p i j:=by
    rcases p with ⟨a,b⟩
    by_cases A:a=i <;>by_cases B:b=j <;>simp [E,Matrix.single,A,B,eq_comm]
  have d:star (Matrix.trace (E p:Matrix (Fin N) (Fin N) ℂ))=
      Matrix.trace (E p:Matrix (Fin N) (Fin N) ℂ):=by
    change (starRingEnd ℂ) (∑i:Fin N,E p i i)=_
    rw [map_sum]
    simp only [starRingEnd_apply,e,Matrix.trace,Matrix.diag]
  have I:star ((1:Matrix (Fin N) (Fin N) ℂ) r.1 r.2)=
    (1:Matrix (Fin N) (Fin N) ℂ) r.1 r.2:=by
    by_cases H:r.1=r.2 <;>simp [Matrix.one_apply,H]
  unfold PE
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,star_sub,star_mul,e,d,I,
    star_div₀,star_one,star_natCast]
  ring

theorem su_mode_adjoint {K L N:ℕ}(p:MMode K L N):
    Adj (suCreator p.1 p.2) (suRemove p):=by
  unfold suCreator projectedMode modeLinear suRemove
  change Adj (∑r:Ix N,PE (1/(N:ℂ)) p.2 r.1 r.2 • create (p.1,r)) _
  apply Adj_sum
  intro r _
  simpa only [PE_real_read] using Adj_smul (mode_adjoint (p.1,r))
    (PE (1/(N:ℂ)) p.2 r.1 r.2)

def projectedPair {K L N:ℕ}(p q:MMode K L N):ℂ:=
  ∑r:Ix N,PE (1/(N:ℂ)) p.2 r.1 r.2*suDelta (p.1,r) q

theorem projectedMetric_read {K L N:ℕ}(hN:0<N)(p q:MMode K L N):
    projectedPair p q=suDelta p q:=by
  rcases p with ⟨a,p⟩
  rcases q with ⟨b,q⟩
  by_cases H:a=b
  · subst b
    simp only [projectedPair,suDelta_read,if_pos rfl]
    change projectedMode (1/(N:ℂ)) (fun r:Ix N=>PE (1/(N:ℂ)) q r.1 r.2) p=_
    rw [mode_project_read]
    have Z:modeLinear (fun r:Ix N=>PE (1/(N:ℂ)) q r.1 r.2) 1=0:=by
      change (∑r:Ix N,(1:Matrix (Fin N) (Fin N) ℂ) r.1 r.2 *
        PE (1/(N:ℂ)) q r.1 r.2)=0
      rw [←trace_free_unit hN q]
      simp [Fintype.sum_prod_type,Matrix.one_apply,Matrix.trace,Matrix.diag,ite_mul]
    rw [Z,smul_zero,sub_zero]
    simp
  · simp [projectedPair,suDelta_read,H]

theorem actual_projectedCAR {K L N:ℕ}(hN:0<N)(p q:MMode K L N)(v:Mix K L N):
    suRemove p (suCreator q.1 q.2 v)=suDelta p q • v+
      koszul p.1 q.1 • suCreator q.1 q.2 (suRemove p v):=by
  rw [←projectedMetric_read hN p q]
  unfold suRemove projectedPair
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,actual_suCAR,
    smul_add,smul_smul,Finset.sum_add_distrib,sum_smul,map_sum,map_smul,smul_sum]
  congr 1
  apply sum_congr rfl
  intro r _
  rw [mul_comm]

lemma projected_remove_vac {K L N:ℕ}(p:MMode K L N):
    suRemove p (vacuum K L N)=0:=by
  simp [suRemove,LinearMap.sum_apply,LinearMap.smul_apply,remove_vac]

#print axioms su_mode_adjoint
#print axioms projectedMetric_read
#print axioms actual_projectedCAR
end AdS5CFT4.SUSY.FullMixed
