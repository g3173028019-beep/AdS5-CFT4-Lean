import AdS5CFT4.Protected.GauginoThreeSpeciesTrace
import AdS5CFT4.Protected.PlanarTraceLimit
import Mathlib.GroupTheory.Perm.Fin
/-! Actual measured planar fixed-charge marked trace Gram. The two
marks have different Weyl spins; fix the first at site 0 and put the
second at any of the n+1 other sites. The only compatible maximally
looped sewing is the identity, and only for equal positions. This
explains the n+1 sum without assuming a planar spin-chain norm. -/
noncomputable section
namespace AdS5CFT4.Protected.Gaugino.ThreeSpecies
open AdS5CFT4.Protected AdS5CFT4.Protected.ColorLoops
open AdS4CFT3.M2AllRankTraceGram (TraceType)
open Equiv Finset Filter Complex
open scoped Topology Classical BigOperators
variable {n:ℕ}
def marked (r:Fin (n+1))(i:Fin (n+2)):Fin 3:=if i=0 then 1 else if i=r.succ then 2 else 0
lemma marked_one(r:Fin (n+1))(i:Fin (n+2)):marked r i=1↔i=0:=by
 unfold marked;split_ifs <;>simp_all
lemma marked_two(r:Fin (n+1))(i:Fin (n+2)):marked r i=2↔i=r.succ:=by
 unfold marked;split_ifs <;>simp_all [Ne.symm (Fin.succ_ne_zero r)]
lemma commute_fixed_zero(p:TraceType (n+2))(h:finRotate (n+2)*p=p*finRotate (n+2))(h0:p 0=0):p=1:=by
 have HC:Commute (finRotate (n+2)) p:=h
 apply Equiv.ext;intro i
 have E:(finRotate (n+2)).SameCycle 0 i:=isCycle_finRotate.sameCycle (by simp) (by simp)
 obtain ⟨m,H⟩:=E.exists_nat_pow_eq
 rw [←H]
 have J:=congrArg (fun e:TraceType (n+2)=>e 0) (HC.pow_left m).eq
 simpa [Equiv.Perm.mul_apply,h0] using J.symm
lemma matching_identity(r s:Fin (n+1))(p:TraceType (n+2)):
 marked s ∘ p=marked r ∧ loopPerm (finRotate (n+2)) (finRotate (n+2)) p=1↔p=1 ∧ r=s:=by
 constructor
 · rintro ⟨H,L⟩
   have H0:=congrFun H (0:Fin (n+2))
   have E:p 0=0:=(marked_one s _).mp (by simpa [marked] using H0)
   have P:=commute_fixed_zero p ((Planar.loop_one _ _ _).mp L) E
   subst p
   have T:=congrFun H r.succ
   have R:= (marked_two s r.succ).mp (by simpa [marked,Fin.succ_ne_zero] using T)
   exact ⟨rfl,Fin.succ_injective _ R⟩
 · rintro ⟨rfl,rfl⟩;simp [loopPerm]
private theorem color_power_limit(c d:ℕ)(h:c≤d):
 Tendsto (fun N:ℕ=>(N:ℂ)^c/(N:ℂ)^d) atTop (𝓝 (if c=d then 1 else 0)):=by
 by_cases he:c=d
 · subst d;rw [if_pos rfl]
   apply tendsto_const_nhds.congr'
   filter_upwards [eventually_ge_atTop 1] with N hN
   symm;exact div_self (pow_ne_zero _ (by exact_mod_cast (show N≠0 by omega)))
 · rw [if_neg he]
   have hk:d-c≠0:=by omega
   have step:=(tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℂ)).pow (d-c)
   apply (show Tendsto (fun N:ℕ=>((N:ℂ)⁻¹)^(d-c)) atTop (𝓝 0) by simpa [hk] using step).congr'
   filter_upwards [eventually_ge_atTop 1] with N hN
   have hz:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
   rw [inv_pow,eq_div_iff (pow_ne_zero _ hz),show d=d-c+c by omega]
   simp [Nat.add_sub_cancel,pow_add,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hz)]
def pairMetric(N:ℕ)(r s:Fin (n+1)):ℂ:=Gaussian.inner
 (operator (N:=N) (marked r) (finRotate (n+2))) (operator (marked s) (finRotate (n+2)))
theorem actual_marked_pair_limit(r s:Fin (n+1)):
 Tendsto (fun N:ℕ=>pairMetric N r s/(N:ℂ)^(n+2)) atTop (𝓝 (if r=s then 1 else 0)):=by
 have H(p:TraceType (n+2)):
  Tendsto (fun N:ℕ=>(if marked s ∘ p=marked r then (N:ℂ)^cycles (loopPerm (finRotate (n+2)) (finRotate (n+2)) p) else 0)/(N:ℂ)^(n+2))
    atTop (𝓝 (if marked s ∘ p=marked r ∧ loopPerm (finRotate (n+2)) (finRotate (n+2)) p=1 then 1 else 0)):=by
   by_cases E:marked s ∘ p=marked r
   · simpa [E,Planar.maximal_loops] using color_power_limit (cycles (loopPerm (finRotate (n+2)) (finRotate (n+2)) p)) (n+2) (Planar.cycles_le _)
   · simpa [E] using (tendsto_const_nhds: Tendsto (fun N:ℕ=>(0:ℂ)) atTop (𝓝 0))
 have Hsum:=tendsto_finsetSum (univ:Finset (TraceType (n+2))) (fun p _=>H p)
 by_cases h:r=s <;>simpa [pairMetric,measured_three_species,Finset.sum_div,matching_identity,h] using Hsum
def packetMetric(N:ℕ)(n:ℕ):ℂ:=∑r:Fin (n+1),∑s:Fin (n+1),pairMetric N r s
theorem measured_packet_limit(n:ℕ):
 Tendsto (fun N:ℕ=>packetMetric N n/(N:ℂ)^(n+2)) atTop (𝓝 ((n:ℂ)+1)):=by
 have L:=tendsto_finsetSum (univ:Finset (Fin (n+1))) (fun r _=>tendsto_finsetSum (univ:Finset (Fin (n+1))) (fun s _=>actual_marked_pair_limit r s))
 simpa [packetMetric,Finset.sum_div] using L
end AdS5CFT4.Protected.Gaugino.ThreeSpecies
#print axioms AdS5CFT4.Protected.Gaugino.ThreeSpecies.actual_marked_pair_limit
#print axioms AdS5CFT4.Protected.Gaugino.ThreeSpecies.measured_packet_limit
