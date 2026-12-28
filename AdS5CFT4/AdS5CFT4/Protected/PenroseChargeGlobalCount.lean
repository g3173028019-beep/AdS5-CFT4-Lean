import AdS5CFT4.Protected.PenroseChargePhysicalRank
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
namespace AdS5CFT4.Protected.PenroseCharge
open Finset
/-- Original global AdS radial n, angular l with l+2n=m and S³ scalar multiplicity (l+1)^2. -/
def orbitalCount(m:ℕ):ℕ:=∑n∈range (m/2+1),(m-2*n+1)^2
lemma orbital_recurrence(m:ℕ):orbitalCount (m+2)=(m+3)^2+orbitalCount m:=by
 unfold orbitalCount
 rw [show (m+2)/2+1=m/2+1+1 by omega,sum_range_succ']
 rw [show m+2-2*0+1=m+3 by omega,add_comm]
 congr 1
 apply sum_congr rfl;intro n _;congr 1;omega
lemma choose_gap(m:ℕ):(m+5).choose 3=(m+3).choose 3+(m+3)^2:=by
 have H:(m+5).choose 3=(m+4).choose 2+(m+4).choose 3:=Nat.choose_succ_succ _ _
 have K:(m+4).choose 3=(m+3).choose 2+(m+3).choose 3:=Nat.choose_succ_succ _ _
 rw [H,K]
 have A:=Nat.two_mul_choose_two (m+4)
 have B:=Nat.two_mul_choose_two (m+3)
 rw [show m+4-1=m+3 by omega] at A
 rw [show m+3-1=m+2 by omega] at B
 nlinarith only [A,B]
theorem actual_orbital_count(m:ℕ):orbitalCount m=(m+3).choose 3:=by
 induction m using Nat.twoStepInduction with
 | zero=>norm_num [orbitalCount]
 | one=>norm_num [orbitalCount]
 | more m ih _=>rw [orbital_recurrence,ih,show m+2+3=m+5 by omega,choose_gap,add_comm]
def fixedWeight(J:ℕ)(q:ℝ)(p:ℕ×ℕ):ℝ:=
 (Module.finrank ℂ (angularSpace J p.1):ℝ)*(orbitalCount p.2:ℝ)*q^(p.1+p.2+4)
lemma realPair {f g:ℕ→ℝ}{a b:ℝ}(hf:HasSum f a)(hg:HasSum g b):HasSum (fun p:ℕ×ℕ=>f p.1*g p.2) (a*b):=by
 have H:=(summable_mul_of_summable_norm hf.summable.norm hg.summable.norm).hasSum
 rw [←tsum_mul_tsum_of_summable_norm hf.summable.norm hg.summable.norm,hf.tsum_eq,hg.tsum_eq] at H
 exact H
/-- Exact scalar single-particle Boltzmann trace at any nonnegative fixed R charge,
where Δ-J=4+r and actual global KG excitation l+2n=m. -/
theorem actual_fixed_R_trace(J:ℕ){q:ℝ}(hq:‖q‖<1):HasSum (fixedWeight J q) (q^4/(1-q)^8):=by
 have H:HasSum (fun r:ℕ=>((r+3).choose 3:ℝ)*q^r) (1/(1-q)^4):=hasSum_choose_mul_geometric_of_norm_lt_one 3 hq
 have A:=(realPair H H).mul_left (q^4)
 convert A using 1
 · funext p;unfold fixedWeight;rw [actual_assembled_rank,actual_orbital_count,pow_add,pow_add];ring
 · have Hq:1-q≠0:=by rw [Real.norm_eq_abs] at hq; exact sub_ne_zero.mpr (by intro e;rw [←e,abs_one] at hq; linarith)
   field_simp [Hq] <;>ring
/-- Independent exact eight-transverse positive oscillator occupation trace. -/
theorem actual_eight_trace{q:ℝ}(hq:‖q‖<1):HasSum (fun s:ℕ=>((s+7).choose 7:ℝ)*q^(s+4)) (q^4/(1-q)^8):=by
 have H:HasSum (fun s:ℕ=>((s+7).choose 7:ℝ)*q^s) (1/(1-q)^8):=hasSum_choose_mul_geometric_of_norm_lt_one 7 hq
 convert H.mul_left (q^4) using 1
 · funext s;rw [pow_add];ring
 · ring
#print axioms actual_orbital_count
#print axioms actual_fixed_R_trace
#print axioms actual_eight_trace
end AdS5CFT4.Protected.PenroseCharge
