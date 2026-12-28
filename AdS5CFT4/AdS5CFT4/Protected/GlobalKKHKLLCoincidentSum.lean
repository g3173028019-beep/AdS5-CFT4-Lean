import AdS5CFT4.Protected.GlobalKKHKLLFourier
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
noncomputable section
namespace AdS5CFT4.Protected.GlobalKKHKLL
open Real Filter
open scoped Topology

def kkWeight(k:ℕ):ℝ:=((k:ℝ)+1)*((k:ℝ)+2)^2*((k+3).choose 3:ℝ)
lemma choose3(k:ℕ):6*((k+3).choose 3:ℝ)=((k:ℝ)+1)*(k+2)*(k+3):=by
 have E:=congrArg (fun n:ℕ=>(n:ℝ)) (Nat.ascFactorial_eq_factorial_mul_choose k 3)
 norm_num [Nat.ascFactorial_succ,Nat.factorial] at E;push_cast at E;linear_combination -E
lemma choose4(k:ℕ):24*((k+4).choose 4:ℝ)=((k:ℝ)+1)*(k+2)*(k+3)*(k+4):=by
 have E:=congrArg (fun n:ℕ=>(n:ℝ)) (Nat.ascFactorial_eq_factorial_mul_choose k 4)
 norm_num [Nat.ascFactorial_succ,Nat.factorial] at E;push_cast at E;linear_combination -E
lemma choose5(k:ℕ):120*((k+5).choose 5:ℝ)=((k:ℝ)+1)*(k+2)*(k+3)*(k+4)*(k+5):=by
 have E:=congrArg (fun n:ℕ=>(n:ℝ)) (Nat.ascFactorial_eq_factorial_mul_choose k 5)
 norm_num [Nat.ascFactorial_succ,Nat.factorial] at E;push_cast at E;linear_combination -E
lemma choose6(k:ℕ):720*((k+6).choose 6:ℝ)=((k:ℝ)+1)*(k+2)*(k+3)*(k+4)*(k+5)*(k+6):=by
 have E:=congrArg (fun n:ℕ=>(n:ℝ)) (Nat.ascFactorial_eq_factorial_mul_choose k 6)
 norm_num [Nat.ascFactorial_succ,Nat.factorial] at E;push_cast at E;linear_combination -E
lemma measured_weight(k:ℕ):kkWeight k=120*((k+6).choose 6:ℝ)-200*((k+5).choose 5:ℝ)+96*((k+4).choose 4:ℝ)-12*((k+3).choose 3:ℝ):=by
 unfold kkWeight
 linear_combination ((((k:ℝ)+1)*((k:ℝ)+2)^2+12)/6)*choose3 k-4*choose4 k+(5/3:ℝ)*choose5 k-(1/6:ℝ)*choose6 k
/-- Actual convergent scalar angular diagonal layer sum, not a formal differentiated divergent sum. -/
theorem actual_weight_series{z:ℝ}(h:‖z‖<1):HasSum (fun k:ℕ=>kkWeight k*z^k) (4*(1+11*z+15*z^2+3*z^3)/(1-z)^7):=by
 have A:=(hasSum_choose_mul_geometric_of_norm_lt_one 6 h).mul_left (120:ℝ)
 have B:=(hasSum_choose_mul_geometric_of_norm_lt_one 5 h).mul_left (200:ℝ)
 have C:=(hasSum_choose_mul_geometric_of_norm_lt_one 4 h).mul_left (96:ℝ)
 have D:=(hasSum_choose_mul_geometric_of_norm_lt_one 3 h).mul_left (12:ℝ)
 have E:=(A.sub B).add C |>.sub D
 convert E using 1
 · funext k;rw [measured_weight];ring
 · have N:1-z≠0:=by
    intro H
    have Z:z=1:=by linarith
    rw [Z] at h
    norm_num at h
   field_simp [N];ring
/-- Historical actual S⁵ addition-kernel diagonal, independently measured from the zonal projector. -/
def diag(k:ℕ):ℝ:=((k:ℝ)+2)*((k+3).choose 3:ℝ)/(2*π^3)
def regulated(a t:ℝ)(k:ℕ):ℝ:=a^k*kernelScale k*cos t^k*log (cos t)*diag k
lemma physical_term(a t:ℝ)(k:ℕ):regulated a t k= -(log (cos t))/π^4*kkWeight k*(2*a*cos t)^k:=by
 unfold regulated kernelScale diag kkWeight
 rw [pow_succ (2:ℝ) k,mul_pow,mul_pow]
 field_simp [pi_ne_zero] <;>ring
/-- Actual coincident internal kernel with convergent angular regulator. -/
theorem actual_regulated{a t:ℝ}(h:‖2*a*cos t‖<1):HasSum (regulated a t) (-(log (cos t))/π^4*(4*(1+11*(2*a*cos t)+15*(2*a*cos t)^2+3*(2*a*cos t)^3)/(1-2*a*cos t)^7)):=by
 have S:=(actual_weight_series h).mul_left (-(log (cos t))/π^4)
 convert S using 1
 · funext k;rw [physical_term];ring

/-- Sharp seventh order pole on the real Abel approach. -/
theorem pole_coefficient:Tendsto (fun z:ℝ=>(1-z)^7*(∑'k:ℕ,kkWeight k*z^k)) (𝓝[<]1) (𝓝 120):=by
 have C:Continuous (fun z:ℝ=>4*(1+11*z+15*z^2+3*z^3)):=by fun_prop
 have P:Tendsto (fun z:ℝ=>4*(1+11*z+15*z^2+3*z^3)) (𝓝[<]1) (𝓝 120):=by
  have T: Tendsto (fun z:ℝ=>4*(1+11*z+15*z^2+3*z^3)) (𝓝[<]1) (𝓝 (4*(1+11*(1:ℝ)+15*1^2+3*1^3))):=(C.continuousAt (x:=1)).tendsto.mono_left nhdsWithin_le_nhds
  convert T using 1 <;>norm_num
 apply P.congr'
 filter_upwards [(eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz h1
 have H:‖z‖<1:=by rw [Real.norm_eq_abs,abs_of_pos hz];exact h1
 have Z:z<1:=h1
 rw [(actual_weight_series H).tsum_eq];field_simp [(sub_pos.mpr Z).ne'] <;>ring
lemma weight_lower(k:ℕ):4≤kkWeight k:=by
 have C:1≤((k+3).choose 3:ℝ):=by exact_mod_cast (Nat.choose_pos (by omega:3≤k+3))
 unfold kkWeight
 calc
  _=(1:ℝ)*2^2*1:=by norm_num
  _≤_:=by gcongr <;>linarith [show (0:ℝ)≤k by positivity]
theorem actual_not_summable{z:ℝ}(hz:1≤z):¬Summable (fun k:ℕ=>kkWeight k*z^k):=by
 intro S
 have E:∀ᶠk:ℕ in atTop,kkWeight k*z^k<2:=S.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num: (0:ℝ)<2))
 obtain ⟨k,hk⟩:=E.exists
 have B:4≤kkWeight k*z^k:=(weight_lower k).trans (by simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hz) (show 0≤kkWeight k by linarith [weight_lower k]))
 linarith
/-- At internal coincidence, the unregulated all-KK pointwise kernel sum fails in this open time window. -/
theorem actual_unregulated_obstruction{t:ℝ}(h:1/2≤cos t)(h1:cos t<1):¬Summable (regulated 1 t):=by
 let c:ℝ:= -(log (cos t))/π^4
 have C:c≠0:=by unfold c;exact div_ne_zero (neg_ne_zero.mpr (log_neg (by linarith) h1).ne) (pow_ne_zero _ pi_ne_zero)
 intro S
 have A:Summable (fun k:ℕ=>kkWeight k*(2*cos t)^k):=by
  apply (S.mul_left c⁻¹).congr
  intro k;rw [physical_term, mul_one]
  change c⁻¹*(c*kkWeight k*(2*cos t)^k)=_
  field_simp [C]
 exact actual_not_summable (by linarith:1≤2*cos t) A
#print axioms actual_weight_series
#print axioms actual_regulated
#print axioms pole_coefficient
#print axioms actual_unregulated_obstruction
end AdS5CFT4.Protected.GlobalKKHKLL
