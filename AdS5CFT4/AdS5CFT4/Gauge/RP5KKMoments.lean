import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic
/-! Exact convergent regulator moments for the true projected
IIB common total-energy trace. These are ordinary convergent
real sums for 0<y<1, not analytic continuation of ∑p.
Mathlib's geometric-power formula via falling factorials is
reused; descendant degeneracy is the actual choose(k+3,3). -/
noncomputable section
namespace AdS5CFT4.Gauge.RP5KK
open Real
def mom(j:ℕ)(t:ℝ):ℝ:=∑i∈Finset.range (j+1),
    (Nat.stirlingSecond j i:ℝ)*(i.factorial:ℝ)*t^i/(1-t)^(i+1)
theorem mom_hasSum {t:ℝ}(ht:‖t‖<1)(j:ℕ):
    HasSum (fun k:ℕ=>(k:ℝ)^j*t^k) (mom j t):=by
  exact hasSum_pow_mul_geometric_of_norm_lt_one j ht
def closed(j:Fin 6)(t:ℝ):ℝ:=
    if j=0 then 1/(1-t) else
    if j=1 then t/(1-t)^2 else
    if j=2 then t*(1+t)/(1-t)^3 else
    if j=3 then t*(1+4*t+t^2)/(1-t)^4 else
    if j=4 then t*(1+11*t+11*t^2+t^3)/(1-t)^5 else
      t*(1+26*t+66*t^2+26*t^3+t^4)/(1-t)^6
theorem mom_closed {t:ℝ}(ht:t<1)(j:Fin 6):mom j.val t=closed j t:=by
  have E:1-t≠0:=(sub_pos.mpr ht).ne'
  fin_cases j <;>norm_num [mom,closed,Finset.sum_range_succ,Nat.stirlingSecond] <;>
    field_simp [E] <;>ring
def desc(k:ℕ):ℝ:=((k+3).choose 3:ℕ)
theorem desc_hasSum {t:ℝ}(ht:‖t‖<1):
    HasSum (fun k:ℕ=>desc k*t^k) (1/(1-t)^4):=by
  exact hasSum_choose_mul_geometric_of_norm_lt_one 3 ht
theorem choose_first(k:ℕ):
    (k:ℝ)*desc k=4*(((k+4).choose 4:ℕ):ℝ)-4*desc k:=by
  have A:=Nat.choose_succ_right_eq (k+3) 3
  norm_num at A
  have Ac:((k+3).choose 4:ℝ)*4=((k+3).choose 3:ℝ)*(k:ℝ):=by exact_mod_cast A
  have B:=Nat.choose_succ_succ' (k+3) 3
  have Bc:((k+4).choose 4:ℝ)=((k+3).choose 3:ℝ)+((k+3).choose 4:ℝ):=by exact_mod_cast B
  unfold desc
  rw [Bc]
  linear_combination -Ac
theorem desc_first_hasSum {t:ℝ}(ht:‖t‖<1):
    HasSum (fun k:ℕ=>(k:ℝ)*desc k*t^k) (4*t/(1-t)^5):=by
  have A:=hasSum_choose_mul_geometric_of_norm_lt_one 4 ht
  have B:=desc_hasSum ht
  have C:HasSum (fun k:ℕ=>4*(((k+4).choose 4:ℕ):ℝ)*t^k-4*desc k*t^k)
      (4/(1-t)^5-4/(1-t)^4):=by
    convert (A.mul_left (4:ℝ)).sub (B.mul_left (4:ℝ)) using 1
    · funext k;norm_num;ring
    · ring
  have N:1-t≠0:=by
    intro E
    have T:t=1:=by linarith
    rw [T] at ht
    norm_num at ht
  have E:4/(1-t)^5-4/(1-t)^4=4*t/(1-t)^5:=by field_simp [N] <;>ring
  rw [E] at C
  convert C using 1
  funext k
  rw [choose_first]
  ring
#print axioms mom_hasSum
#print axioms mom_closed
#print axioms desc_hasSum
#print axioms desc_first_hasSum
end AdS5CFT4.Gauge.RP5KK
