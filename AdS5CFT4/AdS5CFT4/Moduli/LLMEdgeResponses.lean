import AdS5CFT4.Moduli.LLMTraceHops
import AdS5CFT4.Moduli.LLMTraceOscillator
import AdS5CFT4.Moduli.LLMFermionDroplet
/-! Oscillator strength resolved over every boundary of an arbitrary
occupied finite set. Interior blocked pairs cancel *exactly*. Their
remaining signed strengths for windings 1,2 are separately calculated
from the original gauge Gaussian and its actual adjoint, including
finite N, holes, and excited states. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Edge
open Real Ginibre MeasureTheory Finset
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS5CFT4.Protected
open TraceSplit (tr lap centerDeriv)
open scoped BigOperators
def plusStrength(S:Finset ℕ)(k:ℕ):ℝ:=∑n∈S,if n+k∈S then 0 else upWeight n k
def minusStrength(S:Finset ℕ)(k:ℕ):ℝ:=∑n∈S,if k≤n ∧ n-k∉S then upWeight (n-k) k else 0
def falling(n k:ℕ):ℝ:=if k≤n then upWeight (n-k) k else 0

theorem blocked(S:Finset ℕ)(k:ℕ):
    (∑p∈S,if p+k∈S then upWeight p k else 0)=
      ∑q∈S,if k≤q ∧ q-k∈S then upWeight (q-k) k else 0:=by
  classical
  have line(p:ℕ):(∑q∈S,if p+k=q then upWeight p k else 0)=if p+k∈S then upWeight p k else 0:=by simp
  simp_rw [←line];rw [sum_comm];apply sum_congr rfl;intro q _
  by_cases h:k≤q ∧ q-k∈S
  · rw [if_pos h,Finset.sum_eq_single_of_mem (q-k) h.2 (fun j _ ne↦if_neg (by omega))]
    rw [if_pos (by omega)]
  · rw [if_neg h];apply sum_eq_zero;intro p hp;rw [if_neg];intro e;subst q;exact h ⟨by omega,by simpa⟩
theorem cancel_blocked(S:Finset ℕ)(k:ℕ):
    plusStrength S k-minusStrength S k=∑n∈S,(upWeight n k-falling n k):=by
  let A:=∑p∈S,if p+k∈S then upWeight p k else 0
  let B:=∑q∈S,if k≤q ∧ q-k∈S then upWeight (q-k) k else 0
  have eq:A=B:=blocked S k
  have a:plusStrength S k+A=∑p∈S,upWeight p k:=by
    unfold plusStrength A;rw [←sum_add_distrib];apply sum_congr rfl;intro p _;split_ifs <;>simp
  have b:minusStrength S k+B=∑q∈S,falling q k:=by
    unfold minusStrength B;rw [←sum_add_distrib];apply sum_congr rfl;intro q _
    by_cases left:k≤q <;>by_cases right:q-k∈S <;>simp [left,right,falling]
  rw [sum_sub_distrib];linarith
theorem unit_diff(n:ℕ):upWeight n 1-falling n 1=1:=by
  cases n with
  | zero=>norm_num [upWeight,falling]
  | succ n=>simp [upWeight,falling,Nat.factorial_succ];field_simp <;>ring
theorem double_diff(n:ℕ):upWeight n 2-falling n 2=4*n+2:=by
  cases n with
  | zero=>norm_num [upWeight,falling]
  | succ n=>
    cases n with
    | zero=>norm_num [upWeight,falling]
    | succ n=>simp [upWeight,falling,Nat.factorial_succ];field_simp <;>ring
theorem all_edges(N:ℕ)(m:GNO N):
    let S:=univ.image (fill m).val
    plusStrength S 1-minusStrength S 1=N ∧
    plusStrength S 2-minusStrength S 2=4*(boxes m:ℝ)+2*(N:ℝ)^2:=by
  dsimp only
  have inj:Function.Injective (fill m).val:=(fill m).property.injective
  have card:(univ.image (fill m).val).card=N:=by simp [card_image_of_injective _ inj]
  constructor
  · rw [cancel_blocked];simp [unit_diff,card]
  · rw [cancel_blocked];simp only [double_diff,sum_add_distrib,←mul_sum,sum_const,card,nsmul_eq_mul]
    rw [sum_image (fun a _ b _ e↦inj e)]
    have mom:(∑i:Fin N,((fill m).val i:ℝ))=(boxes m:ℝ)+(staircase N:ℝ):=by exact_mod_cast sum_occupied m
    rw [mom];linear_combination 2*sea_real N

theorem independent_responses {N:ℕ}(m:GNO N):
    let S:=univ.image (fill m).val
    let F:=field m
    Gaussian.inner (tr N 1*F) (tr N 1*F)-Gaussian.inner (centerDeriv F) (centerDeriv F)=
        ((plusStrength S 1-minusStrength S 1:ℝ):ℂ)*Gaussian.inner F F ∧
    Gaussian.inner (tr N 2*F) (tr N 2*F)-Gaussian.inner (lap F) (lap F)=
        ((plusStrength S 2-minusStrength S 2:ℝ):ℂ)*Gaussian.inner F F:=by
  dsimp only
  obtain ⟨one,two⟩:=all_edges N m
  have p:(field m).IsHomogeneous (boxes m):=AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation.actual_operator_homogeneous _
  rw [one,two,center_response,quadratic_response _ p];push_cast;exact ⟨rfl,rfl⟩
#print axioms cancel_blocked
#print axioms independent_responses
end AdS5CFT4.Moduli.LLM.Edge
