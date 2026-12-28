import AdS5CFT4.Perturbative.QSCHahnWalkAverage
import AdS5CFT4.Perturbative.SpinContinuumGrid
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! All empirical moments of the actual high-spin leading twist-two
QSC roots. Reuse the rigorous general tagged Riemann-sum result,
rather than guessing a limiting density from the first two moments.
Spin S=n+2, hence finite roots are always nonempty. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Real Filter Set Finset LongWave
open scoped Topology Interval

def gridMoment(S r:ℕ):ℝ:=(∑i:Fin S,((i.val:ℝ)/(S:ℝ))^r)/(S:ℝ)

theorem grid_relation(S k:ℕ):
    meanRef S k=(Nat.choose (2*k) k:ℝ)/16^k*gridMoment S (2*k):=by
  have E(i:Fin S):refRow S k i=
      ((Nat.choose (2*k) k:ℝ)/16^k)*((i.val:ℝ)/(S:ℝ))^(2*k):=by
    unfold refRow gridWeight
    simp only [div_pow,mul_pow,←pow_mul]
    ring
  unfold meanRef gridMoment
  simp_rw [E]
  rw [←mul_sum]
  ring

theorem actual_grid_limit(r:ℕ):
    Tendsto (fun n=>gridMoment (n+1) r) atTop (𝓝 (1/((r:ℝ)+1))):=by
  have H:=tagged_sum (fun x:ℝ=>x^r) (continuous_id.pow _) site (fun n j J=>by
    refine ⟨le_rfl,?_⟩
    have T:=step_size n j
    linarith [dx_pos n])
  have Q:(∫x in (0:ℝ)..1,x^r)=1/((r:ℝ)+1):=by
    rw [integral_pow]
    norm_num
  rw [Q] at H
  have E(n:ℕ):(∑j∈range (n+1),dx n*(site n j)^r)=gridMoment (n+1) r:=by
    unfold gridMoment
    rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>((j:ℝ)/((n+1:ℕ):ℝ))^r) (n+1),
      div_eq_mul_inv,Finset.sum_mul]
    unfold site dx
    push_cast
    apply sum_congr rfl
    intro j _
    ring
  exact H.congr' (Eventually.of_forall E)

theorem actual_ref_limit(k:ℕ):
    Tendsto (fun n=>meanRef (n+2) k) atTop
      (𝓝 ((Nat.choose (2*k) k:ℝ)/(16^k*(((2*k:ℕ):ℝ)+1)))):=by
  have T:=((actual_grid_limit (2*k)).comp (tendsto_add_atTop_nat 1)).const_mul
    ((Nat.choose (2*k) k:ℝ)/16^k)
  have E(n:ℕ):((Nat.choose (2*k) k:ℝ)/16^k)*gridMoment ((n+1)+1) (2*k)=meanRef (n+2) k:=by
    rw [grid_relation]
  have C:((Nat.choose (2*k) k:ℝ)/16^k)*(1/(((2*k:ℕ):ℝ)+1))=
      (Nat.choose (2*k) k:ℝ)/(16^k*(((2*k:ℕ):ℝ)+1)):=by
    simp [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm]
  rw [C] at T
  exact T.congr' (Eventually.of_forall E)

theorem mean_error_zero(k:ℕ):
    Tendsto (fun n=>meanMoment (n+2) (2*k)-meanRef (n+2) k) atTop (𝓝 0):=by
  let E:ℝ:=(Nat.choose (2*k) k:ℝ)*(((2*k:ℕ):ℝ)*(((2*k:ℕ):ℝ)+1)+2*((2*k:ℕ):ℝ))
  have V: Tendsto (fun n:ℕ=>E/((n:ℝ)+2)) atTop (𝓝 0):=by
    have T:=(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
    convert T.const_mul E using 1
    · funext n;simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one];ring
    · rw [mul_zero]
  apply squeeze_zero_norm (fun n=>?_) V
  rw [Real.norm_eq_abs]
  have H:=average_error (n+2) k (by omega)
  unfold E
  exact_mod_cast H

theorem actual_all_even_moments(k:ℕ):
    Tendsto (fun n=>meanMoment (n+2) (2*k)) atTop
      (𝓝 ((Nat.choose (2*k) k:ℝ)/(16^k*(((2*k:ℕ):ℝ)+1)))):=by
  have H:=(actual_ref_limit k).add (mean_error_zero k)
  rw [add_zero] at H
  apply H.congr'
  exact Eventually.of_forall (fun n=>by ring)

theorem actual_odd_mean(S k:ℕ):meanMoment S (2*k+1)=0:=by
  rw [meanMoment,actual_odd_moment,zero_div]

#print axioms actual_all_even_moments
#print axioms actual_odd_mean
end AdS5CFT4.Perturbative.QSC.Hahn
