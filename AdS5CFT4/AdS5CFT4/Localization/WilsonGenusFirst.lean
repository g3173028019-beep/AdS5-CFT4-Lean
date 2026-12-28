import AdS5CFT4.Localization.WilsonGenusSum
import AdS5CFT4.Localization.Center

/-! # All-genus control and the first actual 1/N² correction
Fixed u=λ/4≥0; no uniform strong-coupling/genus interchange is assumed.
The g=1 coefficient equals (u²/12)Σu^n/[n!(n+2)!], i.e. λ I₂(√λ)/48
in the standard Bessel-series convention. -/
open Real Filter Set Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WilsonGenus

def firstCorrection (u : ℝ) :=
  u^2/12*(∑' n : ℕ,u^n/((n.factorial:ℝ)*(n+2).factorial))

theorem step_mem {N : ℕ} (hN : 0<N) : (step N)^2∈Icc (0:ℝ) 1 := by
  have h : (1:ℝ)≤N := by exact_mod_cast hN
  refine ⟨sq_nonneg _,?_⟩
  unfold step
  apply pow_le_one₀ (by positivity)
  exact (inv_le_one₀ (by positivity : (0:ℝ)<2*N)).mpr (by linarith)

theorem expansion {N : ℕ} (hN : 0<N) {u : ℝ} (hu : 0≤u) : ∀ g : ℕ,
    wilson N (sqrt (u/N)) =
      (∑ j∈range g,((step N)^2)^j*genusTerm u j) + ((step N)^2)^g*genusTail ((step N)^2) u g
  | 0 => by simpa using measured_is_tail hN hu
  | g+1 => by
    rw [expansion hN hu g,tail_next (step_mem hN) hu g,sum_range_succ,pow_succ]
    ring

theorem uniform_remainder {N : ℕ} (hN : 0<N) {u : ℝ} (hu : 0≤u) (g : ℕ) :
    0 ≤ wilson N (sqrt (u/N))-(∑ j∈range g,((step N)^2)^j*genusTerm u j) ∧
    wilson N (sqrt (u/N))-(∑ j∈range g,((step N)^2)^j*genusTerm u j) ≤ ((step N)^2)^g*exp (2*u) := by
  rw [expansion hN hu g,add_sub_cancel_left]
  exact ⟨mul_nonneg (pow_nonneg (sq_nonneg _) g) (tail_bound (step_mem hN) hu g).1,
    mul_le_mul_of_nonneg_left (tail_bound (step_mem hN) hu g).2 (pow_nonneg (sq_nonneg _) g)⟩

theorem genus_one_coefficient {u : ℝ} (hu : 0≤u) :
    genusTerm u 1/4=firstCorrection u := by
  have H := (term_summable u hu 1).sum_add_tsum_nat_add 2
  have s0 : ((genus 0).coeff 1:ℝ)=0 := by simpa using genus_one 0
  have s1 : ((genus 1).coeff 1:ℝ)=0 := by simpa using genus_one 1
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,s0,s1,zero_mul,zero_div,zero_add] at H
  unfold genusTerm firstCorrection
  rw [←H,←tsum_div_const,←tsum_mul_left]
  apply tsum_congr;intro n
  rw [genus_one]
  unfold denom
  rw [Nat.factorial_succ (n+2),Nat.factorial_succ (n+1),Nat.factorial_succ n]
  push_cast
  rw [pow_succ u (n+1),pow_succ]
  field_simp <;> ring

theorem rank_scale {N : ℕ} (hN : 0<N) : (N:ℝ)^2*(step N)^2=1/4 := by
  have h : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  unfold step;field_simp [h];norm_num

theorem controlled_genus_one {N : ℕ} (hN : 0<N) {u : ℝ} (hu : 0≤u) :
    0≤(N:ℝ)^2*(wilson N (sqrt (u/N))-besselRatio u)-firstCorrection u ∧
    (N:ℝ)^2*(wilson N (sqrt (u/N))-besselRatio u)-firstCorrection u ≤ exp (2*u)/(16*N^2) := by
  have E := expansion hN hu 2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one,planar_genus] at E
  have eq : (N:ℝ)^2*(wilson N (sqrt (u/N))-besselRatio u)-firstCorrection u =
      genusTail ((step N)^2) u 2/(16*N^2) := by
    rw [E,←genus_one_coefficient hu]
    unfold step
    have h : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
    field_simp [h];ring
  rw [eq]
  exact ⟨div_nonneg (tail_bound (step_mem hN) hu 2).1 (by positivity),
    div_le_div_of_nonneg_right (tail_bound (step_mem hN) hu 2).2 (by positivity)⟩

theorem finite_rank_first_correction {u : ℝ} (hu : 0≤u) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^2*(wilson N (sqrt (u/N))-besselRatio u))
      atTop (𝓝 (firstCorrection u)) := by
  have h0 := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  have h1 := (h0.pow 2).const_mul (exp (2*u)/16)
  simp only [zero_pow (by decide : 2≠0),mul_zero] at h1
  have H : Tendsto (fun N : ℕ ↦ (N:ℝ)^2*(wilson N (sqrt (u/N))-besselRatio u)-firstCorrection u)
      atTop (𝓝 0) := by
    apply squeeze_zero' _ _ h1
    · filter_upwards [eventually_ge_atTop 1] with N hN using (controlled_genus_one hN hu).1
    · filter_upwards [eventually_ge_atTop 1] with N hN
      exact (controlled_genus_one hN hu).2.trans_eq (by ring)
  simpa using H.add_const (firstCorrection u)

#print axioms uniform_remainder
#print axioms finite_rank_first_correction
end AdS5CFT4.Localization.WilsonGenus
