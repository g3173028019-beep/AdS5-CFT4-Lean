import AdS5CFT4.Localization.WilsonSignedBessel
import Mathlib.Analysis.SpecificLimits.Normed
/-! Negative-axis first-zero bracket and strict slope. Rather than
inserting a known Bessel zero, use true alternating tails at
u=−4 and on the entire interval [−4,0]. -/
noncomputable section
open Real Finset Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.WilsonZeros

lemma shift_next(a k:ℕ)(u:ℝ):
    shiftTerm a (k+1) u=shiftTerm a k u*u/(((k:ℝ)+1)*((k:ℝ)+a+1)):=by
  unfold shiftTerm
  rw [show k+1+a=k+a+1 by omega,Nat.factorial_succ k,Nat.factorial_succ (k+a),pow_succ]
  push_cast
  field_simp <;> ring

lemma tail_antitone(a K:ℕ){u:ℝ}(A:0 < a)(K0:0 < K)(U:0 ≤ u)(U4:u ≤ 4):
    Antitone (fun j:ℕ=>shiftTerm a (j+K) u):=by
  apply antitone_nat_of_succ_le
  intro j
  rw [show j+1+K=j+K+1 by omega,shift_next]
  have J:1≤(j:ℝ)+(K:ℝ):=by exact_mod_cast (show 1≤j+K by omega)
  have A1:1≤(a:ℝ):=by exact_mod_cast A
  have D:4 ≤ ((j:ℝ)+K+1)*((j:ℝ)+K+a+1):=by nlinarith
  push_cast
  apply (div_le_iff₀ (by positivity)).2
  exact mul_le_mul_of_nonneg_left (U4.trans D) (by unfold shiftTerm;positivity)

lemma tail_alternating_nonneg(a K:ℕ){u:ℝ}(A:0 < a)(K0:0 < K)(U:0 ≤ u)(U4:u ≤ 4):
    0 ≤ ∑'j:ℕ,(-1:ℝ)^j*shiftTerm a (j+K) u:=by
  have H:Summable (fun j:ℕ=>shiftTerm a (j+K) u):=(summable_nat_add_iff K).mpr (shift_summable a u)
  simpa using (tail_antitone a K A K0 U U4).alternating_series_le_tendsto
    H.tendsto_alternating_series_tsum 0

lemma signed_tail(a K:ℕ)(u:ℝ):
    shiftBessel a (-u)=
      (∑j∈range K,shiftTerm a j (-u))+(-1:ℝ)^K*∑'j:ℕ,(-1:ℝ)^j*shiftTerm a (j+K) u:=by
  unfold shiftBessel
  rw [←(shift_summable a (-u)).sum_add_tsum_nat_add K]
  congr 1
  rw [←tsum_mul_left]
  apply tsum_congr
  intro j
  unfold shiftTerm
  rw [show -u=(-1)*u by ring,mul_pow,pow_add (-1:ℝ)]
  ring

theorem negative_at_four:besselRatio (-4)<0:=by
  rw [←shift_one,signed_tail 1 5]
  have H:=tail_alternating_nonneg 1 5 (by omega) (by omega) (by norm_num:0≤(4:ℝ)) (by norm_num)
  norm_num [shiftTerm,Finset.sum_range_succ,Nat.factorial] at *
  linarith

theorem slope_positive{u:ℝ}(U:0 ≤ u)(U4:u ≤ 4):0 < shiftBessel 2 (-u):=by
  rw [signed_tail 2 4]
  have H:=tail_alternating_nonneg 2 4 (by omega) (by omega) U U4
  norm_num [shiftTerm,Finset.sum_range_succ,Nat.factorial] at *
  have Q:0 ≤ u^2*(4-u):=by positivity
  have E:0 ≤ (11*u-60)^2:=sq_nonneg _
  nlinarith only [H,Q,E]

theorem first_band_derivative(u:ℝ):HasDerivAt (fun x:ℝ=>besselRatio (-x))
    (-shiftBessel 2 (-u)) u:=by
  simpa [Function.comp_def] using (signed_bessel_deriv (-u)).comp u (hasDerivAt_id' u).neg

theorem first_band_strict:StrictAntiOn (fun u:ℝ=>besselRatio (-u)) (Icc 0 4):=by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_signed_bessel.comp continuous_neg).continuousOn
  intro u U
  change deriv (fun x:ℝ=>besselRatio (-x)) u<0
  rw [(first_band_derivative u).deriv]
  have H: u∈Icc (0:ℝ) 4:=interior_subset U
  exact neg_neg_of_pos (slope_positive H.1 H.2)

#print axioms negative_at_four
#print axioms first_band_strict
end AdS5CFT4.Localization.WilsonZeros
