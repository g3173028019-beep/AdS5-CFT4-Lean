import AdS5CFT4.Localization.RankThetaChargedProject
import AdS5CFT4.Localization.RectangleThetaSum
import AdS5CFT4.Localization.RankThetaPoissonDom
/-! # Every positive actual Fourier coefficient of the original arbitrary-rank candidate
The original lattice's absolute signed sum and true character projections
reduce to actual finite positive divisors. Each surviving term is the
independently proved Schwinger integral. Its precise all-rank integral
bound also yields absolute summability over every positive charge.
No equality to arbitrary-rank localization instanton residues is assumed.
-/
noncomputable section
open Real MeasureTheory Filter Set Finset
open scoped Topology
namespace AdS5CFT4.Localization.RankTheta
open DGWRankLattice

theorem projection_formula{n:ℕ}(N:2≤n)(k p:ℕ)(K:0<k)(P:0<p)(y:ℝ)(Y:0<y):
    projection n k y (p:ℤ)=(if p∣k then sqrt y*schwinger n p (k/p:ℕ) (π*y) else 0):=by
  by_cases H:p∣k
  · rw [if_pos H]
    have E:(p*(k/p):ℕ)=k:=Nat.mul_div_cancel' H
    unfold projection
    have R:=positive_projection N Y (p:ℤ) ((k/p:ℕ):ℤ) (by exact_mod_cast P)
    have E0:(p:ℤ)*((k/p:ℕ):ℤ)=(k:ℤ):=by exact_mod_cast E
    rw [E0] at R
    simpa only [Int.cast_natCast] using R
  · rw [if_neg H]
    have C:(p:ℤ)≠0:=by exact_mod_cast P.ne'
    have D:¬(p:ℤ)∣(k:ℤ):=fun E↦H (Int.natCast_dvd_natCast.mp E)
    exact projection_kill N k y Y C D

theorem positive_sum{n:ℕ}(N:2≤n){k:ℕ}(K:0<k)(y:ℝ)(Y:0<y):
    mode n k y Y=∑'p:ℕ+,projection n k y (p:ℕ):=by
  rw [actual_group N K y Y]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun c↦projection_mirror n k y c) (projection_sum N k y Y),
    projection_zero n k K y,zero_add]
  ring

theorem finite_charged{n:ℕ}(N:2≤n){k:ℕ}(K:0<k)(y:ℝ)(Y:0<y):
    mode n k y Y=∑p∈RectangleBorel.positiveFactors k K,sqrt y*schwinger n (p:ℕ) (k/(p:ℕ):ℕ) (π*y):=by
  rw [positive_sum N K y Y,tsum_eq_sum (s:=RectangleBorel.positiveFactors k K)]
  · apply sum_congr rfl
    intro p P
    rw [projection_formula N k p K p.pos y Y,if_pos ((RectangleBorel.factor_mem k K p).1 P)]
  · intro p P
    rw [projection_formula N k p K p.pos y Y,if_neg (fun H↦P ((RectangleBorel.factor_mem k K p).2 H))]

def halfNorm(n:ℕ):ℝ:=∫t in Ioi (0:ℝ),|DGWRankPolynomial.B n t/sqrt t|
theorem halfNorm_nonneg(n:ℕ):0≤halfNorm n:=integral_nonneg (fun _↦abs_nonneg _)

theorem schwinger_bound{n:ℕ}(N:2≤n){p q Y:ℝ}(P:0<p)(Q:0<q)(Y0:0<Y):
    |schwinger n p q Y| ≤ halfNorm n*exp (-2*p*q*Y):=by
  have I:IntegrableOn (fun t:ℝ↦DGWRankPolynomial.B n t/sqrt t*exp (-Y*(p^2*t+q^2/t))) (Ioi (0:ℝ)):=by
    apply (half_i N).norm.mono' (by apply Measurable.aestronglyMeasurable;unfold DGWRankPolynomial.B;fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    rw [norm_mul,Real.norm_eq_abs (exp _),abs_of_pos (exp_pos _)]
    have E:exp (-Y*(p^2*t+q^2/t))≤1:=by
      rw [←exp_zero,exp_le_exp]
      have TT:=T.out
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Y0.le) (by positivity)
    exact mul_le_of_le_one_right (norm_nonneg _) E
  unfold schwinger
  apply (abs_integral_le_integral_abs).trans
  calc
    _≤∫t in Ioi (0:ℝ),|DGWRankPolynomial.B n t/sqrt t| *exp (-2*p*q*Y):=by
      apply integral_mono_ae I.abs ((half_i N).abs.mul_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      rw [abs_mul,abs_of_pos (exp_pos _)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [exp_le_exp]
      have A:2*p*q≤p^2*t+q^2/t:=by
        have H:2*p*q-p^2*t≤q^2/t:=(le_div_iff₀ T.out).2 (by nlinarith [sq_nonneg (p*t-q)])
        linarith
      nlinarith only [mul_le_mul_of_nonneg_left A Y0.le]
    _=_:=by rw [integral_mul_const] <;>rfl

theorem mode_bound{n:ℕ}(N:2≤n){k:ℕ}(K:0<k){y:ℝ}(Y:0<y):
    |mode n k y Y| ≤ sqrt y*halfNorm n*(k:ℝ)*exp (-2*π*y)^k:=by
  rw [finite_charged N K y Y]
  have C:0 ≤ sqrt y*halfNorm n*exp (-2*π*y)^k:=by positivity [halfNorm_nonneg n]
  calc
    _≤∑p∈RectangleBorel.positiveFactors k K,|sqrt y*schwinger n (p:ℕ) (k/(p:ℕ):ℕ) (π*y)|:=abs_sum_le_sum_abs _ _
    _≤∑p∈RectangleBorel.positiveFactors k K,sqrt y*halfNorm n*exp (-2*π*y)^k:=by
      apply sum_le_sum
      intro p P
      have D: (p:ℕ)∣k:=(RectangleBorel.factor_mem k K p).mp P
      have E:(p:ℕ)*(k/(p:ℕ))=k:=Nat.mul_div_cancel' D
      have Q:0<k/(p:ℕ):=by by_contra! Z;rw [Nat.le_zero.mp Z,mul_zero] at E;omega
      have E0:(p:ℕ)*(k/(p:ℕ):ℕ)=k:=E
      have E1:((p:ℕ):ℝ)*((k/(p:ℕ):ℕ):ℝ)=k:=by exact_mod_cast E0
      rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
      have H:=schwinger_bound N (p:=((p:ℕ):ℝ)) (q:=((k/(p:ℕ):ℕ):ℝ)) (by exact_mod_cast p.pos) (by exact_mod_cast Q) (mul_pos pi_pos Y)
      apply (mul_le_mul_of_nonneg_left H (sqrt_nonneg _)).trans_eq
      rw [show -2*((p:ℕ):ℝ)*((k/(p:ℕ):ℕ):ℝ)*(π*y)= (k:ℝ)*(-2*π*y) by linear_combination (norm:=ring_nf) -2*π*y*E1,exp_natCast_mul]
      ring
    _≤_:=by
      simp only [sum_const,nsmul_eq_mul]
      have H:(RectangleBorel.positiveFactors k K).card≤k:=by
        unfold RectangleBorel.positiveFactors
        exact (card_filter_le _ _).trans (by simp)
      have H':((RectangleBorel.positiveFactors k K).card:ℝ)≤k:=by exact_mod_cast H
      nlinarith only [mul_le_mul_of_nonneg_right H' C]

theorem spectrum_summable{n:ℕ}(N:2≤n){y:ℝ}(Y:0<y):Summable (fun k:ℕ↦mode n k y Y):=by
  have P:‖exp (-2*π*y)‖<1:=by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),←exp_zero,exp_lt_exp];nlinarith [mul_pos pi_pos Y]
  have H:Summable (fun k:ℕ↦sqrt y*halfNorm n*(k:ℝ)*exp (-2*π*y)^k):=by
    have A:Summable (fun k:ℕ↦(k:ℝ)^1*exp (-2*π*y)^k):=summable_pow_mul_geometric_of_norm_lt_one 1 P
    simpa only [pow_one,mul_assoc] using A.mul_left (sqrt y*halfNorm n)
  apply (summable_nat_add_iff 1).1
  apply Summable.of_norm_bounded ((summable_nat_add_iff 1).2 H)
  intro k
  rw [Real.norm_eq_abs]
  exact mode_bound N (by omega) Y

#print axioms finite_charged
#print axioms spectrum_summable
end AdS5CFT4.Localization.RankTheta
