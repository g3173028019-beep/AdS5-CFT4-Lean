import AdS5CFT4.Localization.DefectBootstrapGapBound
/-! Isolate the actual lowest nonprotected OPE coefficient from the two
physical integrated constraints and a supplied strict next spectral gap.
The infinitely many unknown higher levels are bounded as a genuine
summable nonnegative tail, not truncated to selected QSC states.
This gives a finite-coupling analytic interval, even if the higher
OPE data are not known. -/
noncomputable section
open Real Set Finset
namespace AdS5CFT4.Localization.DefectBootstrap

lemma ratio_read{d:ℝ}(D:1<d): -I1 d=I2 d*blockRatio d:=by
  unfold blockRatio
  field_simp [(I2_positive D).ne']
  <;>ring

theorem lightest_interval(δ a:ℕ→ℝ)(D:∀i,1<δ i)(A:∀i,0≤a i)
    (S1:Summable (fun i=>a i*(-I1 (δ i))))(S2:Summable (fun i=>a i*I2 (δ i)))
    {d:ℝ}(G:δ 0<d)(G2:∀i,0<a (i+1)→d ≤ δ (i+1)):
    (spectral1 δ a-blockRatio d*spectral2 δ a)/
      (I2 (δ 0)*(blockRatio (δ 0)-blockRatio d)) ≤ a 0 ∧
    a 0 ≤ (spectral1 δ a-3*spectral2 δ a)/
      (I2 (δ 0)*(blockRatio (δ 0)-3)):=by
  have D2:1<d:=(D 0).trans G
  have P1:=((summable_nat_add_iff 1).2 S1)
  have P2:=((summable_nat_add_iff 1).2 S2)
  let T1:ℝ:=∑'i,a (i+1)*(-I1 (δ (i+1)))
  let T2:ℝ:=∑'i,a (i+1)*I2 (δ (i+1))
  have H1:spectral1 δ a=a 0*(-I1 (δ 0))+T1:=by
    simpa only [spectral1,sum_range_one] using (S1.sum_add_tsum_nat_add 1).symm
  have H2:spectral2 δ a=a 0*I2 (δ 0)+T2:=by
    simpa only [spectral2,sum_range_one] using (S2.sum_add_tsum_nat_add 1).symm
  have U:∀i:ℕ,a (i+1)*(-I1 (δ (i+1)))≤blockRatio d*(a (i+1)*I2 (δ (i+1))) :=by
    intro i
    rcases (A (i+1)).eq_or_lt with E|E
    · simp [←E]
    · have L:=ratio_le_of_le D2 (G2 i E)
      change (-I1 (δ (i+1)))/I2 (δ (i+1)) ≤ blockRatio d at L
      have K: -I1 (δ (i+1)) ≤ blockRatio d*I2 (δ (i+1)):=
        (div_le_iff₀ (I2_positive (D (i+1)))).1 L
      exact (mul_le_mul_of_nonneg_left K (A (i+1))).trans_eq (by ring)
  have V:∀i:ℕ,3*(a (i+1)*I2 (δ (i+1)))≤a (i+1)*(-I1 (δ (i+1))):=by
    intro i
    have C:=mul_le_mul_of_nonneg_left (strict_integrated_cone (D (i+1))).le (A (i+1))
    calc
      _=a (i+1)*(3*I2 (δ (i+1))):=by ring
      _≤_:=C
  have TH:T1≤blockRatio d*T2:=by
    have E:=P1.tsum_le_tsum U (P2.mul_left (blockRatio d))
    simpa only [T1,T2,tsum_mul_left] using E
  have TL:3*T2≤T1:=by
    have E:=(P2.mul_left 3).tsum_le_tsum V P1
    simpa only [T1,T2,tsum_mul_left] using E
  have L0:0<I2 (δ 0)*(blockRatio (δ 0)-blockRatio d):=
    mul_pos (I2_positive (D 0)) (sub_pos.mpr (actual_ratio_strictAnti (D 0) D2 G))
  have U0:0<I2 (δ 0)*(blockRatio (δ 0)-3):=
    mul_pos (I2_positive (D 0)) (sub_pos.mpr (ratio_lower_bound (D 0)))
  constructor
  · apply (div_le_iff₀ L0).2
    rw [H1,H2,ratio_read (D 0)]
    linarith only [TH]
  · apply (le_div_iff₀ U0).2
    rw [H1,H2,ratio_read (D 0)]
    linarith only [TL]

theorem physical_lightest_interval(δ a:ℕ→ℝ)(D:∀i,1<δ i)(A:∀i,0≤a i)
    (S1:Summable (fun i=>a i*(-I1 (δ i))))(S2:Summable (fun i=>a i*I2 (δ i)))
    {d B C F:ℝ}(G:δ 0<d)(G2:∀i,0<a (i+1)→d ≤ δ (i+1))
    (H1:rhs1 B C F=spectral1 δ a)(H2:rhs2 B C F= -spectral2 δ a):
    (rhs1 B C F+blockRatio d*rhs2 B C F)/
      (I2 (δ 0)*(blockRatio (δ 0)-blockRatio d)) ≤ a 0 ∧
    a 0 ≤ (rhs1 B C F+3*rhs2 B C F)/
      (I2 (δ 0)*(blockRatio (δ 0)-3)):=by
  rw [H1,H2]
  simpa only [mul_neg,←sub_eq_add_neg] using lightest_interval δ a D A S1 S2 G G2

#print axioms lightest_interval
#print axioms physical_lightest_interval
end AdS5CFT4.Localization.DefectBootstrap
