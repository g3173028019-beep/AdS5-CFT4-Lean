import AdS5CFT4.Localization.DefectBootstrapRatioOrder
import AdS5CFT4.Localization.DefectBootstrapCurvatureBounds
/-! Finite-coupling long spectral gap restriction from both published
integrated Ward relations. The true dimension-sensitive ratio replaces
the earlier dimension-independent cone. Positivity and summability of
the physical long OPE and the Ward constraints remain independent CFT
inputs; the actual kernel ordering has been proved without QSC data. -/
noncomputable section
open Real Set
namespace AdS5CFT4.Localization.DefectBootstrap

lemma ratio_lower_bound{δ:ℝ}(D:1<δ):3<blockRatio δ:=by
  unfold blockRatio
  exact (lt_div_iff₀ (I2_positive D)).2 (strict_integrated_cone D)

lemma ratio_le_of_le{a b:ℝ}(A:1<a)(B:a ≤ b):blockRatio b ≤ blockRatio a:=by
  rcases B.eq_or_lt with E|E
  · rw [E]
  · exact (actual_ratio_strictAnti A (A.trans E) E).le

theorem weighted_gap_constraint(δ a:ℕ→ℝ)(D:∀i,1<δ i)(A:∀i,0≤a i)
    (S1:Summable (fun i=>a i*(-I1 (δ i))))(S2:Summable (fun i=>a i*I2 (δ i)))
    (P:∃i,0<a i){d:ℝ}(D0:1<d)(G:∀i,0<a i→d ≤ δ i):
    spectral1 δ a/spectral2 δ a ≤ blockRatio d:=by
  have P2:0<spectral2 δ a:=(strict_spectral_cone δ a D A S1 S2 P).1
  apply (div_le_iff₀ P2).2
  have H(i:ℕ):a i*(-I1 (δ i)) ≤ blockRatio d*(a i*I2 (δ i)):=by
    rcases (A i).eq_or_lt with E|E
    · simp [←E]
    · have R:=ratio_le_of_le D0 (G i E)
      change (-I1 (δ i))/I2 (δ i) ≤ blockRatio d at R
      have L: -I1 (δ i) ≤ blockRatio d*I2 (δ i):=
        (div_le_iff₀ (I2_positive (D i))).1 R
      have M:=mul_le_mul_of_nonneg_left L (A i)
      exact M.trans_eq (by ring)
  have T:=S1.tsum_le_tsum H (S2.mul_left (blockRatio d))
  simpa only [spectral1,spectral2,tsum_mul_left] using T

theorem physical_gap_constraint(δ a:ℕ→ℝ)(D:∀i,1<δ i)(A:∀i,0≤a i)
    (S1:Summable (fun i=>a i*(-I1 (δ i))))(S2:Summable (fun i=>a i*I2 (δ i)))
    (P:∃i,0<a i){d B C F:ℝ}(D0:1<d)(G:∀i,0<a i→d ≤ δ i)
    (H1:rhs1 B C F=spectral1 δ a)(H2:rhs2 B C F= -spectral2 δ a):
    3<rhs1 B C F/(-rhs2 B C F) ∧ rhs1 B C F/(-rhs2 B C F) ≤ blockRatio d:=by
  rw [H1,H2,neg_neg]
  refine ⟨?_,weighted_gap_constraint δ a D A S1 S2 P D0 G⟩
  have H:=strict_spectral_cone δ a D A S1 S2 P
  exact (lt_div_iff₀ H.1).2 H.2

#print axioms weighted_gap_constraint
#print axioms physical_gap_constraint
end AdS5CFT4.Localization.DefectBootstrap
