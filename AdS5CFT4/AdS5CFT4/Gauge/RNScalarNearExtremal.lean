import AdS5CFT4.Gauge.RNScalarNearContinuity
import AdS5CFT4.Gauge.RNScalarNegativeMode
import AdS5CFT4.Gauge.RNScalarSTUInverse
/-! Actual selected positive-temperature 20′ static negative
direction in the equal-STU top-down solution. No assertion of
a dynamical QNM/critical temperature. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open Real Filter Set MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Moduli.Charge
theorem real20prime_positiveT_direction {L H a δ:ℝ} (lp:0<L) (hp:0<H) (δp:0<δ) (ext:a^2*L^2=6*H^6):
    ∃f:ℝ→ℝ,ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f⊆Ioo H (H+δ) ∧
      (∃u,0<f u) ∧
      ∀ᶠ lam:ℝ in 𝓝[<] (1:ℝ),0<lam ∧ 0<Tcharged L H (lam*a) ∧
        (∫u:ℝ in Ioi H,rawDensity L u (exteriorF L H (lam*a) u) diagonalCharge (Aphys L H (lam*a) u)
          (massSquared L) (f u) (deriv f u))<0:=by
  have vio:betaIR L H a diagonalCharge (massSquared L)*(7:ℝ)^2< -12:=by
    rw [actual20prime_BF lp hp ext];norm_num
  obtain ⟨ε,ep,low,high,neg⟩:=arbitrarily_local_negative lp hp (by norm_num : (0:ℝ)<7) δp ext diagonalCharge (massSquared L) vio
  refine ⟨compactTrial H ε 7,genuine_C1_compact ep (by norm_num),actual_compact_support _ _ _,?_,
    ⟨_,compact_nonzero ep (by norm_num)⟩,?_⟩
  · have E:tsupport (compactTrial H ε 7)⊆Icc (lo H ε 7) (hi H ε 7):=closure_minimal compact_support_subset isClosed_Icc
    intro u hu
    exact ⟨low.trans_le (E hu).1,(E hu).2.trans_lt high⟩
  · filter_upwards [actual_near_extremal_negative lp hp ep (by norm_num) ext neg,self_mem_nhdsWithin] with lam hn hlam
    refine ⟨hn.1,hn.2.1,?_⟩
    have E(u:ℝ)(hu:u∈Ioi H):rawDensity L u (exteriorF L H (lam*a) u) diagonalCharge (Aphys L H (lam*a) u)
          (massSquared L) (compactTrial H ε 7 u) (deriv (compactTrial H ε 7) u)=
        radialDensity L H (lam*a) diagonalCharge (massSquared L) u (compactTrial H ε 7 u) (deriv (compactTrial H ε 7) u):=
      nonext_actual_density lp hp hu ext hn.1.le (show lam≤1 from (show lam<1 from hlam).le) _ _ _ _
    rw [setIntegral_congr_fun measurableSet_Ioi E]
    exact hn.2.2
theorem positive_charge_actual_STU {L H a δ:ℝ} (lp:0<L) (hp:0<H) (δp:0<δ)
    (ext:a^2*L^2=6*H^6) (a0:0≤a):
    ∃f:ℝ→ℝ,ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f⊆Ioo H (H+δ) ∧
      (∃u,0<f u) ∧
      ∀ᶠ lam:ℝ in 𝓝[<] (1:ℝ),0<Tcharged L H (lam*a) ∧
        (∫u:ℝ in Ioi H,rawDensity L u (exteriorF L H (lam*a) u) diagonalCharge (Aphys L H (lam*a) u)
          (massSquared L) (f u) (deriv f u))<0 ∧
        ∃M q h:ℝ,0<M ∧ 0≤q ∧ 0<h ∧ rnRadius q h=H ∧ rnA L M q=lam*a ∧
          AdS5CFT4.Moduli.STU.D (equalQ q) M h=0:=by
  obtain ⟨f,C,S,Supp,N,E⟩:=real20prime_positiveT_direction lp hp δp ext
  refine ⟨f,C,S,Supp,N,?_⟩
  filter_upwards [E] with lam hlam
  exact ⟨hlam.2.1,hlam.2.2,inverseM L H (lam*a),inverseQ L H (lam*a),inverseH L H (lam*a),
    inverse_horizon lp hp (mul_nonneg hlam.1.le a0)⟩
#print axioms positive_charge_actual_STU
#print axioms actual_near_extremal_negative
#print axioms real20prime_positiveT_direction
end AdS5CFT4.Gauge.RNScalar

