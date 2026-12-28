import AdS5CFT4.Perturbative.BESBMNMovingCharges

/-! The complete actual leading BMN dressing phase at moving integer
Bethe-state momenta, not merely coefficientwise fixed arguments. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem actual_moving_bmn_term{g P Q:ℕ→ℝ}{p q:ℝ}
    (G:Tendsto g atTop atTop)(P0:Tendsto P atTop (𝓝 p))(Q0:Tendsto Q atTop (𝓝 q))(k:ℕ×ℕ):
    Tendsto (fun L=>bmnTerm (g L) (P L) (Q L) k) atTop (𝓝 (bmnTermLimit p q k)):=by
  by_cases K:k.1<k.2
  · have A:=(allCoefficient_AFS k.1 k.2 K).comp G
    have B:=((moving_bmn_charge G P0 k.1).mul (moving_bmn_charge G Q0 k.2)).sub
      ((moving_bmn_charge G Q0 k.1).mul (moving_bmn_charge G P0 k.2))
    have T:=A.mul B
    have E:(if k.2=k.1+1 then (1:ℝ) else 0)*
      ((p*bmnAmp p^(k.1+1))*(q*bmnAmp q^(k.2+1))-
       (q*bmnAmp q^(k.1+1))*(p*bmnAmp p^(k.2+1)))=bmnTermLimit p q k:=by
      unfold bmnTermLimit
      by_cases H:k.2=k.1+1
      · rw [if_pos H,if_pos H,H,mul_pow,pow_succ (bmnAmp p) (k.1+1),pow_succ (bmnAmp q) (k.1+1)]
        ring
      · rw [if_neg H,if_neg H,zero_mul]
    rw [E] at T
    apply T.congr'
    filter_upwards [G (eventually_gt_atTop (0:ℝ))] with L J
    exact (bmnTerm_factor (g L) (P L) (Q L) k J K).symm
  · have L:k.2≠k.1+1:=by omega
    simp [bmnTerm,allTerm,K,bmnTermLimit,L]

theorem bmn_moving_major{g P Q K:ℝ}(G:0<g)(PA:|P|≤K)(QA:|Q|≤K)(k:ℕ×ℕ):
    ‖bmnTerm g P Q k‖≤bmnMajor (bmnRadius K) K K k:=by
  let R:=bmnRadius K
  have K0:0≤K:=(abs_nonneg _).trans PA
  have R0:=bmnRadius_nonneg K0
  have M0:=strongCapMass_nonneg
  apply (actual_bmn_term_bound g P Q R k G (uniform_bmn_amplitude G PA) (uniform_bmn_amplitude G QA)).trans
  have PQ:=mul_le_mul PA QA (abs_nonneg _) K0
  have W:0≤4*strongCapMass*bmnWeight R k.1*bmnWeight R k.2:=by unfold bmnWeight;positivity
  unfold bmnMajor
  rw [abs_of_nonneg K0]
  calc
    _=(4*strongCapMass*bmnWeight R k.1*bmnWeight R k.2)*(|P| * |Q|):=by ring
    _≤(4*strongCapMass*bmnWeight R k.1*bmnWeight R k.2)*(K*K):=mul_le_mul_of_nonneg_left PQ W
    _=_:=by ring

theorem actual_moving_BES_BMN{g P Q:ℕ→ℝ}{p q:ℝ}
    (G:Tendsto g atTop atTop)(P0:Tendsto P atTop (𝓝 p))(Q0:Tendsto Q atTop (𝓝 q)):
    Tendsto (fun L=>g L*theta (g L) (P L/g L) (Q L/g L)) atTop
      (𝓝 (p*q*bmnAmp p*bmnAmp q*(bmnAmp q-bmnAmp p)/(1-bmnAmp p*bmnAmp q))):=by
  let K:=max |p| |q|+1
  have K0:0≤K:=by dsimp [K];linarith [(abs_nonneg p).trans (le_max_left |p| |q|)]
  have H1:|p|<K:=lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ zero_lt_one)
  have H2:|q|<K:=lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right _ zero_lt_one)
  have P1:∀ᶠ L in atTop,|P L|<K:=P0.abs (Iio_mem_nhds H1)
  have Q1:∀ᶠ L in atTop,|Q L|<K:=Q0.abs (Iio_mem_nhds H2)
  have H:∀ᶠ L in atTop,∀k,‖bmnTerm (g L) (P L) (Q L) k‖≤bmnMajor (bmnRadius K) K K k:=by
    filter_upwards [G (eventually_gt_atTop (0:ℝ)),P1,Q1] with L J A B k
    exact bmn_moving_major J A.le B.le k
  have T:=tendsto_tsum_of_dominated_convergence (bmnMajor_summable (bmnRadius_nonneg K0) (bmnRadius_lt_one K0) K K)
    (actual_moving_bmn_term G P0 Q0) H
  rw [bmn_geometric_sum p q] at T
  apply T.congr
  intro L
  unfold bmnTerm theta
  rw [tsum_mul_left]

#print axioms actual_moving_BES_BMN
end AdS5CFT4.Perturbative.BES
