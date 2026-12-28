import AdS5CFT4.Perturbative.BESBMNStrongTerm
import Mathlib.Analysis.Normed.Group.Tannery

/-! Whole leading physical BES phase in the strong BMN scaling chart.
The compact disk majorant is justified for every pair of finite scaled
momenta. No such uniform radius is asserted for fixed physical momenta. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem actual_bmn_common_disk(P Q:ℝ):∃R:ℝ,0≤R ∧ R<1 ∧
    ∀ᶠ g in atTop, ∀ k, ‖bmnTerm g P Q k‖≤bmnMajor R P Q k:=by
  let M:=max |bmnAmp P| |bmnAmp Q|
  let R:ℝ:=(1+M)/2
  have M1:M<1:=max_lt (bmnAmp_abs P) (bmnAmp_abs Q)
  have M0:0≤M:=(abs_nonneg _).trans (le_max_left _ _)
  have MR:M<R:=by dsimp [R];linarith
  have R1:R<1:=by dsimp [R];linarith
  refine ⟨R,M0.trans MR.le,R1,?_⟩
  have PA:|bmnAmp P|<R:=(le_max_left _ _).trans_lt MR
  have QA:|bmnAmp Q|<R:=(le_max_right _ _).trans_lt MR
  have EP:∀ᶠ g in atTop, |amplitude g (P/g)|<R:=
    ((bmn_amp_limit P).abs) (Iio_mem_nhds PA)
  have EQ:∀ᶠ g in atTop, |amplitude g (Q/g)|<R:=
    ((bmn_amp_limit Q).abs) (Iio_mem_nhds QA)
  filter_upwards [eventually_gt_atTop (0:ℝ),EP,EQ] with g G A B k
  exact actual_bmn_term_bound g P Q R k G A.le B.le

theorem actual_bmn_limit_summable(P Q:ℝ):Summable (bmnTermLimit P Q):=by
  obtain ⟨R,R0,R1,H⟩:=actual_bmn_common_disk P Q
  apply (bmnMajor_summable R0 R1 P Q).of_norm_bounded
  intro k
  apply le_of_tendsto (tendsto_norm.comp (actual_bmn_term_limit P Q k))
  exact H.mono (fun g G=>G k)

theorem actual_bmn_sum_limit(P Q:ℝ):
    Tendsto (fun g=>g*theta g (P/g) (Q/g)) atTop
      (𝓝 (∑'k:ℕ×ℕ,bmnTermLimit P Q k)):=by
  obtain ⟨R,R0,R1,H⟩:=actual_bmn_common_disk P Q
  have T:=tendsto_tsum_of_dominated_convergence (bmnMajor_summable R0 R1 P Q)
    (actual_bmn_term_limit P Q) H
  apply T.congr
  intro g
  unfold theta bmnTerm
  rw [tsum_mul_left]

theorem bmn_row_sum(P Q:ℝ)(n:ℕ):
    ∑'m:ℕ,bmnTermLimit P Q (n,m)=
      P*Q*(bmnAmp P*bmnAmp Q)^(n+1)*(bmnAmp Q-bmnAmp P):=by
  rw [tsum_eq_single (n+1)]
  · simp [bmnTermLimit]
  · intro m M;simp [bmnTermLimit,M]

theorem bmn_geometric_sum(P Q:ℝ):
    (∑'k:ℕ×ℕ,bmnTermLimit P Q k)=
      P*Q*bmnAmp P*bmnAmp Q*(bmnAmp Q-bmnAmp P)/(1-bmnAmp P*bmnAmp Q):=by
  have S:=actual_bmn_limit_summable P Q
  rw [S.tsum_prod' S.prod_factor]
  simp_rw [bmn_row_sum]
  let X:=bmnAmp P*bmnAmp Q
  let C:=P*Q*X*(bmnAmp Q-bmnAmp P)
  have X1:‖X‖<1:=by
    rw [Real.norm_eq_abs,show X=bmnAmp P*bmnAmp Q by rfl,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (bmnAmp_abs Q).le).trans_lt (bmnAmp_abs P)
  have E:(fun n:ℕ=>P*Q*X^(n+1)*(bmnAmp Q-bmnAmp P))=(fun n=>C*X^n):=by
    funext n
    rw [pow_succ];dsimp [C];ring
  change (∑' n:ℕ,P*Q*X^(n+1)*(bmnAmp Q-bmnAmp P))=_
  rw [E,tsum_mul_left,tsum_geometric_of_norm_lt_one X1]
  dsimp [C,X]
  ring

theorem actual_BES_BMN_strong_phase(P Q:ℝ):
    Tendsto (fun g=>g*theta g (P/g) (Q/g)) atTop
      (𝓝 (P*Q*bmnAmp P*bmnAmp Q*(bmnAmp Q-bmnAmp P)/(1-bmnAmp P*bmnAmp Q))):=
  bmn_geometric_sum P Q ▸ actual_bmn_sum_limit P Q

#print axioms actual_BES_BMN_strong_phase
end AdS5CFT4.Perturbative.BES
