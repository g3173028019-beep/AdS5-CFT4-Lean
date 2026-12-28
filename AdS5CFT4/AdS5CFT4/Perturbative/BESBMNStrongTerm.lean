import AdS5CFT4.Perturbative.BESBMNStrongCoefficientBound
import AdS5CFT4.Perturbative.BESBMNStrongCharges

/-! Each actual rescaled charge summand at fixed BMN momenta, and a
single polynomial-geometric pair majorant independent of g. This
is the step missing from a coefficientwise AFS asymptotic. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def bmnTerm(g P Q:ℝ)(k:ℕ×ℕ):ℝ:=g*allTerm g (P/g) (Q/g) k
def bmnTermLimit(P Q:ℝ)(k:ℕ×ℕ):ℝ:=
  if k.2=k.1+1 then P*Q*(bmnAmp P*bmnAmp Q)^(k.1+1)*(bmnAmp Q-bmnAmp P) else 0

theorem bmnTerm_factor(g P Q:ℝ)(k:ℕ×ℕ)(G:0<g)(K:k.1<k.2):
    bmnTerm g P Q k=allCoefficient g k.1 k.2/g*
    ((g*chargeReal g (P/g) k.1)*(g*chargeReal g (Q/g) k.2)-
    (g*chargeReal g (Q/g) k.1)*(g*chargeReal g (P/g) k.2)):=by
  unfold bmnTerm allTerm chargeWedge
  rw [if_pos K]
  field_simp [G.ne']
  <;>ring

theorem actual_bmn_term_limit(P Q:ℝ)(k:ℕ×ℕ):
    Tendsto (fun g=>bmnTerm g P Q k) atTop (𝓝 (bmnTermLimit P Q k)):=by
  by_cases K:k.1<k.2
  · have A:=allCoefficient_AFS k.1 k.2 K
    have B:=((gcharge_bmn_limit P k.1).mul (gcharge_bmn_limit Q k.2)).sub
      ((gcharge_bmn_limit Q k.1).mul (gcharge_bmn_limit P k.2))
    have T:=A.mul B
    have E:(if k.2=k.1+1 then (1:ℝ) else 0)*
      ((P*bmnAmp P^(k.1+1))*(Q*bmnAmp Q^(k.2+1))-
       (Q*bmnAmp Q^(k.1+1))*(P*bmnAmp P^(k.2+1)))=bmnTermLimit P Q k:=by
      unfold bmnTermLimit
      by_cases H:k.2=k.1+1
      · rw [if_pos H,if_pos H,H,mul_pow,pow_succ (bmnAmp P) (k.1+1),pow_succ (bmnAmp Q) (k.1+1)]
        ring
      · rw [if_neg H,if_neg H,zero_mul]
    rw [E] at T
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
    exact (bmnTerm_factor g P Q k G K).symm
  · have L:k.2≠k.1+1:=by omega
    simp [bmnTerm,allTerm,K,bmnTermLimit,L]

def bmnWeight(R:ℝ)(n:ℕ):ℝ:=((n:ℝ)+1)*R^(n+1)
def bmnMajor(R P Q:ℝ)(k:ℕ×ℕ):ℝ:=4*strongCapMass* |P| * |Q| * bmnWeight R k.1*bmnWeight R k.2

theorem bmnMajor_summable{R:ℝ}(R0:0≤R)(R1:R<1)(P Q:ℝ):
    Summable (bmnMajor R P Q):=by
  have A:=summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 (r:=R) (by simpa [Real.norm_eq_abs,abs_of_nonneg R0] using R1)
  have B:=summable_geometric_of_lt_one R0 R1
  have S:Summable (bmnWeight R):=by
    unfold bmnWeight
    simpa only [pow_one,pow_zero,add_mul,one_mul,pow_succ,mul_assoc,add_mul] using (A.add B).mul_right R
  have T:=S.mul_of_nonneg S (fun n=>by unfold bmnWeight;positivity) (fun n=>by unfold bmnWeight;positivity)
  convert T.mul_left (4*strongCapMass* |P| * |Q|) using 1
  ext k;unfold bmnMajor;ring

theorem actual_bmn_term_bound(g P Q R:ℝ)(k:ℕ×ℕ)(G:0<g)
    (A:|amplitude g (P/g)|≤R)(B:|amplitude g (Q/g)|≤R):
    ‖bmnTerm g P Q k‖≤bmnMajor R P Q k:=by
  have R0:0≤R:=(abs_nonneg _).trans A
  have M0:=strongCapMass_nonneg
  rw [Real.norm_eq_abs]
  by_cases K:k.1<k.2
  · rw [bmnTerm_factor g P Q k G K,abs_mul]
    have U:=mul_le_mul (gcharge_bmn_bound P k.1 G A) (gcharge_bmn_bound Q k.2 G B) (abs_nonneg _) (by positivity)
    have V:=mul_le_mul (gcharge_bmn_bound Q k.1 G B) (gcharge_bmn_bound P k.2 G A) (abs_nonneg _) (by positivity)
    have W:=abs_sub ((g*chargeReal g (P/g) k.1)*(g*chargeReal g (Q/g) k.2))
      ((g*chargeReal g (Q/g) k.1)*(g*chargeReal g (P/g) k.2))
    simp only [abs_mul] at W U V
    have D:=W.trans (add_le_add U V)
    have E:=mul_le_mul (actual_strong_coeff_bound k.1 k.2 G) D
      (abs_nonneg _) (by positivity)
    exact E.trans_eq (by unfold bmnMajor bmnWeight;ring)
  · simp [bmnTerm,allTerm,K]
    unfold bmnMajor bmnWeight
    positivity

#print axioms actual_bmn_term_limit
#print axioms actual_bmn_term_bound
end AdS5CFT4.Perturbative.BES
