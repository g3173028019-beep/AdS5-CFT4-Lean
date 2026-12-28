import AdS5CFT4.Localization.ExteriorDiluteFirstCollision
import Mathlib.Analysis.SpecificLimits.Basic
/-! Universal fixed-charge first collision asymptotic from the
true finite coefficient recursion. The remainder vanishes after
multiplication by rank when N·η has a finite limit. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.ExteriorDilute

def ηseq(w:∀N:ℕ,Fin N → ℝ)(N:ℕ):ℝ:=collision univ (w N)
def θseq(w:∀N:ℕ,Fin N → ℝ)(N:ℕ):ℝ:=tripleCollision univ (w N)
def pseq(w:∀N:ℕ,Fin N → ℝ)(k N:ℕ):ℝ:=prob univ (w N) k

def Good(w:∀N:ℕ,Fin N → ℝ):Prop:=
    ∀ᶠ N:ℕ in atTop,(∀i,0≤w N i) ∧ 0<total univ (w N)

lemma eta_zero{w:∀N:ℕ,Fin N → ℝ}{c:ℝ}(H:Tendsto (fun N:ℕ=>(N:ℝ)*ηseq w N) atTop (𝓝 c)):
    Tendsto (ηseq w) atTop (𝓝 0):=by
  have T:=H.div_atTop tendsto_natCast_atTop_atTop
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n N
  have Q:(n:ℝ)≠0:=by exact_mod_cast N.ne'
  field_simp [Q]

lemma theta_zero_scaled{w:∀N:ℕ,Fin N → ℝ}{c:ℝ}(W:Good w)
    (H:Tendsto (fun N:ℕ=>(N:ℝ)*ηseq w N) atTop (𝓝 c)):
    Tendsto (fun N:ℕ=>(N:ℝ)*θseq w N) atTop (𝓝 0):=by
  have T:=H.mul (continuous_sqrt.continuousAt.tendsto.comp (eta_zero H))
  simp only [sqrt_zero,mul_zero] at T
  apply squeeze_zero' _ _ T
  · filter_upwards [W] with N W
    have A:0≤third univ (w N):=sum_nonneg (fun i _=>pow_nonneg (W.1 i) _)
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg A (pow_nonneg W.2.le _))
  · filter_upwards [W] with N W
    simpa only [θseq,ηseq,Function.comp_apply,mul_assoc] using mul_le_mul_of_nonneg_left (tripleCollision_bound _ _ (fun i _=>W.1 i) W.2) (Nat.cast_nonneg N : (0:ℝ)≤N)

lemma prob_limit{w:∀N:ℕ,Fin N → ℝ}{c:ℝ}(W:Good w)
    (H:Tendsto (fun N:ℕ=>(N:ℝ)*ηseq w N) atTop (𝓝 c))(k:ℕ):
    Tendsto (pseq w k) atTop (𝓝 1):=by
  have T:=((eta_zero H).const_mul ((k:ℝ)*((k:ℝ)-1)/2)).const_sub 1
  simp only [mul_zero,sub_zero] at T
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' T tendsto_const_nhds
  · filter_upwards [W] with N W
    exact dilute_bound _ _ (fun i _=>W.1 i) W.2 k
  · filter_upwards [W] with N W
    exact all_prob_upper _ _ (fun i _=>W.1 i) W.2 k

lemma delta_limit{w:∀N:ℕ,Fin N → ℝ}{c:ℝ}(W:Good w)
    (H:Tendsto (fun N:ℕ=>(N:ℝ)*ηseq w N) atTop (𝓝 c))(k:ℕ):
    Tendsto (fun N:ℕ=>(N:ℝ)*(pseq w (k+2) N-pseq w (k+3) N)) atTop (𝓝 (((k:ℝ)+2)*c)):=by
  have T: Tendsto (fun N:ℕ=>((k:ℝ)+2)*((N:ℝ)*ηseq w N)*pseq w (k+1) N)
      atTop (𝓝 (((k:ℝ)+2)*c)):=by
    simpa only [mul_one] using ((H.const_mul ((k:ℝ)+2)).mul (prob_limit W H (k+1)))
  have V:=T.sub ((theta_zero_scaled W H).const_mul (((k:ℝ)+2)*((k:ℝ)+1)))
  simp only [mul_zero,sub_zero] at V
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' V T
  · filter_upwards [W] with N W
    have E:=mul_le_mul_of_nonneg_left (first_collision_delta _ _ (fun i _=>W.1 i) W.2 k).1 (Nat.cast_nonneg N : (0:ℝ)≤N)
    unfold pseq ηseq θseq
    nlinarith only [E]
  · filter_upwards [W] with N W
    have E:=mul_le_mul_of_nonneg_left (first_collision_delta _ _ (fun i _=>W.1 i) W.2 k).2 (Nat.cast_nonneg N : (0:ℝ)≤N)
    unfold pseq ηseq
    nlinarith only [E]

theorem first_coefficient_limit{w:∀N:ℕ,Fin N → ℝ}{c:ℝ}(W:Good w)
    (H:Tendsto (fun N:ℕ=>(N:ℝ)*ηseq w N) atTop (𝓝 c))(k:ℕ):
    Tendsto (fun N:ℕ=>(N:ℝ)*(1-pseq w k N)) atTop (𝓝 (((k:ℝ)*((k:ℝ)-1)/2)*c)):=by
  induction k with
  | zero=>simp [pseq,prob_zero]
  | succ k IH=>
    cases k with
    | zero=>
      norm_num
      apply tendsto_const_nhds.congr'
      filter_upwards [W] with N W
      simp [pseq,prob_one _ _ W.2]
    | succ k=>
      cases k with
      | zero=>
        norm_num
        apply H.congr'
        filter_upwards [W] with N W
        rw [pseq,two_exact _ _ W.2]
        unfold ηseq
        ring
      | succ k=>
        have T:=IH.add (delta_limit W H k)
        push_cast at T ⊢
        have E:((k:ℝ)+1+1)*((k:ℝ)+1+1-1)/2*c+((k:ℝ)+2)*c=
            ((k:ℝ)+1+1+1)*((k:ℝ)+1+1+1-1)/2*c:=by ring
        rw [E] at T
        apply T.congr
        intro N
        ring

#print axioms first_coefficient_limit
end AdS5CFT4.Localization.ExteriorDilute
