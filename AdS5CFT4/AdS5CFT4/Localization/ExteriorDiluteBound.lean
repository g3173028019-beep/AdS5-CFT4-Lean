import AdS5CFT4.Localization.ExteriorDiluteCoefficients
/-! Exact normalized elementary coefficient bound valid at all
ranks and charges. The deficit is controlled by the genuine
twofold collision probability p₂/p₁². -/
noncomputable section
open Finset
namespace AdS5CFT4.Localization.ExteriorDilute
variable {ι:Type*} [DecidableEq ι]

def prob(s:Finset ι)(w:ι → ℝ)(k:ℕ):ℝ:=(k.factorial:ℝ)*elem s w k/(total s w)^k
def collision(s:Finset ι)(w:ι → ℝ):ℝ:=second s w/(total s w)^2

lemma prob_zero(s:Finset ι)(w:ι → ℝ):prob s w 0=1:=by simp [prob,elem_zero]

lemma prob_one(s:Finset ι)(w:ι → ℝ)(S:0<total s w):prob s w 1=1:=by
  have H:=marked_recurrence s w 0
  simp only [Nat.cast_zero,zero_add,one_mul,elem_zero,mul_one] at H
  unfold prob total at *
  simp [H,S.ne']

lemma collision_nonneg(s:Finset ι)(w:ι → ℝ):0≤collision s w:=by
  unfold collision second;positivity

lemma prob_nonneg(s:Finset ι)(w:ι → ℝ)(W:∀i∈s,0≤w i)(S:0<total s w)(k:ℕ):
    0≤prob s w k:=by
  unfold prob
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (elem_nonneg s w W k)) (pow_nonneg S.le _)

lemma prob_upper(s:Finset ι)(w:ι → ℝ)(W:∀i∈s,0≤w i)(S:0<total s w)(k:ℕ):
    prob s w (k+1) ≤ prob s w k:=by
  have H:=mul_le_mul_of_nonneg_left (upper s w W k)
    (show 0≤(k.factorial:ℝ)/(total s w)^(k+1) by positivity)
  have A:prob s w (k+1)=(k.factorial:ℝ)/(total s w)^(k+1)*(((k:ℝ)+1)*elem s w (k+1)):=by
    unfold prob
    rw [Nat.factorial_succ]
    push_cast
    ring
  have B:prob s w k=(k.factorial:ℝ)/(total s w)^(k+1)*(total s w*elem s w k):=by
    unfold prob
    rw [pow_succ]
    field_simp [S.ne'] <;> ring
  rwa [A,B]

lemma prob_lower(s:Finset ι)(w:ι → ℝ)(W:∀i∈s,0≤w i)(S:0<total s w)(k:ℕ):
    prob s w (k+1)-((k:ℝ)+1)*collision s w*prob s w k ≤ prob s w (k+2):=by
  have H:=mul_le_mul_of_nonneg_left (lower s w W k)
    (show 0≤((k+1).factorial:ℝ)/(total s w)^(k+2) by positivity)
  have A:prob s w (k+2)=((k+1).factorial:ℝ)/(total s w)^(k+2)*(((k:ℝ)+2)*elem s w (k+2)):=by
    unfold prob
    rw [show k+2=k+1+1 by omega,Nat.factorial_succ]
    push_cast
    ring
  have B:prob s w (k+1)-((k:ℝ)+1)*collision s w*prob s w k=
      ((k+1).factorial:ℝ)/(total s w)^(k+2)*(total s w*elem s w (k+1)-second s w*elem s w k):=by
    unfold prob collision
    rw [Nat.factorial_succ,pow_succ (total s w) (k+1),pow_succ (total s w) k]
    push_cast
    field_simp [S.ne'] <;> ring
  rwa [A,B]

theorem all_prob_upper(s:Finset ι)(w:ι → ℝ)(W:∀i∈s,0≤w i)(S:0<total s w)(k:ℕ):
    prob s w k≤1:=by
  induction k with
  | zero=>rw [prob_zero]
  | succ k IH=>exact (prob_upper s w W S k).trans IH

theorem dilute_bound(s:Finset ι)(w:ι → ℝ)(W:∀i∈s,0≤w i)(S:0<total s w)(k:ℕ):
    1-((k:ℝ)*((k:ℝ)-1)/2)*collision s w≤prob s w k:=by
  induction k using Nat.twoStepInduction with
  | zero=>rw [prob_zero];norm_num
  | one=>rw [prob_one s w S];norm_num
  | more k IH JH=>
    have H:=prob_lower s w W S k
    have U:=mul_le_mul_of_nonneg_left (all_prob_upper s w W S k)
      (mul_nonneg (by positivity:0≤(k:ℝ)+1) (collision_nonneg s w))
    push_cast at JH ⊢
    nlinarith only [H,U,JH]

#print axioms dilute_bound
#print axioms all_prob_upper
end AdS5CFT4.Localization.ExteriorDilute
