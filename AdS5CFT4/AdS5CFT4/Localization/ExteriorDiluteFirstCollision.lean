import AdS5CFT4.Localization.ExteriorDiluteBound
/-! The exact first missing-orbital correction of the elementary
coefficient. Its controlled remainder involves p₃, not a formal
genus or statistical-independence assumption. -/
noncomputable section
open Finset Real
namespace AdS5CFT4.Localization.ExteriorDilute
variable {ι:Type*} [DecidableEq ι]

def third(s:Finset ι)(w:ι → ℝ):ℝ:=∑i∈s,w i^3
def tripleCollision(s:Finset ι)(w:ι → ℝ):ℝ:=third s w/(total s w)^3

theorem two_exact(s:Finset ι)(w:ι → ℝ)(S:0<total s w):
    prob s w 2=1-collision s w:=by
  have E:=marked_recurrence s w 0
  simp only [Nat.cast_zero,zero_add,one_mul,elem_zero,mul_one] at E
  have H:=marked_recurrence s w 1
  have T:∑i∈s,w i*elem (s.erase i) w 1=total s w*elem s w 1-second s w:=by
    unfold total second
    rw [sum_mul,←sum_sub_distrib]
    apply sum_congr rfl
    intro i I
    rw [elem_erase s w I 0,elem_zero]
    ring
  have E0:elem s w 1=total s w:=E
  rw [T,E0] at H
  unfold prob collision
  norm_num [Nat.factorial] at H ⊢
  field_simp [S.ne']
  nlinarith [H]

theorem third_bound(s:Finset ι)(w:ι → ℝ)(W:∀i∈s,0≤w i):
    third s w≤second s w*sqrt (second s w):=by
  have E(i:ι)(I:i∈s):w i≤sqrt (second s w):=by
    have H:w i^2≤second s w:=by unfold second;exact single_le_sum (fun j _=>sq_nonneg (w j)) I
    rw [←sqrt_sq (W i I)]
    exact sqrt_le_sqrt H
  unfold third
  change (∑i∈s,w i^3)≤(∑i∈s,w i^2)*sqrt (second s w)
  rw [sum_mul]
  apply sum_le_sum
  intro i I
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (E i I) (sq_nonneg (w i))

lemma tripleCollision_bound(s:Finset ι)(w:ι → ℝ)(W:∀i∈s,0≤w i)(S:0<total s w):
    tripleCollision s w≤collision s w*sqrt (collision s w):=by
  unfold tripleCollision collision
  rw [sqrt_div (show 0≤second s w by unfold second;positivity),sqrt_sq S.le]
  calc
    _≤(second s w*sqrt (second s w))/(total s w)^3:=
      div_le_div_of_nonneg_right (third_bound s w W) (pow_nonneg S.le _)
    _=_:=by field_simp [S.ne'] <;> ring

lemma marked_three(s:Finset ι)(w:ι → ℝ)(k:ℕ):
    ((k:ℝ)+3)*elem s w (k+3)=
      total s w*elem s w (k+2)-second s w*elem s w (k+1)+
        ∑i∈s,w i^3*elem (s.erase i) w k:=by
  have H:=marked_recurrence s w (k+2)
  push_cast at H
  rw [show (k:ℝ)+2+1=k+3 by ring] at H
  rw [H,total,second,sum_mul,sum_mul,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i I
  rw [elem_erase s w I (k+1),elem_erase s w I k]
  ring

lemma normalized_three(s:Finset ι)(w:ι → ℝ)(S:0<total s w)(k:ℕ):
    prob s w (k+3)=prob s w (k+2)-((k:ℝ)+2)*collision s w*prob s w (k+1)+
      ((k+2).factorial:ℝ)/(total s w)^(k+3)*
        (∑i∈s,w i^3*elem (s.erase i) w k):=by
  have H:=marked_three s w k
  have T:prob s w (k+3)=((k+2).factorial:ℝ)/(total s w)^(k+3)*(((k:ℝ)+3)*elem s w (k+3)):=by
    unfold prob
    rw [show k+3=k+2+1 by omega,Nat.factorial_succ]
    push_cast
    ring
  rw [T,H,mul_add,mul_sub]
  unfold prob collision
  rw [show (k+2).factorial=(k+1+1)*(k+1).factorial by rw [Nat.factorial_succ]]
  push_cast
  simp only [pow_succ]
  field_simp [S.ne'] <;> ring

theorem first_collision_delta(s:Finset ι)(w:ι → ℝ)(W:∀i∈s,0≤w i)(S:0<total s w)(k:ℕ):
    ((k:ℝ)+2)*collision s w*prob s w (k+1)-
        ((k:ℝ)+2)*((k:ℝ)+1)*tripleCollision s w ≤ prob s w (k+2)-prob s w (k+3) ∧
    prob s w (k+2)-prob s w (k+3) ≤ ((k:ℝ)+2)*collision s w*prob s w (k+1):=by
  rw [normalized_three s w S k]
  let R:=((k+2).factorial:ℝ)/(total s w)^(k+3)
  have C:0≤∑i∈s,w i^3*elem (s.erase i) w k:=by
    apply sum_nonneg
    intro i I
    exact mul_nonneg (pow_nonneg (W i I) _) (elem_nonneg _ _ (fun j J=>W j (mem_of_mem_erase J)) _)
  have D:(∑i∈s,w i^3*elem (s.erase i) w k)≤third s w*elem s w k:=by
    rw [third,sum_mul]
    apply sum_le_sum
    intro i I
    exact mul_le_mul_of_nonneg_left (erase_le s w W I k) (pow_nonneg (W i I) _)
  have E:R*(third s w*elem s w k)=((k:ℝ)+2)*((k:ℝ)+1)*tripleCollision s w*prob s w k:=by
    unfold R tripleCollision prob
    rw [show k+2=k+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    simp only [pow_succ]
    field_simp [S.ne'] <;> ring
  have P:0≤R:=by unfold R;positivity
  have V:=mul_le_mul_of_nonneg_left D P
  rw [E] at V
  have L:=mul_nonneg P C
  have T3:0≤third s w:=sum_nonneg (fun i I=>pow_nonneg (W i I) _)
  have Tc:0≤tripleCollision s w:=div_nonneg T3 (pow_nonneg S.le _)
  have M:=mul_le_mul_of_nonneg_left (all_prob_upper s w W S k)
    (show 0≤((k:ℝ)+2)*((k:ℝ)+1)*tripleCollision s w by positivity)
  change R*(∑i∈s,w i^3*elem (s.erase i) w k)≤_ at V
  change _ ≤ prob s w (k+2)-(prob s w (k+2)-((k:ℝ)+2)*collision s w*prob s w (k+1)+
      R*(∑i∈s,w i^3*elem (s.erase i) w k)) ∧
      prob s w (k+2)-(prob s w (k+2)-((k:ℝ)+2)*collision s w*prob s w (k+1)+
      R*(∑i∈s,w i^3*elem (s.erase i) w k)) ≤ _
  constructor <;> linarith only [V,M,L]

#print axioms two_exact
#print axioms tripleCollision_bound
#print axioms first_collision_delta
end AdS5CFT4.Localization.ExteriorDilute
