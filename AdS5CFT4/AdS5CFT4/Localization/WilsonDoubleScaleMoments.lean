import AdS5CFT4.Localization.WilsonDoubleScaleWeights
/-! Quantitative occupation concentration of the true Bessel
coefficient measure at arbitrary moving positive radius. A second
moment bound follows solely from the contiguous factorial identities
and a discrete Jensen bound, not a guessed local central limit. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.Localization.WilsonDoubleScale
def first(a:ℝ):ℝ:=∑'k:ℕ,(k:ℝ)*w a k
def second(a:ℝ):ℝ:=∑'k:ℕ,(k:ℝ)^2*w a k
def spread(a:ℝ):ℝ:=∑'k:ℕ,((k:ℝ)-a)^2*w a k
theorem recur (a:ℝ)(k:ℕ):
    ((k:ℝ)+1)*((k:ℝ)+2)*w a (k+1)=a^2*w a k:=by
  unfold w
  rw [Nat.factorial_succ (k+1),Nat.factorial_succ k,Nat.mul_succ,pow_add]
  push_cast
  have P:(k.factorial:ℝ)≠0:=by exact_mod_cast k.factorial_ne_zero
  field_simp
  <;> ring
theorem second_comb_summable(a:ℝ):Summable (fun k:ℕ↦(k:ℝ)*(k+1)*w a k):=by
  rw [←summable_nat_add_iff 1]
  simp only [Nat.cast_add,Nat.cast_one]
  simp_rw [show ∀k:ℕ,(k:ℝ)+1+1=(k:ℝ)+2 by intro;ring,recur]
  exact (w_summable a).mul_left _
theorem first_sum(a:ℝ):Summable (fun k:ℕ↦(k:ℝ)*w a k):=by
  apply (second_comb_summable a).of_nonneg_of_le (fun k↦by positivity [w_nonneg a k])
  intro k
  nlinarith only [mul_nonneg (sq_nonneg (k:ℝ)) (w_nonneg a k)]
theorem second_sum(a:ℝ):Summable (fun k:ℕ↦(k:ℝ)^2*w a k):=by
  apply (second_comb_summable a).of_nonneg_of_le (fun k↦by positivity [w_nonneg a k])
  intro k
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (w_nonneg a k)]
theorem spread_sum(a:ℝ):Summable (fun k:ℕ↦((k:ℝ)-a)^2*w a k):=by
  apply (((second_sum a).sub ((first_sum a).mul_left (2*a))).add ((w_summable a).mul_left (a^2))).congr
  intro k;ring
theorem adjacent(a:ℝ):first a+second a=a^2*Z a:=by
  rw [first,second,←(first_sum a).tsum_add (second_sum a)]
  simp_rw [show ∀k:ℕ,(k:ℝ)*w a k+(k:ℝ)^2*w a k=(k:ℝ)*(k+1)*w a k by intro;ring]
  rw [←(second_comb_summable a).sum_add_tsum_nat_add 1]
  simp only [sum_range_one,Nat.cast_zero,zero_mul,zero_add,Nat.cast_add,Nat.cast_one]
  simp_rw [show ∀k:ℕ,(k:ℝ)+1+1=(k:ℝ)+2 by intro;ring,recur]
  rw [tsum_mul_left,←z_eq]
theorem spread_exact(a:ℝ):spread a=second a-2*a*first a+a^2*Z a:=by
  unfold spread second first
  simp_rw [show ∀k:ℕ,((k:ℝ)-a)^2*w a k=(k:ℝ)^2*w a k-2*a*((k:ℝ)*w a k)+a^2*w a k by intro;ring]
  rw [(((second_sum a).sub ((first_sum a).mul_left _)).tsum_add ((w_summable a).mul_left _)),
    (second_sum a).tsum_sub ((first_sum a).mul_left _),tsum_mul_left,tsum_mul_left,z_eq]
theorem first_le {a:ℝ}(A:0≤a):first a≤a*Z a:=by
  by_cases H:a=0
  · subst a
    have H:=adjacent 0
    have P:0≤second 0:=tsum_nonneg (fun k↦by positivity [w_nonneg 0 k])
    norm_num at H ⊢
    linarith
  · have I:0<a:=lt_of_le_of_ne A (Ne.symm H)
    have Z0:=z_pos a
    -- Nonnegativity of the spread around a gives only a tighter upper bound.
    have P:0≤spread a:=tsum_nonneg (fun k↦by positivity [w_nonneg a k])
    rw [spread_exact] at P
    have B:=adjacent a
    have M:0≤first a:=tsum_nonneg (fun k↦by positivity [w_nonneg a k])
    by_contra! H
    have D:=mul_pos I (sub_pos.mpr H)
    nlinarith only [P,B,M,D]
theorem inverse_term_sum(a:ℝ):Summable (fun k:ℕ↦w a k/((k:ℝ)+2)):=by
  apply (w_summable a).of_nonneg_of_le (fun k↦div_nonneg (w_nonneg a k) (by positivity))
  intro k;exact div_le_self (w_nonneg a k) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
theorem first_inverse(a:ℝ):first a=a^2*∑'k:ℕ,w a k/((k:ℝ)+2):=by
  unfold first
  rw [←tsum_mul_left]
  rw [←((first_sum a).sum_add_tsum_nat_add 1)]
  simp only [sum_range_one,Nat.cast_zero,zero_mul,zero_add,Nat.cast_add,Nat.cast_one]
  apply tsum_congr;intro k
  have X:=recur a k
  have P:(k:ℝ)+2≠0:=by positivity
  field_simp
  linear_combination X
theorem tangent (a x:ℝ)(A:0≤a)(X:0≤x):
    2/(a+2)-(x+2)/(a+2)^2≤1/(x+2):=by
  have AP:0<a+2:=by linarith
  have XP:0<x+2:=by linarith
  field_simp [AP.ne',XP.ne']
  nlinarith only [sq_nonneg (x-a)]
theorem first_lower {a:ℝ}(A:0≤a):(a-2)*Z a≤first a:=by
  have L(k:ℕ): (2/(a+2)-(k+2:ℝ)/(a+2)^2)*w a k≤w a k/((k:ℝ)+2):=by
    have T:=mul_le_mul_of_nonneg_right (tangent a k A (by positivity)) (w_nonneg a k)
    convert T using 1 <;> ring
  have H:Summable (fun k:ℕ↦(2/(a+2)-(k+2:ℝ)/(a+2)^2)*w a k):=by
    apply (((w_summable a).mul_left (2/(a+2)-2/(a+2)^2)).sub
      ((first_sum a).mul_left ((a+2)^2)⁻¹)).congr
    intro k;ring
  have J:=H.tsum_le_tsum L (inverse_term_sum a)
  have E: (∑'k:ℕ,(2/(a+2)-(k+2:ℝ)/(a+2)^2)*w a k)=
      (2/(a+2)-2/(a+2)^2)*Z a-first a/(a+2)^2:=by
    simp_rw [show ∀k:ℕ,(2/(a+2)-(k+2:ℝ)/(a+2)^2)*w a k=
      (2/(a+2)-2/(a+2)^2)*w a k-((a+2)^2)⁻¹*((k:ℝ)*w a k) by intro;ring]
    rw [((w_summable a).mul_left _).tsum_sub ((first_sum a).mul_left _),tsum_mul_left,tsum_mul_left,
      ←z_eq,←first]
    ring
  rw [E] at J
  have AP:0<a+2:=by linarith
  have K:Z a/(a+2)≤∑'k:ℕ,w a k/((k:ℝ)+2):=by
    apply le_trans _ J
    have M:=first_le A
    field_simp [AP.ne']
    nlinarith only [M]
  have Y:=mul_le_mul_of_nonneg_left K (sq_nonneg a)
  rw [←first_inverse] at Y
  apply le_trans _ Y
  field_simp [AP.ne']
  nlinarith only [z_pos a]
theorem spread_bound {a:ℝ}(A:0≤a):spread a≤4*a*Z a:=by
  have P:=first_lower A
  have H:=adjacent a
  have M:0≤first a:=tsum_nonneg (fun k↦by positivity [w_nonneg a k])
  rw [spread_exact]
  nlinarith only [H,M,mul_le_mul_of_nonneg_left P A]
#print axioms spread_bound
end AdS5CFT4.Localization.WilsonDoubleScale
