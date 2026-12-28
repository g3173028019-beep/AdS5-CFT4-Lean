import AdS5CFT4.SUSY.MarginalShortResidueCoeff
/-! Genuine coefficient domination in a neighborhood of the
shortening wall. Real lower Pochhammer factors stay positive
after the one necessary shift, and arbitrary real upper
parameters (including terminating values) are covered. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Filter MarginalDescendant
open scoped Topology

lemma rise_monotone_pos{a b:ℝ}(ha:0<a)(hab:a≤b)(n:ℕ):rise a n≤rise b n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   rw [rise_succ,rise_succ]
   exact mul_le_mul ih (by linarith) (by positivity) (rise_pos (ha.trans_le hab) n).le
lemma rise_abs_bound{a b:ℝ}(hab:|a|≤b)(n:ℕ):|rise a n|≤rise b n:=by
 have B:0≤b:=(abs_nonneg _).trans hab
 induction n with
 | zero=>simp [rise]
 | succ n ih=>
   rw [rise_succ,rise_succ,abs_mul]
   have A:|a+(n:ℝ)|≤b+n:=(abs_add_le _ _).trans (by rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)];linarith)
   exact mul_le_mul ih A (abs_nonneg _) ((abs_nonneg _).trans ih)
lemma rise_sq_bound{a b:ℝ}(hab:|a|≤b)(n:ℕ):rise a n^2≤rise b n^2:=by
 have H:=pow_le_pow_left₀ (abs_nonneg (rise a n)) (rise_abs_bound hab n) 2
 rwa [sq_abs] at H
lemma rise_sq_scalar_bound{a b:ℝ}(hab:|a|≤b):a^2≤b^2:=by
 have H:=pow_le_pow_left₀ (abs_nonneg a) hab 2
 rwa [sq_abs] at H

lemma lowResidue_nonneg{g:ℝ}(hg:0≤g)(s:ℝ)(n:ℕ):0≤lowResidue g s n:=by
 unfold lowResidue;positivity [rise_pos (show 0<2*g+1 by positivity) n]
theorem lowResidue_major{g:ℝ}(hg:0≤g)(hg1:g≤1)(s:ℝ)(n:ℕ):
 lowResidue g s n≤(|s|+1)^2*coeff 1 (|s|+1) n:=by
 have A:|g+s|≤|s|+1:=(abs_add_le _ _).trans (by rw [abs_of_nonneg hg];linarith)
 have B:|g+s+1|≤|s|+2:=(abs_add_le _ _).trans (by rw [abs_one];linarith)
 have C:=rise_sq_scalar_bound A
 have D:=rise_sq_bound B n
 have E:=rise_monotone_pos zero_lt_one (show (1:ℝ)≤2*g+1 by linarith) n
 have F:0<rise 1 n:=rise_pos zero_lt_one _
 have H:0<((n+1).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos (n+1)
 unfold lowResidue coeff
 rw [show (1:ℝ)+(|s|+1)=|s|+2 by ring,show (2:ℝ)*1=2 by norm_num,rise_two]
 calc
   _≤(g+s)^2*rise (g+s+1) n^2/(rise 1 n*((n+1).factorial:ℝ)):=
     div_le_div_of_nonneg_left (by positivity) (mul_pos F H) (mul_le_mul_of_nonneg_right E H.le)
   _≤(|s|+1)^2*rise (|s|+2) n^2/(rise 1 n*((n+1).factorial:ℝ)):=
      div_le_div_of_nonneg_right (mul_le_mul C D (sq_nonneg _) (sq_nonneg _)) (mul_nonneg F.le H.le)
   _=_:=by rw [rise_one];ring

lemma highCoeff_major{h0 g:ℝ}(hh0:0<h0)(hg:0≤g)(hg1:g≤1)(s:ℝ)(n:ℕ):
 coeff (h0+g) s n≤coeff h0 (|s|+1) n:=by
 have A:|h0+g+s|≤h0+(|s|+1):=(abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity:h0+g≥0)];linarith)
 have B:=rise_sq_bound A n
 have D:=rise_monotone_pos (show 0<2*h0 by positivity) (show 2*h0≤2*(h0+g) by linarith) n
 have H:0<(n.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos n
 have P:0<rise (2*h0) n:=rise_pos (by positivity) _
 unfold coeff
 calc _≤rise (h0+g+s) n^2/(rise (2*h0) n*(n.factorial:ℝ)):=
      div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos P H) (mul_le_mul_of_nonneg_right D H.le)
      _≤_:=div_le_div_of_nonneg_right B (mul_nonneg P.le H.le)
#print axioms lowResidue_major
#print axioms highCoeff_major
end AdS5CFT4.SUSY.MarginalSpin
