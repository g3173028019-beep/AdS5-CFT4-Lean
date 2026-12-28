import AdS5CFT4.Perturbative.AdjointReggeAngularModes

/-! Actual nonzero angular harmonic of the literal double-log
profile. Split the measured convolution into the finite same-sign
partition and two identical opposite-sign infinite tails. -/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointRegge
open Real MeasureTheory Finset

def pm(r:ℝ)(k m:ℕ):ℝ:=coeff r m*logMode r ((k:ℤ)-(m+1))
def pp(r:ℝ)(k m:ℕ):ℝ:=coeff r m*logMode r ((k:ℤ)+(m+1))
def tail(r:ℝ)(k m:ℕ):ℝ:=coeff r m*coeff r (m+k)
def finitePart(r:ℝ)(k:ℕ):ℝ:=∑m∈range k,coeff r m*coeff r (k-1-m)

theorem mode_abs_le_one {r:ℝ}(R:0≤r)(H:r≤1)(k:ℤ):|logMode r k|≤1:=by
  unfold logMode
  split_ifs
  · norm_num
  · exact (coeff_bound R _).trans (pow_le_one₀ R H)

theorem pm_sum {r:ℝ}(R:0≤r)(H:r<1)(k:ℕ):Summable (pm r k):=by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (coeff_abs R H)
  intro m
  unfold pm;rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (mode_abs_le_one R H.le _)

theorem pp_sum {r:ℝ}(R:0≤r)(H:r<1)(k:ℕ):Summable (pp r k):=by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (coeff_abs R H)
  intro m
  unfold pp;rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (mode_abs_le_one R H.le _)

theorem mode_pos(r:ℝ)(k:ℕ):logMode r ((k:ℤ)+1)=coeff r k:=by
  change logMode r ((k+1:ℕ):ℤ)=_
  unfold logMode
  simp only [Int.natCast_eq_zero,Nat.succ_ne_zero,if_false,Int.natAbs_natCast,Nat.succ_sub_one]

theorem mode_neg(r:ℝ)(k:ℕ):logMode r (-((k:ℤ)+1))=coeff r k:=by
  unfold logMode
  have N:(-((k:ℤ)+1))≠0:=by omega
  rw [if_neg N,Int.natAbs_neg]
  change coeff r (((k+1:ℕ):ℤ).natAbs-1)=_
  rw [Int.natAbs_natCast,Nat.succ_sub_one]

theorem pp_eq(r:ℝ)(k m:ℕ):pp r k m=tail r k m:=by
  unfold pp tail
  rw [show (k:ℤ)+(m+1)=((m+k:ℕ):ℤ)+1 by push_cast;ring,mode_pos]

theorem pm_shift(r:ℝ)(k m:ℕ):pm r k (m+k)=tail r k m:=by
  unfold pm tail
  rw [show (k:ℤ)-((m+k:ℕ)+1)=-((m:ℤ)+1) by push_cast;ring,mode_neg]
  ring

theorem pm_last(r:ℝ)(k:ℕ):pm r (k+1) k=0:=by
  unfold pm logMode
  push_cast
  simp

theorem pm_inside(r:ℝ){k m:ℕ}(M:m<k):
    pm r (k+1) m=coeff r m*coeff r (k-1-m):=by
  unfold pm
  have E:((k+1:ℕ):ℤ)-(m+1)=((k-1-m:ℕ):ℤ)+1:=by omega
  rw [E,mode_pos]

theorem actual_split_convolution {r:ℝ}(R:0≤r)(H:r<1)(k:ℕ):
    avg (fun θ=>cw (k+1) θ*(diskLog r θ*diskLog r θ))=
      finitePart r k+2*∑'m,tail r (k+1) m:=by
  rw [actual_log_square_mode R H]
  have E:(fun m:ℕ=>coeff r m*(logMode r (((k:ℤ)+1)-(m+1))+logMode r ((k+1)+(m+1))))=
      fun m=>pm r (k+1) m+pp r (k+1) m:=by
    funext m;unfold pm pp;push_cast;ring
  rw [E,(pm_sum R H (k+1)).tsum_add (pp_sum R H (k+1))]
  rw [←(pm_sum R H (k+1)).sum_add_tsum_nat_add (k+1),Finset.sum_range_succ,pm_last,add_zero]
  have F:(∑m∈range k,pm r (k+1) m)=finitePart r k:=by
    unfold finitePart;apply sum_congr rfl
    intro m M;exact pm_inside r (mem_range.mp M)
  rw [F];simp_rw [pm_shift,pp_eq];ring

theorem actual_product_mode {x:ℝ}(X:0<x)(k:ℕ):
    avg (fun θ=>cw (k+1) θ*logProduct x θ)=
      finitePart (exp (-x)) k+2*∑'m,tail (exp (-x)) (k+1) m+
        2*x*coeff (exp (-x)) k:=by
  let r:=exp (-x)
  have R:0≤r:=(exp_pos _).le
  have H:r<1:=exp_lt_one_iff.mpr (neg_lt_zero.mpr X)
  have E:(fun θ=>cw (k+1) θ*logProduct x θ)=
      fun θ=>cw (k+1) θ*(diskLog r θ*diskLog r θ)+2*x*(cw (k+1) θ*diskLog r θ):=by
    funext θ;unfold logProduct innerProfile r;ring
  have W:Continuous (cw (k+1)):=by unfold cw;fun_prop
  have F:Continuous (fun θ=>cw (k+1) θ*(diskLog r θ*diskLog r θ)):=
    W.mul ((diskLog_cont R H).mul (diskLog_cont R H))
  have G:Continuous (fun θ=>2*x*(cw (k+1) θ*diskLog r θ)):=
    (W.mul (diskLog_cont R H)).const_mul _
  rw [E,avg_add F G,avg_const_mul,actual_split_convolution R H,actual_logMode R H,mode_pos]

#print axioms actual_split_convolution
#print axioms actual_product_mode
end AdS5CFT4.Perturbative.AdjointRegge
