import AdS5CFT4.Localization.IndexHaarInfiniteMeasure

/-! A pointwise source amplification inequality. A small tail is not
estimated by N² when the rank is moving: amplify its positive
coefficients by 1+δ⁻¹ and apply the actual measured finite-index bound.
The δ outside the integral is what yields uniform cutoff control. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Finset Real
noncomputable section

def absCoeff(c:ℕ→ℝ):ℕ→ℝ:=fun i=>|c i|
def tailSource {N:ℕ}(c:ℕ→ℝ)(K L:ℕ)(x:Fin N→ℝ):ℝ:=
  ∑i∈Ico K L,source (absCoeff c) i x
def boosted(c:ℕ→ℝ)(K:ℕ)(δ:ℝ)(i:ℕ):ℝ:=
    absCoeff c i*(if i<K then 1 else 1+δ⁻¹)

theorem abs_source_eq {N:ℕ}(c:ℕ→ℝ)(i:ℕ)(x:Fin N→ℝ):
    |source c i x|=source (absCoeff c) i x:=by
  unfold source absCoeff
  rw [abs_mul,abs_of_nonneg (winding_nonneg i x)]

theorem abs_source_nonneg {N:ℕ}(c:ℕ→ℝ)(i:ℕ)(x:Fin N→ℝ):
    0 ≤ source (absCoeff c) i x:=by
  rw [←abs_source_eq];exact abs_nonneg _

theorem cut_abs_le {N:ℕ}(c:ℕ→ℝ)(K:ℕ)(x:Fin N→ℝ):
    cutSource c K x ≤ cutSource (absCoeff c) K x:=by
  unfold cutSource
  apply sum_le_sum;intro i _
  rw [←abs_source_eq]
  exact le_abs_self _

theorem cut_split {N:ℕ}(c:ℕ→ℝ){K L:ℕ}(H:K ≤ L)(x:Fin N→ℝ):
    cutSource c L x=cutSource c K x+∑i∈Ico K L,source c i x:=by
  unfold cutSource
  rw [sum_range_add_sum_Ico _ H]

theorem tail_nonneg {N:ℕ}(c:ℕ→ℝ)(K L:ℕ)(x:Fin N→ℝ):0 ≤ tailSource c K L x:=
  sum_nonneg (fun i _=>abs_source_nonneg c i x)

theorem cut_diff_le {N:ℕ}(c:ℕ→ℝ){K L:ℕ}(H:K ≤ L)(x:Fin N→ℝ):
    |cutSource c L x-cutSource c K x| ≤ tailSource c K L x:=by
  rw [cut_split c H,add_sub_cancel_left]
  unfold tailSource
  simp_rw [←abs_source_eq]
  exact abs_sum_le_sum_abs _ _

theorem abs_cut_boost {N:ℕ}(c:ℕ→ℝ){K L:ℕ}(H:K ≤ L){δ:ℝ}(x:Fin N→ℝ):
    cutSource (boosted c K δ) L x=cutSource (absCoeff c) L x+tailSource c K L x/δ:=by
  rw [cut_split (boosted c K δ) H,cut_split (absCoeff c) H]
  have E:cutSource (boosted c K δ) K x=cutSource (absCoeff c) K x:=by
    unfold cutSource
    apply sum_congr rfl;intro i I
    simp [source,boosted,mem_range.mp I]
  have F:(∑i∈Ico K L,source (boosted c K δ) i x)=
      tailSource c K L x+tailSource c K L x/δ:=by
    unfold tailSource
    rw [sum_div,←sum_add_distrib]
    apply sum_congr rfl;intro i I
    simp [source,boosted,not_lt_of_ge (mem_Ico.mp I).1,div_eq_mul_inv]
    ring
  rw [E,F];unfold tailSource;ring

theorem exp_diff_one {s t A:ℝ}(H:t ≤ s)(HS:s ≤ A):
    exp s-exp t ≤ exp A*(s-t):=by
  have E:exp t=exp s*exp (t-s):=by rw [←exp_add];congr 1;ring
  have D:=add_one_le_exp (t-s)
  have F:1-exp (t-s) ≤ s-t:=by linarith
  rw [E,←mul_one_sub]
  exact (mul_le_mul_of_nonneg_left F (exp_nonneg s)).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr HS) (sub_nonneg.mpr H))

theorem exp_diff_le {s t A:ℝ}(HS:s ≤ A)(HT:t ≤ A):
    |exp s-exp t| ≤ exp A*|s-t|:=by
  rcases le_total t s with H|H
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr H)),abs_of_nonneg (sub_nonneg.mpr H)]
    exact exp_diff_one H HS
  · rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr H)),abs_of_nonpos (sub_nonpos.mpr H)]
    rw [neg_sub,neg_sub]
    exact exp_diff_one H HT

theorem boosted_exp_difference {N:ℕ}(c:ℕ→ℝ){K L:ℕ}(H:K ≤ L){δ:ℝ}(D:0<δ)(x:Fin N→ℝ):
    |exp (cutSource c L x)-exp (cutSource c K x)| ≤ δ*exp (cutSource (boosted c K δ) L x):=by
  let A:=cutSource (absCoeff c) L x
  let T:=tailSource c K L x
  have B:cutSource c K x ≤ A:=by
    apply (cut_abs_le c K x).trans
    dsimp [A]
    rw [cut_split (absCoeff c) H]
    exact le_add_of_nonneg_right (tail_nonneg c K L x)
  have E:=exp_diff_le (cut_abs_le c L x) B
  have U:=cut_diff_le c H x
  have Y:T ≤ δ*exp (T/δ):=by
    have J:T/δ ≤ exp (T/δ):=by linarith [add_one_le_exp (T/δ)]
    have M:=mul_le_mul_of_nonneg_left J D.le
    rwa [mul_div_cancel₀ _ D.ne'] at M
  calc
    _ ≤ exp A*|cutSource c L x-cutSource c K x|:=E
    _ ≤ exp A*T:=mul_le_mul_of_nonneg_left U (exp_nonneg _)
    _ ≤ exp A*(δ*exp (T/δ)):=mul_le_mul_of_nonneg_left Y (exp_nonneg _)
    _=δ*exp (cutSource (boosted c K δ) L x):=by
      rw [abs_cut_boost c H,exp_add];dsimp [A,T];ring

#print axioms boosted_exp_difference
end
end AdS5CFT4.Localization.IndexHaarStable
