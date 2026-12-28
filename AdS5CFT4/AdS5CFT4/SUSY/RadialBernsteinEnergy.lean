import AdS5CFT4.SUSY.RadialBernsteinFilter
import AdS5CFT4.SUSY.RadialSpectralLaplaceInverse
/-! Move the exact binomial filter to the original positive CFT radial
transfer coordinate. f is the summable reference OPE weight at a positive
Euclidean time t₀ (hence the sample at n=0 is finite). There is no assumed
upper energy cutoff. A zero-weight gap (a,b) is the physical input. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialSpectralInverse
open Filter BigOperators Set Real
open scoped unitInterval Classical

def transfer(h:ℝ)(H:0≤h)(e:ℝ):I:=
  ⟨exp (-h*max e 0),(exp_pos _).le,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_right _ _))⟩

lemma transfer_read(h:ℝ)(H:0≤h)(e:ℝ)(E:0≤e):(transfer h H e:ℝ)=exp (-h*e):=by
  simp [transfer,max_eq_left E]

def threshold(h a b:ℝ):ℝ:=(exp (-h*a)+exp (-h*b))/2

def transferGap(h a b:ℝ):ℝ:=(exp (-h*a)-exp (-h*b))/2

lemma transferGap_pos(h a b:ℝ)(H:0<h)(G:a<b):0<transferGap h a b:=by
  unfold transferGap
  have E:exp (-h*b)<exp (-h*a):=exp_lt_exp.mpr (by nlinarith)
  linarith

def cutoffCell(f:ℝ→ℝ)(a e:ℝ):ℝ:=if e≤a then f e else 0

def cutoffWeight(f:ℝ→ℝ)(a:ℝ):ℝ:=∑'e,cutoffCell f a e

def filteredCell(f:ℝ→ℝ)(h:ℝ)(H:0≤h)(n:ℕ)(c e:ℝ):ℝ:=f e*highFilter n c (transfer h H e)

def filteredWeight(f:ℝ→ℝ)(h:ℝ)(H:0≤h)(n:ℕ)(c:ℝ):ℝ:=∑'e,filteredCell f h H n c e

lemma cutoff_summable(f:ℝ→ℝ)(F:Summable f)(P:∀e,0≤f e)(a:ℝ):Summable (cutoffCell f a):=
  F.of_nonneg_of_le (fun e=>by unfold cutoffCell;split_ifs <;> simp [P])
    (fun e=>by unfold cutoffCell;split_ifs <;> simp [P])

lemma filtered_summable(f:ℝ→ℝ)(F:Summable f)(P:∀e,0≤f e)(h:ℝ)(H:0≤h)(n:ℕ)(c:ℝ):
    Summable (filteredCell f h H n c):=
  F.of_nonneg_of_le (fun e=>mul_nonneg (P e) (high_filter_nonneg _ _ _))
    (fun e=>mul_le_of_le_one_right (P e) (high_filter_le_one _ _ _))

lemma actual_filter_cell_error(f:ℝ→ℝ)(P:∀e,0≤f e)(L:∀e<0,f e=0)
    (h:ℝ)(H:0<h)(a b:ℝ)(G:a<b)(Z:∀e,a<e→e<b→f e=0)(n:ℕ)(N:n≠0)(e:ℝ):
    ‖filteredCell f h H.le n (threshold h a b) e-cutoffCell f a e‖≤
      f e*(1/(4*(n:ℝ)*transferGap h a b^2)):=by
  by_cases V:f e=0
  · simp [filteredCell,cutoffCell,V]
  have E:0≤e:=le_of_not_gt fun h=>V (L e h)
  have D:=transferGap_pos h a b H G
  by_cases K:e≤a
  · have X:threshold h a b+transferGap h a b≤(transfer h H.le e:ℝ):=by
      rw [transfer_read h H.le e E]
      unfold threshold transferGap
      have J:exp (-h*a)≤exp (-h*e):=exp_le_exp.mpr (by nlinarith)
      linarith
    have B:=actual_high_filter_above n N (threshold h a b) (transferGap h a b) D (transfer h H.le e) X
    have C:0≤f e*(1-highFilter n (threshold h a b) (transfer h H.le e)):=
      mul_nonneg (P e) (sub_nonneg.mpr (high_filter_le_one _ _ _))
    rw [filteredCell,cutoffCell,if_pos K,
      show f e*highFilter n (threshold h a b) (transfer h H.le e)-f e=
        -(f e*(1-highFilter n (threshold h a b) (transfer h H.le e))) by ring,
      norm_neg,Real.norm_of_nonneg C]
    exact mul_le_mul_of_nonneg_left B (P e)
  · have Kb:b≤e:=le_of_not_gt fun J=>V (Z e (lt_of_not_ge K) J)
    have X:(transfer h H.le e:ℝ)≤threshold h a b-transferGap h a b:=by
      rw [transfer_read h H.le e E]
      unfold threshold transferGap
      have J:exp (-h*e)≤exp (-h*b):=exp_le_exp.mpr (by nlinarith)
      linarith
    rw [filteredCell,cutoffCell,if_neg K,sub_zero,Real.norm_of_nonneg (mul_nonneg (P e) (high_filter_nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_left (actual_high_filter_below n N (threshold h a b) _ D _ X) (P e)

theorem actual_cutoff_weight_error(f:ℝ→ℝ)(F:Summable f)(P:∀e,0≤f e)(L:∀e<0,f e=0)
    (h:ℝ)(H:0<h)(a b:ℝ)(G:a<b)(Z:∀e,a<e→e<b→f e=0)(n:ℕ)(N:n≠0):
    ‖filteredWeight f h H.le n (threshold h a b)-cutoffWeight f a‖≤
      (∑'e,f e)/(4*(n:ℝ)*transferGap h a b^2):=by
  unfold filteredWeight cutoffWeight
  rw [←(filtered_summable f F P h H.le n _).tsum_sub (cutoff_summable f F P a)]
  have B:=actual_filter_cell_error f P L h H a b G Z n N
  have S:Summable (fun e=>‖filteredCell f h H.le n (threshold h a b) e-cutoffCell f a e‖):=
    (F.mul_right _).of_nonneg_of_le (fun e=>norm_nonneg _) B
  calc
    _≤∑'e,‖filteredCell f h H.le n (threshold h a b) e-cutoffCell f a e‖:=norm_tsum_le_tsum_norm S
    _≤∑'e,f e*(1/(4*(n:ℝ)*transferGap h a b^2)):=S.tsum_le_tsum B (F.mul_right _)
    _=_:=by rw [tsum_mul_right];ring

#print axioms actual_filter_cell_error
#print axioms actual_cutoff_weight_error
end AdS5CFT4.SUSY.RadialSpectralInverse
