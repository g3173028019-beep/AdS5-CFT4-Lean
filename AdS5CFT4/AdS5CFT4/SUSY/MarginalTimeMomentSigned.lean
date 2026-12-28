import AdS5CFT4.SUSY.MarginalTimeMomentParts

/-! Physical excitation/de-excitation moment read. The
first inverse gap is signed (curvature); the second
inverse gap is unsigned (projected quantum geometry).
Both are genuine convergent, spectrally directed
Euclidean time integrations. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalTimeMoment
open Real Set MeasureTheory
variable {I:Type*}[Countable I]

def inverseMoment(d:Data I)(k:ℕ)(i:I):ℂ:=
  cross d i*((k.factorial/|d.gap i| ^(k+1):ℝ):ℂ)

lemma inverseMoment_abs(d:Data I)(k:ℕ):
    Summable (fun i=>‖inverseMoment d k i‖):=by
  apply ((cross_summable d).mul_right (k.factorial/d.δ^(k+1))).of_nonneg_of_le (fun _=>norm_nonneg _)
  intro i
  unfold inverseMoment
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity [d.positive])
      (pow_le_pow_left₀ d.positive.le (d.isolated i) _)) (norm_nonneg _)

def directedFirst(d:Data I):ℂ:=
  (∫t in Ioi (0:ℝ),rawPart d (above d) t)-
  (∫t in Ioi (0:ℝ),rawPart d (below d) (-t))

def directedSecond(d:Data I):ℂ:=
  (∫t in Ioi (0:ℝ),(t:ℂ)*rawPart d (above d) t)+
  (∫t in Ioi (0:ℝ),(t:ℂ)*rawPart d (below d) (-t))

lemma actual_upper_moment(d:Data I)(k:ℕ):
    (∫t in Ioi (0:ℝ),(t^k:ℝ)*rawPart d (above d) t)=∑'i,inverseMoment (upper d) k i:=by
  simp_rw [actual_upper_time]
  exact actual_stable_time_moment (upper d) k

lemma actual_lower_moment(d:Data I)(k:ℕ):
    (∫t in Ioi (0:ℝ),(t^k:ℝ)*rawPart d (below d) (-t))=∑'i,inverseMoment (lower d) k i:=by
  simp_rw [actual_lower_reverse_time]
  exact actual_stable_time_moment (lower d) k

theorem actual_directed_first(d:Data I):
    directedFirst d=∑'i,cross d i/(d.gap i:ℂ):=by
  unfold directedFirst
  have U:=actual_upper_moment d 0
  have L:=actual_lower_moment d 0
  simp only [pow_zero,Complex.ofReal_one,one_mul] at U L
  rw [U,L,←(inverseMoment_abs (upper d) 0).of_norm.tsum_sub (inverseMoment_abs (lower d) 0).of_norm]
  apply tsum_congr
  intro i
  unfold inverseMoment upper lower
  rw [filtered_cross,filtered_cross]
  simp only [filterData,Nat.factorial_zero,Nat.cast_one,Nat.zero_add,pow_one]
  by_cases H:above d i
  · have J:¬below d i:=by unfold above at H;unfold below;linarith
    simp [H,J,abs_of_pos (show 0<d.gap i from H),div_eq_mul_inv]
  · have J:below d i:=lt_of_le_of_ne (le_of_not_gt H) (gap_nonzero d i)
    simp [H,J,abs_of_neg (show d.gap i<0 from J)]
    push_cast
    ring

theorem actual_directed_second(d:Data I):
    directedSecond d=∑'i,cross d i/(d.gap i:ℂ)^2:=by
  unfold directedSecond
  have U:=actual_upper_moment d 1
  have L:=actual_lower_moment d 1
  simp only [pow_one] at U L
  rw [U,L,←(inverseMoment_abs (upper d) 1).of_norm.tsum_add (inverseMoment_abs (lower d) 1).of_norm]
  apply tsum_congr
  intro i
  unfold inverseMoment upper lower
  rw [filtered_cross,filtered_cross]
  simp only [filterData,Nat.factorial_one,Nat.cast_one]
  by_cases H:above d i
  · have J:¬below d i:=by unfold above at H;unfold below;linarith
    simp [H,J,abs_of_pos (show 0<d.gap i from H),div_eq_mul_inv]
  · have J:below d i:=lt_of_le_of_ne (le_of_not_gt H) (gap_nonzero d i)
    simp [H,J,abs_of_neg (show d.gap i<0 from J),div_eq_mul_inv]

#print axioms actual_directed_first
#print axioms actual_directed_second
end AdS5CFT4.SUSY.MarginalTimeMoment
