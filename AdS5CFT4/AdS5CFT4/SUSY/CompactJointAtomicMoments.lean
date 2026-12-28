import AdS5CFT4.SUSY.CompactAtomicMomentMeasure
/-! Joint positive compact atomic moment inverse by two genuine
one-coordinate inversions. The second coordinate is held to each
measured integer moment in the first step; then each actual first
coordinate group supplies a new positive finite measure. This resolves
all two-coordinate aggregate weights without distinguishing identical
coordinates or assuming nonresonance. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearVisible
open Real Set Filter MeasureTheory
open scoped Topology Classical

def jointAtomGroup{ι:Type*}(q s w:ι→ℝ)(x y:ℝ):ℝ:=∑'i,if q i=x ∧ s i=y then w i else 0

theorem actual_joint_compact_inverse{ι κ:Type*}[Countable ι][Countable κ]
    (q s w:ι→ℝ)(q' s' w':κ→ℝ)
    (Q:∀i,q i∈Icc (0:ℝ) 1)(Q':∀j,q' j∈Icc (0:ℝ) 1)
    (R:∀i,s i∈Icc (0:ℝ) 1)(R':∀j,s' j∈Icc (0:ℝ) 1)
    (W:∀i,0≤w i)(W':∀j,0≤w' j)(S:Summable w)(S':Summable w')
    (H:∀n m:ℕ,(∑'i,w i*(q i)^n*(s i)^m)=∑'j,w' j*(q' j)^n*(s' j)^m):
    ∀x y,jointAtomGroup q s w x y=jointAtomGroup q' s' w' x y:=by
  have E(m:ℕ):atomGroup q (fun i=>w i*(s i)^m)=atomGroup q' (fun j=>w' j*(s' j)^m):=by
    apply actual_atomic_compact_inverse _ _ _ _ Q Q'
    · intro i;exact mul_nonneg (W i) (pow_nonneg (R i).1 _)
    · intro j;exact mul_nonneg (W' j) (pow_nonneg (R' j).1 _)
    · exact S.of_nonneg_of_le (fun i=>mul_nonneg (W i) (pow_nonneg (R i).1 _))
        (fun i=>mul_le_of_le_one_right (W i) (pow_le_one₀ (R i).1 (R i).2))
    · exact S'.of_nonneg_of_le (fun j=>mul_nonneg (W' j) (pow_nonneg (R' j).1 _))
        (fun j=>mul_le_of_le_one_right (W' j) (pow_le_one₀ (R' j).1 (R' j).2))
    · intro n
      convert H n m using 1 <;> (apply tsum_congr;intro i;ring)
  intro x y
  let w₀:ι→ℝ:=fun i=>if q i=x then w i else 0
  let w₁:κ→ℝ:=fun j=>if q' j=x then w' j else 0
  have L:atomGroup s w₀=atomGroup s' w₁:=by
    apply actual_atomic_compact_inverse _ _ _ _ R R'
    · intro i;unfold w₀;split_ifs <;> simp [W]
    · intro j;unfold w₁;split_ifs <;> simp [W']
    · exact actual_atomGroup_summable q w W S x
    · exact actual_atomGroup_summable q' w' W' S' x
    · intro m
      have F:=congrFun (E m) x
      unfold atomGroup at F
      convert F using 1 <;> (apply tsum_congr;intro i;dsimp only [w₀,w₁];split_ifs <;> simp)
  have F:=congrFun L y
  unfold jointAtomGroup atomGroup at *
  convert F using 1 <;> (apply tsum_congr;intro i;dsimp only [w₀,w₁];split_ifs <;> simp_all)

#print axioms actual_joint_compact_inverse
end AdS5CFT4.SUSY.CollinearVisible
