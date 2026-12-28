import AdS5CFT4.SUSY.CompactPositiveMomentDetermination
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
/-! Actual countable positive atomic compact moment inverse. Coincident
coordinates are deliberately summed as physical aggregate weights;
no nondegeneracy or local finiteness of the atomic support is required. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearVisible
open Real Set Filter MeasureTheory CollinearCauchy
open scoped Topology ENNReal Classical

def atomMeasure{ι:Type*}(q w:ι→ℝ):Measure ℝ:=Measure.sum (fun i=>ENNReal.ofReal (w i) • Measure.dirac (q i))
def atomGroup{ι:Type*}(q w:ι→ℝ)(x:ℝ):ℝ:=∑'i,if q i=x then w i else 0

lemma actual_atomMeasure_mass{ι:Type*}(q w:ι→ℝ)(W:∀i,0≤w i)(S:Summable w):
    atomMeasure q w univ=ENNReal.ofReal (∑'i,w i):=by
  unfold atomMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ,ENNReal.ofReal_tsum_of_nonneg W S]
  simp

lemma actual_atomMeasure_finite{ι:Type*}(q w:ι→ℝ)(W:∀i,0≤w i)(S:Summable w):
    IsFiniteMeasure (atomMeasure q w):=⟨by rw [actual_atomMeasure_mass q w W S];exact ENNReal.ofReal_lt_top⟩

lemma actual_atomMeasure_support{ι:Type*}(q w:ι→ℝ)(Q:∀i,q i∈Icc (0:ℝ) 1):
    ∀ᵐ x ∂atomMeasure q w,x∈Icc (0:ℝ) 1:=by
  rw [ae_iff]
  change atomMeasure q w (Icc (0:ℝ) 1)ᶜ=0
  unfold atomMeasure
  rw [Measure.sum_apply _ (measurableSet_Icc.compl)]
  have F(i:ι):(ENNReal.ofReal (w i) • Measure.dirac (q i)) (Icc (0:ℝ) 1)ᶜ=0:=by
    simp [Measure.dirac_apply' _ measurableSet_Icc.compl,Q i]
  simp_rw [F];simp

lemma actual_atomMeasure_read{ι:Type*}[Countable ι](q w:ι→ℝ)(W:∀i,0≤w i)(n:ℕ):
    (∫x,x^n ∂atomMeasure q w)=∑'i,w i*(q i)^n:=by
  unfold atomMeasure
  rw [integral_sum_dirac (fun _=>ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (W _),smul_eq_mul]

lemma actual_atomGroup_summable{ι:Type*}(q w:ι→ℝ)(W:∀i,0≤w i)(S:Summable w)(x:ℝ):
    Summable (fun i=>if q i=x then w i else 0):=
  S.of_nonneg_of_le (fun i=>by split_ifs <;> simp [W]) (fun i=>by split_ifs <;> simp [W])

lemma actual_atomGroup_read{ι:Type*}(q w:ι→ℝ)(W:∀i,0≤w i)(S:Summable w)(x:ℝ):
    atomMeasure q w {x}=ENNReal.ofReal (atomGroup q w x):=by
  unfold atomMeasure atomGroup
  rw [Measure.sum_apply _ (measurableSet_singleton x),
    ENNReal.ofReal_tsum_of_nonneg (fun i=>by split_ifs <;> simp [W]) (actual_atomGroup_summable q w W S x)]
  apply tsum_congr
  intro i
  by_cases E:q i=x
  · simp [E]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton x),E]

theorem actual_atomic_compact_inverse{ι κ:Type*}[Countable ι][Countable κ](q w:ι→ℝ)(q' w':κ→ℝ)
    (Q:∀i,q i∈Icc (0:ℝ) 1)(Q':∀j,q' j∈Icc (0:ℝ) 1)
    (W:∀i,0≤w i)(W':∀j,0≤w' j)(S:Summable w)(S':Summable w')
    (H:∀n:ℕ,(∑'i,w i*(q i)^n)=∑'j,w' j*(q' j)^n):
    atomGroup q w=atomGroup q' w':=by
  letI:=actual_atomMeasure_finite q w W S
  letI:=actual_atomMeasure_finite q' w' W' S'
  have E:atomMeasure q w=atomMeasure q' w':=by
    apply actual_compact_measure_determined _ _ (actual_atomMeasure_support q w Q) (actual_atomMeasure_support q' w' Q')
    intro n
    rw [actual_atomMeasure_read q w W n,actual_atomMeasure_read q' w' W' n,H]
  funext x
  have F:=congrArg (fun μ:Measure ℝ=>μ {x}) E
  rw [actual_atomGroup_read q w W S x,actual_atomGroup_read q' w' W' S' x] at F
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun i=>by split_ifs <;> simp [W])
    (tsum_nonneg fun j=>by split_ifs <;> simp [W'])).mp F

#print axioms actual_atomic_compact_inverse
end AdS5CFT4.SUSY.CollinearVisible
