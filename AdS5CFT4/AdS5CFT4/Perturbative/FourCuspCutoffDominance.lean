import AdS5CFT4.Perturbative.FourCuspBoundary
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Finite dominating domain for the true radial-cutoff corner loss

In logarithmic coordinates reflected about the corner of its cutoff box the
missing area is not compact uniformly in the cutoff. We dominate its two
long thin arms by actual integrable exponential strips, not a rectangular
approximation with an uncontrolled finite shape correction. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Radial
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
set_option linter.unusedSimpArgs false

abbrev V : Measure (ℝ×ℝ) := (volume : Measure ℝ).prod volume
def tail (K : ℝ) : Set (ℝ×ℝ) := regionBetween (fun _=>0) (fun x=>K*exp (-x)) (Ioi 0)
def cover (L K : ℝ) : Set (ℝ×ℝ) :=
  Icc (0:ℝ) L ×ˢ Icc (0:ℝ) L ∪ tail K ∪ Prod.swap ⁻¹' tail K

theorem tail_ms (K : ℝ) : MeasurableSet (tail K) :=measurableSet_regionBetween measurable_const (by fun_prop) measurableSet_Ioi
theorem tail_finite {K : ℝ} (K0 : 0≤K) : V (tail K)<⊤ :=by
  have I : IntegrableOn (fun x : ℝ=>K*exp (-x)) (Ioi 0):=(integrableOn_exp_neg_Ioi 0).const_mul _
  have O : IntegrableOn (fun _ : ℝ=>(0:ℝ)) (Ioi 0):=integrable_zero _ _ _
  rw [tail,volume_regionBetween_eq_integral O I measurableSet_Ioi (fun x _=>by positivity)]
  exact ENNReal.ofReal_lt_top

theorem cover_ms (L K : ℝ) : MeasurableSet (cover L K) :=((measurableSet_Icc.prod measurableSet_Icc).union (tail_ms K)).union ((tail_ms K).preimage measurable_swap)
theorem cover_finite (L : ℝ) {K : ℝ} (K0 : 0≤K) : V (cover L K)<⊤ :=by
  have F:=tail_finite K0
  have R : V (Icc (0:ℝ) L ×ˢ Icc (0:ℝ) L)<⊤:=by
    rw [Measure.prod_prod,Real.volume_Icc];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have U : V (Prod.swap ⁻¹' tail K)=V (tail K) :=by
    rw [←Measure.map_apply measurable_swap (tail_ms K)]
    exact congrArg (fun μ : Measure (ℝ×ℝ)=>μ (tail K)) (Measure.measurePreserving_swap (μ:=volume) (ν:=volume)).map_eq
  exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨(measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨R,F⟩),U.symm ▸ F⟩)

theorem thin {x y k : ℝ} (Y : 0<y) (K : 0<k) (H : 1≤exp (-y)+k*exp (-x))
    (L : log (2*k)≤x) : y≤2*k*exp (-x) :=by
  have l : 2*k≤exp x:=(log_le_iff_le_exp (by positivity)).mp L
  have d : k*exp (-x)≤1/2:=by rw [exp_neg];apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2;field_simp;linarith
  have p : (1+y)*exp (-y)≤1:=by rw [exp_neg,←div_eq_mul_inv];apply (div_le_one (exp_pos _)).2;linarith [Real.add_one_le_exp y]
  have n:=mul_le_mul_of_nonneg_right H (by linarith : 0≤1+y)
  nlinarith [mul_le_mul_of_nonneg_right d Y.le]

theorem covered {x y k : ℝ} (X : 0<x) (Y : 0<y) (K : 0<k) (H : 1≤exp (-y)+k*exp (-x)) (O : y≤x) :
    (x,y)∈(Icc (0:ℝ) (log (2*k)) ×ˢ Icc (0:ℝ) (log (2*k)))∪tail (2*k+1):=by
  by_cases q : x≤log (2*k)
  · exact Or.inl ⟨⟨X.le,q⟩,Y.le,O.trans q⟩
  · exact Or.inr ⟨X,Y,by dsimp;linarith [thin Y K H (le_of_not_ge q),exp_pos (-x)]⟩

theorem governed {x y k : ℝ} (X : 0<x) (Y : 0<y) (K : 0<k)
    (H : (y≤x→1≤exp (-y)+k*exp (-x)) ∧ (x≤y→1≤exp (-x)+k*exp (-y))) :
    (x,y)∈cover (log (2*k)) (2*k+1) :=by
  rcases le_total y x with a|a
  · exact Or.inl (covered X Y K (H.1 a) a)
  · rcases covered Y X K (H.2 a) a with b|b
    · exact Or.inl (Or.inl ⟨b.2,b.1⟩)
    · exact Or.inr b

end AdS5CFT4.Perturbative.FourCusp.Radial
#print axioms AdS5CFT4.Perturbative.FourCusp.Radial.cover_finite
