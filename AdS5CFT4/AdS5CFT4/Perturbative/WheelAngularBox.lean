import AdS5CFT4.Perturbative.WheelSphereHarmonics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Actual angular configuration of the four-sided rim

Fix its first direction at the north pole, and condition on the opposite
direction at polar angle a. The two other rim vertices can rotate
independently around this pair of foci. This is a five-dimensional compact
real integration chart, retaining all four propagator arguments. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Wheel
open Real Set MeasureTheory
open scoped Interval
set_option linter.unusedSimpArgs false
abbrev Polar := Icc (0:ℝ) π
abbrev Ax := Icc (-1:ℝ) 1
namespace Chart
scoped instance : MeasureSpace Polar:=Measure.Subtype.measureSpace
scoped instance : MeasureSpace Ax:=Measure.Subtype.measureSpace
open scoped Chart
scoped instance : IsFiniteMeasure (volume:Measure Polar) where
  measure_univ_lt_top:=by rw [Measure.Subtype.volume_univ nullMeasurableSet_Icc,Real.volume_Icc];exact ENNReal.ofReal_lt_top
scoped instance : IsFiniteMeasure (volume:Measure Ax) where
  measure_univ_lt_top:=by rw [Measure.Subtype.volume_univ nullMeasurableSet_Icc,Real.volume_Icc];exact ENNReal.ofReal_lt_top
end Chart
open scoped Chart
abbrev Pair := Polar×Ax
abbrev Angles := Polar×Pair×Pair

theorem polar_read (f:ℝ→ℝ) : (∫ b:Polar,f (b:ℝ))=∫ b in (0:ℝ)..π,f b:=by
  rw [intervalIntegral.integral_of_le pi_pos.le,←integral_Icc_eq_integral_Ioc]
  exact integral_subtype_comap measurableSet_Icc f
theorem ax_read (f:ℝ→ℝ) : (∫ u:Ax,f (u:ℝ))=∫ u in (-1:ℝ)..1,f u:=by
  rw [intervalIntegral.integral_of_le (by norm_num),←integral_Icc_eq_integral_Ioc]
  exact integral_subtype_comap measurableSet_Icc f

def onPair (f g:ℝ→ℝ) (a:ℝ) (p:Pair):= (1/π)*sin (p.1:ℝ)^2*f (cos (p.1:ℝ))*g (dot a (p.1:ℝ) (p.2:ℝ))
def onRim (f g h j:ℝ→ℝ) (v:Angles) :=
  ((2/π)*sin (v.1:ℝ)^2)*(onPair f g v.1 v.2.1*onPair h j v.1 v.2.2)
def angular (f g h j:ℝ→ℝ) :=∫v:Angles,onRim f g h j v

theorem pair_compose {f g:ℝ→ℝ} (F:Continuous f) (G:Continuous g) (a:ℝ) :
    (∫p:Pair,onPair f g a p)=compose f g a:=by
  have C:Continuous (onPair f g a):=by unfold onPair dot;fun_prop
  rw [show (volume:Measure Pair)=volume.prod volume from rfl,integral_prod _ (C.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have I (b:Polar) : (∫x:Ax,onPair f g a (b,x))=
      (1/π)*sin (b:ℝ)^2*f (cos b)*(∫u in (-1:ℝ)..1,g (dot a b u)):=by
    dsimp only [onPair];rw [integral_const_mul];congr 1;exact ax_read (fun u=>g (dot a b u))
  simp_rw [I];unfold compose axial
  rw [polar_read (fun b=>(1/π)*sin b^2*f (cos b)*(∫u in (-1:ℝ)..1,g (dot a b u))),←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr;intro t _;dsimp only;ring

theorem pieces {f g h j:ℝ→ℝ} (F:Continuous f) (G:Continuous g) (H:Continuous h) (J:Continuous j) :
    angular f g h j=(2/π)*∫a in (0:ℝ)..π,sin a^2*compose f g a*compose h j a:=by
  have C:Continuous (onRim f g h j):=by unfold onRim onPair dot;fun_prop
  unfold angular
  rw [show (volume:Measure Angles)=volume.prod volume from rfl,integral_prod _ (C.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  unfold onRim
  simp_rw [integral_const_mul]
  have mult (a:Polar) : (∫v:Pair×Pair,onPair f g a v.1*onPair h j a v.2)=compose f g a*compose h j a:=by
    rw [show (volume:Measure (Pair×Pair))=volume.prod volume from rfl,integral_prod_mul,pair_compose F G,pair_compose H J]
  simp_rw [mult]
  rw [polar_read (fun a=>(2/π)*sin a^2*(compose f g a*compose h j a)),←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr;intro t _;dsimp only;ring

theorem dot_bounds (a b:ℝ) {u:ℝ} (U:u∈Icc (-1) 1) : dot a b u∈Icc (-1) 1:=by
  have F: -1≤dot a b 1 ∧ dot a b 1≤1:=by simpa [dot,cos_sub] using And.intro (neg_one_le_cos (a-b)) (cos_le_one (a-b))
  have G: -1≤dot a b (-1) ∧ dot a b (-1)≤1:=by unfold dot;rw [mul_neg_one,←sub_eq_add_neg,←cos_add];exact ⟨neg_one_le_cos _,cos_le_one _⟩
  rcases le_or_gt 0 (sin a*sin b) with S|S
  · unfold dot at F G ⊢;constructor <;>nlinarith [mul_le_mul_of_nonneg_left U.1 S,mul_le_mul_of_nonneg_left U.2 S]
  · unfold dot at F G ⊢;constructor <;>nlinarith [mul_le_mul_of_nonpos_left U.1 S.le,mul_le_mul_of_nonpos_left U.2 S.le]

theorem diagonal (i j k l:ℕ) :
    angular (wave i) (wave j) (wave k) (wave l)=if i=j ∧ k=l ∧ j=l then 1/((j:ℝ)+1)^2 else 0:=by
  rw [pieces (wave_cont i) (wave_cont j) (wave_cont k) (wave_cont l)]
  have N:∀n:ℕ,(n:ℝ)+1≠0:=fun _=>by positivity
  have E:(∫a in (0:ℝ)..π,sin a^2*compose (wave i) (wave j) a*compose (wave k) (wave l) a)=
      if i=j ∧ k=l then (1/(((j:ℝ)+1)*((l:ℝ)+1)))*(∫a in (0:ℝ)..π,sin (((j:ℝ)+1)*a)*sin (((l:ℝ)+1)*a)) else 0:=by
    split_ifs with H
    · rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_Ioo_of_le pi_pos.le;intro a h;dsimp only
      have A:sin a≠0:=(sin_pos_of_pos_of_lt_pi h.1 h.2).ne'
      rw [convolution i j A,convolution k l A,if_pos H.1,if_pos H.2,←sine_wave j a,←sine_wave l a];field_simp [N]
    · conv_rhs => rw [←intervalIntegral.integral_zero (a:=(0:ℝ)) (b:=π) (μ:=volume) (E:=ℝ)]
      apply intervalIntegral.integral_congr_Ioo_of_le pi_pos.le;intro a h;dsimp only
      have A:sin a≠0:=(sin_pos_of_pos_of_lt_pi h.1 h.2).ne'
      rw [convolution i j A,convolution k l A];split_ifs <;>simp_all
  rw [E,sine_ortho];by_cases A:i=j <;>by_cases B:k=l <;>by_cases C:j=l <;>simp [A,B,C] <;>field_simp [pi_ne_zero,N] <;>ring

end AdS5CFT4.Perturbative.Wheel
#print axioms AdS5CFT4.Perturbative.Wheel.diagonal
