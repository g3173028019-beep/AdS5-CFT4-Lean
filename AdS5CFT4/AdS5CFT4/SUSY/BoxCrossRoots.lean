import AdS5CFT4.SUSY.BoxPrimitives
import AdS5CFT4.SUSY.MeasuredGraphSeeds

/-! # The Feynman box on arbitrary non-real conjugate roots
This formula remains valid outside the principal series disk. The log
in the integral is real and the denominator is a product of conjugates. -/
open Real Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.SUSY.BoxPoly
open Localization.BoxRadial SeedGraphs IntegratedFrame

theorem norm_sq_coords (z:ℂ): ‖z‖^2=z.re^2+z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply];ring

theorem delta_coord (z:ℂ):‖1-z‖^2-1-‖z‖^2= -2*z.re := by
  rw [norm_sq_coords,norm_sq_coords z]
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im];ring

theorem conj_den (z:ℂ)(t:ℝ) : (1-z*t)*(1-(conj z)*t) =
    ((1+(‖1-z‖^2-1-‖z‖^2)*t+‖z‖^2*t^2:ℝ):ℂ) := by
  rw [delta_coord,norm_sq_coords]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
    <;> ring

theorem box_on_roots {z:ℂ}(h:z.im≠0) :
    (z-conj z)*(UDbox (‖1-z‖^2) (‖z‖^2):ℂ)=2*(glob ‖z‖ z-glob ‖z‖ (conj z)) := by
  have q:(conj z).im≠0:=by simpa using h
  let f:ℝ→ℝ:=fun t↦(-log (‖z‖^2)-2*log t)/(1+(‖1-z‖^2-1-‖z‖^2)*t+‖z‖^2*t^2)
  have O:(∫t,(f t:ℂ) ∂μ)=(UDbox (‖1-z‖^2) (‖z‖^2):ℂ) := integral_ofReal
  rw [←O,←integral_const_mul];unfold glob
  rw [←integral_sub (global_i _ (Or.inl h)) (global_i _ (Or.inl q)),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with t ht
  have A:=segment_nz (Or.inl h) ⟨ht.1.le,ht.2.le⟩
  have B:=segment_nz (Or.inl q) ⟨ht.1.le,ht.2.le⟩
  dsimp only [f];rw [log_pow];unfold kernel
  push_cast
  have H:=conj_den z t;push_cast at H
  rw [←H];field_simp [A,B];ring

theorem complex_chamber {u v:ℝ}(d:0<disc u v) :
    ∃z:ℂ,z.im≠0 ∧ ‖z‖^2=v ∧ ‖1-z‖^2=u := by
  let z:ℂ:=⟨(1+v-u)/2,sqrt (disc u v)/2⟩
  have S:=sq_sqrt d.le
  unfold disc at S
  refine ⟨z,(by change sqrt (disc u v)/2≠0;positivity),?_,?_⟩
  · rw [norm_sq_coords];change ((1+v-u)/2)^2+(sqrt (disc u v)/2)^2=v
    unfold disc;linear_combination S/4
  · rw [norm_sq_coords];change (1-(1+v-u)/2)^2+(0-sqrt (disc u v)/2)^2=u
    unfold disc;linear_combination S/4

#print axioms box_on_roots
end AdS5CFT4.SUSY.BoxPoly
