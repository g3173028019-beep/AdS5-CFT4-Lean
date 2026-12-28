import AdS5CFT4.Moduli.D3EllipsoidUV
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
/-! A necessary physical-source condition for five-axis confocal
D3 data. If the true positive unit-charge source is confined to the
five-axis ellipsoid in the degenerate coordinate plane and its
actual quadrupole has the confocal readout, its integrated ellipsoid
radius squared would be 5/4, impossible. This is a moment obstruction,
not a blanket claim that every nonsingular exterior metric is unphysical.
-/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Set MeasureTheory Finset Filter
open scoped BigOperators
def axes5 (j:Fin 6):Finset (Fin 6):=univ.erase j
def capNorm (a:R6)(j:Fin 6)(x:R6):ℝ:=∑i∈axes5 j,x i^2/a i
def Cap (a:R6)(j:Fin 6)(x:R6):Prop:=x j=0∧capNorm a j x≤1
def secondMom (μ:Measure R6)(i:Fin 6):ℝ:=∫x,x i^2 ∂μ
def cartSq (x:R6):ℝ:=∑i:Fin 6,x i^2
def quadRead (μ:Measure R6)(i:Fin 6):ℝ:=∫x,12*x i^2-2*cartSq x ∂μ
theorem actual_cap_coord_bound {a x:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i)
    (hx:Cap a j x)(i:Fin 6):(x i)^2≤a i:=by
  by_cases h:i=j
  · subst i;rw [hx.1,az];norm_num
  · have m:i∈axes5 j:=by simp [axes5,h]
    have e:x i^2/a i≤capNorm a j x:=single_le_sum
      (fun k hk=>div_nonneg (sq_nonneg _) (ap k (by simpa [axes5] using hk)).le) m
    exact (div_le_one (ap i h)).mp (e.trans hx.2)
theorem cap_second_integrable {a:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i)
    {μ:Measure R6}[IsProbabilityMeasure μ](cap:∀ᵐ x ∂μ,Cap a j x)(i:Fin 6):
    Integrable (fun x:R6=>x i^2) μ:=by
  apply Integrable.of_bound ((continuous_apply i).pow 2).aestronglyMeasurable (a i)
  filter_upwards [cap] with x hx
  simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (x i))] using actual_cap_coord_bound az ap hx i
theorem literal_quad {a:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i)
    {μ:Measure R6}[IsProbabilityMeasure μ](cap:∀ᵐ x ∂μ,Cap a j x)(i:Fin 6):
    quadRead μ i=12*secondMom μ i-2*(∑k:Fin 6,secondMom μ k):=by
  have h(k:Fin 6):Integrable (fun x:R6=>x k^2) μ:=cap_second_integrable az ap cap k
  have H:Integrable cartSq μ:=integrable_finsetSum _ (fun k _=>h k)
  unfold quadRead secondMom
  rw [integral_sub ((h i).const_mul 12) (H.const_mul 2),integral_const_mul,integral_const_mul]
  unfold cartSq
  rw [integral_finsetSum _ (fun k _=>h k)]
theorem zero_moment {a:R6}{j:Fin 6}{μ:Measure R6}[IsProbabilityMeasure μ](cap:∀ᵐ x ∂μ,Cap a j x):
    secondMom μ j=0:=by
  unfold secondMom
  have eq:(fun x:R6=>x j^2)=ᵐ[μ] (fun _=>0):=by
    filter_upwards [cap] with x hx;simp [hx.1]
  rw [integral_congr_ae eq,integral_zero]
theorem actual_cap_radius_integral {a:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i)
    {μ:Measure R6}[IsProbabilityMeasure μ](cap:∀ᵐ x ∂μ,Cap a j x):
    (∑i∈axes5 j,secondMom μ i/a i)≤1:=by
  have H(i:Fin 6):Integrable (fun x:R6=>x i^2/a i) μ:=(cap_second_integrable az ap cap i).div_const _
  have I:Integrable (capNorm a j) μ:=integrable_finsetSum _ (fun i _=>H i)
  have E:∫x,capNorm a j x ∂μ=∑i∈axes5 j,secondMom μ i/a i:=by
    unfold capNorm secondMom;rw [integral_finsetSum _ (fun i _=>H i)]
    apply sum_congr rfl;intro i _
    exact integral_div (a i) (fun x:R6=>x i^2)
  rw [←E]
  calc _≤∫_x:R6,(1:ℝ) ∂μ:=integral_mono_ae I (integrable_const _) (cap.mono (fun x hx=>hx.2))
    _=1:=by simp
/-- Actual measure-theoretic obstruction to a positive ellipsoidal
source in the five-dimensional degenerate support. The quadrupole
match is explicitly stated as a hypothesis until connected to the
physical Green kernel limit. -/
theorem no_positive_five_axis_source {a:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i)
    {μ:Measure R6}[IsProbabilityMeasure μ](cap:∀ᵐ x ∂μ,Cap a j x)
    (quad:∀i,quadRead μ i=3*(a i-avg a)):False:=by
  have H(i:Fin 6):12*secondMom μ i-2*(∑k:Fin 6,secondMom μ k)=3*(a i-avg a):=
    (literal_quad az ap cap i).symm.trans (quad i)
  have hz:=H j
  rw [zero_moment cap,az] at hz
  have E(i:Fin 6):secondMom μ i=a i/4:=by linarith only [H i,hz]
  have B:=actual_cap_radius_integral az ap cap
  have sumE:(∑i∈axes5 j,secondMom μ i/a i)=5/4:=by
    have f(i:Fin 6)(hi:i∈axes5 j):secondMom μ i/a i=1/4:=by
      rw [E];field_simp [(ap i (by simpa [axes5] using hi)).ne']
    rw [sum_congr rfl f];simp [axes5];norm_num
  rw [sumE] at B
  norm_num at B
#print axioms literal_quad
#print axioms actual_cap_radius_integral
#print axioms no_positive_five_axis_source
end AdS5CFT4.Moduli.Ellipsoid
