import AdS5CFT4.Perturbative.WheelRadialPeriod
import AdS5CFT4.Perturbative.KonishiMirrorTower
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Fubini and Tonelli for the full, unbounded wheel radius domain

At positive angular mode m, the true three-dimensional radial integral
exists absolutely. Summing these normalized positive modes gives 20ζ(5).
The unweighted angular shell sum itself is not presumed integrable. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Wheel
open Real Set Filter MeasureTheory
set_option linter.unusedSimpArgs false

abbrev Radii := ℝ×ℝ×ℝ
def rimRad (k:ℝ) (P:Radii):=fourEdges k P.2.1 P.1 P.2.2
theorem rim_nonneg (k:ℝ) (P:Radii) : 0≤rimRad k P:=by unfold rimRad fourEdges green;positivity
theorem radius_int {k:ℝ} (K:0<k) : Integrable (rimRad k) ∧ (∫P:Radii,rimRad k P)=5/(2*k^3):=by
  let pair:=fun (y:ℝ) (p:ℝ×ℝ)=>fourEdges k p.1 y p.2
  have I (y:ℝ):Integrable (pair y):=by
    have H:=(path2_int K y).mul_prod (path2_int K y)
    change Integrable _ (volume.prod volume)
    simpa only [pair,paths] using H
  have E (y:ℝ) : (∫p:ℝ×ℝ,pair y p)=meet k y:=by
    change (∫p:ℝ×ℝ,fourEdges k p.1 y p.2 ∂volume.prod volume)=_
    simp_rw [paths];rw [integral_prod_mul,radial_two K];unfold meet;ring
  have N (y:ℝ) : (∫p:ℝ×ℝ,‖pair y p‖)=meet k y:=by
    rw [←E];apply integral_congr_ae;filter_upwards with p;exact Real.norm_of_nonneg (rim_nonneg k (y,p))
  have C:Continuous (rimRad k):=by unfold rimRad fourEdges green;fun_prop
  have F:Integrable (rimRad k):=by
    change Integrable _ (volume.prod volume)
    apply (integrable_prod_iff C.aestronglyMeasurable).mpr
    exact ⟨Eventually.of_forall I,by simpa only [show (fun y:ℝ=>∫p:ℝ×ℝ,‖rimRad k (y,p)‖)=meet k from funext N] using (meet_integral K).1⟩
  refine ⟨F,?_⟩
  rw [show (volume:Measure Radii)=volume.prod volume from rfl,integral_prod _ F]
  change (∫y:ℝ,∫p:ℝ×ℝ,pair y p)=_;simp_rw [E];exact (meet_integral K).2

def radTerm (n:ℕ) (P:Radii) :=8/((n:ℝ)+1)^2*rimRad ((n:ℝ)+1) P
theorem term_period (n:ℕ) : Integrable (radTerm n) ∧ (∫P:Radii,radTerm n P)=20*Konishi.zTerm 5 n:=by
  have H:0<(n:ℝ)+1:=by positivity
  obtain ⟨I,E⟩:=radius_int H
  refine ⟨I.const_mul _,?_⟩;unfold radTerm;rw [integral_const_mul,E];unfold Konishi.zTerm;field_simp [H.ne'];ring

theorem full_positive_sum :
    Integrable (fun P:Radii=>∑'n,radTerm n P) ∧ (∫P:Radii,∑'n,radTerm n P)=20*Konishi.zeta 5:=by
  have A (n:ℕ) : Integrable (radTerm n):=(term_period n).1
  have H:= (Konishi.zsum (s:=5) (by norm_num)).mul_left 20
  have E (n:ℕ) : (∫P:Radii,‖radTerm n P‖)=20*Konishi.zTerm 5 n:=by
    rw [←(term_period n).2];apply integral_congr_ae;filter_upwards with P
    exact Real.norm_of_nonneg (mul_nonneg (by positivity) (rim_nonneg _ _))
  have S:Summable (fun n:ℕ=>∫P:Radii,‖radTerm n P‖):=by simp_rw [E];exact H.summable
  have J:(∫P:Radii,∑'n,radTerm n P)=20*Konishi.zeta 5:=by
    rw [←integral_tsum_of_summable_integral_norm A S];simp_rw [(term_period _).2];exact H.tsum_eq
  have Z:0<Konishi.zeta 5:=by
    have A:=(Konishi.zsum (s:=5) (by norm_num))
    have P:=A.summable.le_tsum 0 (by intro j _;unfold Konishi.zTerm;positivity)
    rw [A.tsum_eq] at P;norm_num [Konishi.zTerm] at P;linarith
  exact ⟨.of_integral_ne_zero (by rw [J];positivity),J⟩

end AdS5CFT4.Perturbative.Wheel
#print axioms AdS5CFT4.Perturbative.Wheel.full_positive_sum
