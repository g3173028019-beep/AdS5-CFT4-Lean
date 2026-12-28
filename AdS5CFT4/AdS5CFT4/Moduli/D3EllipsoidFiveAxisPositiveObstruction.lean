import AdS5CFT4.Moduli.D3EllipsoidFiveAxisNear
import AdS5CFT4.Moduli.D3EllipsoidSourceProbe
/-! No nonzero positive probability source supported on the
degenerate hyperplane can reproduce the actual five-axis warp
even just along the near spectator ray. No cap support bound
or finite moments are assumed: the exact positive Green
kernel has a strictly positive integral lower bound. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Set Filter Finset MeasureTheory
open scoped Topology BigOperators

def radialGreen (r:ℝ)(x:R6):ℝ:=((r^2+cartSq x)⁻¹)^2

theorem cartSq_nonnegative(x:R6):0≤cartSq x:=by
  unfold cartSq
  exact sum_nonneg (fun i _=>sq_nonneg _)

theorem actual_near_green {j:Fin 6}{r:ℝ}(x:R6)(hx:x j=0):
    Source4.green (nearAxis j r) x=radialGreen r x:=by
  unfold Source4.green radialGreen
  congr 2
  have H(i:Fin 6):((nearAxis j r) i-x i)^2=(if i=j then r^2 else 0)+(x i)^2:=by
    by_cases h:i=j
    · subst i;simp [nearAxis,hx]
    · simp [nearAxis,h]
  simp_rw [H]
  rw [sum_add_distrib]
  simp [cartSq]

theorem inv_sq_antitone {a b:ℝ}(ha:0<a)(h:a≤b):(b⁻¹)^2≤(a⁻¹)^2:=by
  exact pow_le_pow_left₀ (inv_nonneg.mpr (ha.le.trans h)) ((inv_le_inv₀ (ha.trans_le h) ha).mpr h) _

theorem radialGreen_integrable (μ:Measure R6)[IsProbabilityMeasure μ]{r:ℝ}(rp:0<r):
    Integrable (radialGreen r) μ:=by
  have M:Measurable (radialGreen r):=by unfold radialGreen cartSq;fun_prop
  apply Integrable.of_bound M.aestronglyMeasurable (((r^2)⁻¹)^2)
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact inv_sq_antitone (sq_pos_of_pos rp) (le_add_of_nonneg_right (cartSq_nonnegative x))

def positiveLower (μ:Measure R6):ℝ:=∫x,radialGreen 1 x ∂μ

theorem positiveLower_pos (μ:Measure R6)[IsProbabilityMeasure μ]:0 < positiveLower μ:=by
  unfold positiveLower
  apply (integral_pos_iff_support_of_nonneg (fun x=>sq_nonneg _) (radialGreen_integrable μ zero_lt_one)).mpr
  have H:Function.support (radialGreen 1)=univ:=by
    ext x
    simp only [Function.mem_support,mem_univ,iff_true]
    unfold radialGreen
    have J:0<(1:ℝ)^2+cartSq x:=by linarith [cartSq_nonnegative x]
    exact (sq_pos_of_pos (inv_pos.mpr J)).ne'
  change 0 < μ (Function.support (radialGreen 1))
  rw [H]
  simp

theorem actual_Green_uniform_lower {μ:Measure R6}[IsProbabilityMeasure μ]
    {j:Fin 6}(plane:∀ᵐ x ∂μ,x j=0){r:ℝ}(rp:0<r)(hr:r≤1):
    positiveLower μ≤∫x,Source4.green (nearAxis j r) x ∂μ:=by
  have h:Source4.green (nearAxis j r)=ᵐ[μ] radialGreen r:=plane.mono (fun x hx=>actual_near_green x hx)
  rw [integral_congr_ae h]
  unfold positiveLower
  apply integral_mono (radialGreen_integrable μ zero_lt_one) (radialGreen_integrable μ rp)
  intro x
  unfold radialGreen
  apply inv_sq_antitone
  · linarith [cartSq_nonnegative x,sq_pos_of_pos rp]
  · nlinarith [mul_nonneg rp.le (sub_nonneg.mpr hr)]

theorem no_positive_hyperplane_near_match {L:ℝ}(lp:0<L){a:R6}{j:Fin 6}
    (az:a j=0)(ap:∀i,i≠j→0<a i){μ:Measure R6}[IsProbabilityMeasure μ]
    (plane:∀ᵐ x ∂μ,x j=0)
    (matching:∀ᶠ r in 𝓝[>] (0:ℝ),
      Hcart L a (nearObserver j r)=L^4*(∫x,Source4.green (nearAxis j r) x ∂μ)):False:=by
  have low:0<L^4*positiveLower μ:=mul_pos (pow_pos lp _) (positiveLower_pos μ)
  have near:∀ᶠ r in 𝓝[>] (0:ℝ),Hcart L a (nearObserver j r)<L^4*positiveLower μ:=
    (actual_five_axis_zero_limit lp az ap).eventually (gt_mem_nhds low)
  have rbound:∀ᶠ r in 𝓝[>] (0:ℝ), r<1:=
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have contra:∀ᶠ r in 𝓝[>] (0:ℝ),False:=by
    filter_upwards [near,matching,rbound,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r hne hm hr hp
    rw [hm] at hne
    have h:=mul_le_mul_of_nonneg_left (actual_Green_uniform_lower plane hp hr.le) (pow_nonneg lp.le 4)
    exact (not_lt_of_ge h) hne
  obtain ⟨_,h⟩:=contra.exists
  exact h

#print axioms actual_near_green
#print axioms positiveLower_pos
#print axioms actual_Green_uniform_lower
#print axioms no_positive_hyperplane_near_match
end AdS5CFT4.Moduli.Ellipsoid
