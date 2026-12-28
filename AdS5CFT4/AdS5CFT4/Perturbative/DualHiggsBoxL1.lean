import AdS5CFT4.Perturbative.DualHiggsInversion

/-! Absolute finite Euclidean Higgs box at every nonzero mass, including
coincident projected external regions. The mass controls the entire
compact region, the real fourth-power Japanese bracket controls the
UV tail. Thus inversion has genuine finite integral content. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Dual.Higgs
open Real Set MeasureTheory Finset Filter Metric
open scoped Topology
abbrev PQuad:=Box.Quad

def projected(q:Quad):PQuad:=fun i=>(q i).1
def massCap(q:Quad):ℝ:=∏i:Fin 4,((q i).2^2)⁻¹

theorem prop_nonneg(a:Region)(x:E4):0≤prop a x:=by unfold prop gap;positivity

theorem compact_bound(q:Quad)(M:∀i,(q i).2≠0)(x:E4):kernel q x≤ massCap q:=by
  unfold kernel massCap
  apply prod_le_prod₀ (fun i _=>prop_nonneg _ _)
  intro i _
  unfold prop gap loop
  have P:0<(q i).2^2:=sq_pos_of_ne_zero (M i)
  apply inv_anti₀ P
  change (q i).2^2≤‖x-(q i).1‖^2+(0-(q i).2)^2
  rw [zero_sub,neg_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem far_bound(q:Quad)(x:E4)(R:Box.cap (projected q)<‖x‖):
    kernel q x≤8^4*Box.tail x:=by
  have E:kernel q x≤Box.kernel (projected q) x:=by
    unfold kernel Box.kernel
    apply prod_le_prod₀ (fun i _=>prop_nonneg _ _)
    intro i _
    have A:‖(projected q) i‖≤∑j:Fin 4,‖(projected q) j‖:=
      single_le_sum (fun j _=>norm_nonneg _) (mem_univ i)
    have N:x≠(projected q) i:=by
      intro H
      rw [H] at R
      unfold Box.cap at R
      linarith [norm_nonneg ((projected q) i)]
    unfold prop gap loop Box.propagator
    rw [dist_eq_norm]
    change (‖x-(q i).1‖^2+(0-(q i).2)^2)⁻¹≤(‖x-(q i).1‖^2)⁻¹
    exact inv_anti₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr N)))
      (le_add_of_nonneg_right (sq_nonneg _))
  exact E.trans (Box.far_kernel _ _ R)

theorem kernel_meas(q:Quad):Measurable (kernel q):=by
  unfold kernel prop gap loop
  fun_prop

theorem actual_kernel_L1(q:Quad)(M:∀i,(q i).2≠0):Integrable (kernel q):=by
  let major:=fun x:E4=>massCap q*Box.compactCut (projected q) x+8^4*Box.tail x
  have I:Integrable major:=((Box.compact_L1 (projected q)).const_mul _).add (Box.tail_L1.const_mul _)
  apply I.mono' (kernel_meas q).aestronglyMeasurable
  apply ae_of_all
  intro x
  have A:0≤ massCap q:=prod_nonneg (fun i _=>by positivity)
  have H:0≤kernel q x:=prod_nonneg (fun i _=>prop_nonneg _ _)
  have T:0≤8^4*Box.tail x:=by unfold Box.tail;positivity
  have C:0≤Box.compactCut (projected q) x:=by
    unfold Box.compactCut
    by_cases Z:x∈closedBall (0:E4) (Box.cap (projected q)) <;> simp [Z]
  rw [Real.norm_of_nonneg H]
  unfold major
  by_cases R:Box.cap (projected q)<‖x‖
  · exact (far_bound q x R).trans (by linarith [mul_nonneg A C])
  · have V:Box.compactCut (projected q) x=1:=by
      unfold Box.compactCut
      simp [Metric.mem_closedBall,dist_zero_right,le_of_not_gt R]
    rw [V,mul_one]
    exact (compact_bound q M x).trans (by linarith)

theorem actual_box_L1(q:Quad)(M:∀i,(q i).2≠0):Integrable (density q):=
  (actual_kernel_L1 q M).const_mul _

theorem finite_inversion_both(q:Quad)(M:∀i,(q i).2≠0):
    Integrable (density q) ∧ Integrable (density (inv5 ∘ q)) ∧
      value (inv5 ∘ q)=value q:=by
  refine ⟨actual_box_L1 q M,actual_box_L1 _ ?_,actual_higgs_box_invariance q (fun i=>radius_pos _ (M i))⟩
  intro i
  exact div_ne_zero (M i) (radius_pos _ (M i)).ne'

#print axioms actual_box_L1
#print axioms finite_inversion_both
end AdS5CFT4.Perturbative.Dual.Higgs
