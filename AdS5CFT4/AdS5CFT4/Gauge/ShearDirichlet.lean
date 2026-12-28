import AdS5CFT4.Gauge.ShearPlaneBulk

/-! # The actual Dirichlet source for the five-dimensional shear

The normalized positive kernel concentrates to the boundary point against
every bounded continuous source. In particular a unit integral alone is not
mistaken for an approximate identity. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearPlane
open Real MeasureTheory Set Filter
open scoped Topology

private theorem sc {z : ℝ} (hz : 0 < z) (p : ℝ×ℝ) :
    z^2*K z (z*p.1) (z*p.2) = K 1 p.1 p.2 := by
  unfold K den
  have h : 1+p.1^2+p.2^2 ≠ 0 := by positivity
  have D : z^2+((z*p.1)^2+(z*p.2)^2)=z^2*(1+p.1^2+p.2^2) := by ring
  rw [D]
  rw [show (1:ℝ)^2+(p.1^2+p.2^2) = 1+p.1^2+p.2^2 by ring]
  field_simp [h,hz.ne',pi_ne_zero]

private theorem scaled_integral (f : ℝ×ℝ→ℝ) {z : ℝ} (hz : 0<z) :
    (∫ w : ℝ×ℝ, K z w.1 w.2*f w) = ∫ p : ℝ×ℝ, K 1 p.1 p.2*f (z • p) := by
  let F := fun w : ℝ×ℝ => K z w.1 w.2*f w
  have d := Measure.integral_comp_smul_of_nonneg volume F z (hR:=hz.le)
  have two : Module.finrank ℝ (ℝ×ℝ)=2 := by simp
  rw [two,smul_eq_mul] at d
  calc
    _ = z^2 * ∫ p : ℝ×ℝ, F (z • p) := by rw [d]; field_simp [hz.ne']; rfl
    _ = _ := by
      rw [←integral_const_mul]
      congr 1; funext p; change z^2*(K z (z*p.1) (z*p.2)*f (z • p))=_
      rw [←mul_assoc,sc hz]

theorem dirichlet {f : ℝ×ℝ→ℝ} (hf : Continuous f) {M : ℝ} (bounded : ∀ p, |f p| ≤ M) :
    Tendsto (fun z : ℝ => ∫ p : ℝ×ℝ, K z p.1 p.2 * f p) (𝓝[>] 0) (𝓝 (f 0)) := by
  let base := fun p : ℝ×ℝ => K 1 p.1 p.2
  have pos (p : ℝ×ℝ) : 0 ≤ base p := by dsimp [base,K,den]; positivity
  have ci : Continuous base := by
    dsimp [base,K,den]; fun_prop (disch := intro p; positivity)
  have mi : (∫ p, base p)=1 := kernel_unit_mass one_pos
  have tf := tendsto_integral_filter_of_dominated_convergence
    (l:=𝓝[>] (0:ℝ)) (μ:=volume) (F:=fun z (p : ℝ×ℝ) => base p*f (z • p))
    (f:=fun p => base p*f 0) (fun p => base p*M)
    (.of_forall fun z => (ci.mul (hf.comp (by fun_prop))).aestronglyMeasurable)
    (.of_forall fun z => .of_forall fun p => by
      simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pos p)]
      exact mul_le_mul_of_nonneg_left (bounded _) (pos p))
    ((integrable_of_integral_eq_one mi).mul_const M)
    (.of_forall fun p => by
      have q : Tendsto (fun z : ℝ => f (z • p)) (𝓝 0) (𝓝 (f 0)) := by
        have c := (hf.comp (show Continuous (fun z : ℝ => z • p) by fun_prop)).continuousAt (x:=0)
        simpa [Function.comp_def] using c.tendsto
      exact (q.mono_left nhdsWithin_le_nhds).const_mul _)
  rw [integral_mul_const,mi,one_mul] at tf
  apply tf.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (scaled_integral f hz).symm

#print axioms dirichlet
end AdS5CFT4.Gauge.ShearPlane
