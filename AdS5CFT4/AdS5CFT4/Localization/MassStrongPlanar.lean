import AdS5CFT4.Localization.MassStrongRiemann
import AdS5CFT4.Localization.JointHermiteMassPlanar
/-! # Ordered strong-coupling limit of the true planar mass response
The actual first planar limit is already the double semicircle
law. Its gap distribution has no atom at zero, so the separately
proved real Barnes strong-coupling kernel limit passes through
the integral by a genuine universal bounded dominator.
-/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.MassStrong
open MassKernel MassLaplacianKernel JointHermite
theorem J_even(x:ℝ):J (-x)=J x:=by
  rw [←(as_sum (-x)).tsum_eq,←(as_sum x).tsum_eq]
  congr 1
  funext j
  simp [term]
theorem J_abs_argument(x:ℝ):J |x|=J x:=by
  by_cases H:0 ≤ x
  · rw [abs_of_nonneg H]
  · rw [abs_of_neg (lt_of_not_ge H),J_even]

theorem J_uniform_bound(x:ℝ):|J x|≤193+3*MassKernel.moment 3:=by
  have M:0 ≤ MassKernel.moment 3:=tsum_nonneg (fun j↦by have H:=p_pos j;positivity)
  by_cases H:|x|≤1
  · have B: x^2≤1:=by
      have L:=pow_le_pow_left₀ (abs_nonneg x) H 2
      simpa [sq_abs] using L
    apply (DGWThreeGap.J_abs x).trans
    nlinarith only [mul_nonneg M (sub_nonneg.mpr B)]
  · have X:1 < |x| :=lt_of_not_ge H
    let h:= (|x|)⁻¹
    have P:0 < h:=by unfold h;positivity
    have Q:h≤1:=by unfold h;exact inv_le_one_of_one_le₀ X.le
    have E:1/h=|x|:=by unfold h;rw [one_div,inv_inv]
    have A:=true_strong_error h P
    rw [E,J_abs_argument] at A
    have B:96*h*(1+h)≤192:=by
      calc 96*h*(1+h)≤(96:ℝ)*1*(1+1):=by gcongr
           _=_:=by norm_num
    have C:=abs_le.mp (A.trans B)
    exact abs_le.2 ⟨by linarith,by linarith⟩

theorem scaled_gap_strong{z:ℝ}(Z:z≠0):
    Tendsto (fun u:ℝ↦J (u*z)) atTop (𝓝 (1/4:ℝ)):=by
  have T:=J_positive_infty.comp (tendsto_id.atTop_mul_const (abs_pos.mpr Z))
  apply T.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  change J (u*|z|)=J (u*z)
  rw [show u*|z|=|u*z| by rw [abs_mul,abs_of_nonneg hu],J_abs_argument]
theorem gap_no_atom:∀ᵐp:ℝ×ℝ ∂PlanarGap.plane,p.1-p.2≠0:=by
  haveI:NullSingletonClass PlanarGap.sphereMeasure:=by unfold PlanarGap.sphereMeasure;infer_instance
  have E:MeasurableSet {p:ℝ×ℝ|p.1-p.2≠0}:=
    (measurableSet_singleton (0:ℝ)).preimage (measurable_fst.sub measurable_snd) |>.compl
  apply (Measure.ae_prod_iff_ae_ae E).2
  filter_upwards with x
  filter_upwards [PlanarGap.sphereMeasure.ae_ne x] with y hy
  exact sub_ne_zero.mpr hy.symm
theorem true_ordered_strong:
    Tendsto (fun u:ℝ↦PlanarGap.average (fun z↦J (u*z))) atTop (𝓝 (1/4:ℝ)):=by
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=PlanarGap.plane) (l:=(atTop:Filter ℝ))
    (F:=fun u:ℝ↦fun p:ℝ×ℝ↦J (u*(p.1-p.2))) (f:=fun _↦(1/4:ℝ))
    (fun _↦193+3*MassKernel.moment 3)
    (Filter.Eventually.of_forall (fun u↦(J_continuous.comp (by fun_prop)).aestronglyMeasurable)) ?_
    (integrable_const _) ?_
  · simpa [PlanarGap.average] using H
  · exact Filter.Eventually.of_forall (fun u↦Filter.Eventually.of_forall (fun p↦by
      rw [Real.norm_eq_abs];exact J_uniform_bound _))
  · exact gap_no_atom.mono (fun p hp↦scaled_gap_strong hp)
#print axioms J_uniform_bound
#print axioms gap_no_atom
#print axioms true_ordered_strong
end AdS5CFT4.Localization.MassStrong
