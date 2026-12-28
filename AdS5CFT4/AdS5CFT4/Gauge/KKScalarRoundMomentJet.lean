import AdS5CFT4.Gauge.KKNonlinearTAngularMoment
/-! Genuine round-sphere fourth moment precursor: differentiate
the actual first warped tensor moment along 1+tX, with uniform
compact-sphere bounds. This is independent of assuming isotropic
fourth moment tensors or Wick angular coefficients. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli Real Matrix Set MeasureTheory Filter
open scoped BigOperators Topology
local instance : IsFiniteMeasure sphereMeasure:=inferInstanceAs
    (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))

theorem identity_positive:positiveScalar (1:Mat):=by
  intro x hx
  have D:((1:Mat)).PosDef:=Matrix.PosDef.one
  have E:=D.dotProduct_mulVec_pos hx
  simpa [dot,action,dotProduct] using E

theorem identity_delta(ω:FiveSphere):delta (1:Mat) (fluxPoint ω)=1:=by
  unfold delta action
  rw [Matrix.one_mulVec]
  exact actual_fluxPoint_unit ω

def roundQ(X:Mat)(ω:FiveSphere):ℝ:=delta X (fluxPoint ω)
def roundM(X:Mat)(t:ℝ)(ω:FiveSphere):ℝ:=
    roundQ X ω*(delta ((1:Mat)+t•X) (fluxPoint ω))⁻¹^4
def roundMd(X:Mat)(t:ℝ)(ω:FiveSphere):ℝ:=
    -4*(roundQ X ω)^2*(delta ((1:Mat)+t•X) (fluxPoint ω))⁻¹^5

theorem roundM_meas(X:Mat)(t:ℝ):Measurable (roundM X t):=by
  unfold roundM roundQ
  exact (angular_delta_cont X).measurable.mul
    (((angular_delta_cont ((1:Mat)+t•X)).measurable.inv).pow_const 4)
theorem roundMd_meas(X:Mat)(t:ℝ):Measurable (roundMd X t):=by
  unfold roundMd roundQ
  exact (measurable_const.mul ((angular_delta_cont X).measurable.pow_const 2)).mul
    (((angular_delta_cont ((1:Mat)+t•X)).measurable.inv).pow_const 5)

theorem actual_roundM_jet(X:Mat)(t:ℝ)(ω:FiveSphere)
    (h:0<delta ((1:Mat)+t•X) (fluxPoint ω)):
    HasDerivAt (fun z=>roundM X z ω) (roundMd X t ω) t:=by
  have J:HasDerivAt (fun z=>delta ((1:Mat)+z•X) (fluxPoint ω)) (roundQ X ω) t:=by
    unfold roundQ
    simp_rw [actual_delta_add,identity_delta]
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (delta X (fluxPoint ω))).const_add 1
  unfold roundM roundMd
  apply (((J.inv h.ne').pow 4).const_mul (roundQ X ω)).congr_deriv
  simp only [Pi.inv_apply]
  norm_num [one_div] <;> field_simp [h.ne'] <;> ring

theorem actual_roundM_integral_jet(X:Mat):
    HasDerivAt (fun t:ℝ=>∫ω:FiveSphere,roundM X t ω ∂sphereMeasure)
      (-4*(∫ω:FiveSphere,(roundQ X ω)^2 ∂sphereMeasure)) 0:=by
  obtain ⟨m,M,hm,hM,lo,hi⟩:=actual_warp_bounds (1:Mat) X identity_positive
  let e:ℝ:=1/(2*(M+1))
  have he:0<e:=by unfold e;positivity
  let s:Set ℝ:=Ioo (-e) e
  have hs:s∈𝓝 (0:ℝ):=Ioo_mem_nhds (neg_neg_of_pos he) he
  have lb:∀ω:FiveSphere,(1:ℝ)≤delta (1:Mat) (fluxPoint ω):=fun ω=>le_of_eq (identity_delta ω).symm
  have b(t:ℝ)(ht:t∈s)(ω:FiveSphere):1/2<delta ((1:Mat)+t•X) (fluxPoint ω):=
    actual_small_warp (1:Mat) X (by norm_num) hM (abs_lt.mpr ht) lb hi ω
  have bound(t:ℝ)(ht:t∈s)(ω:FiveSphere):‖roundMd X t ω‖≤128*M^2:=by
    have P:=b t ht ω
    have D:0<delta ((1:Mat)+t•X) (fluxPoint ω):=by linarith
    have I:(delta ((1:Mat)+t•X) (fluxPoint ω))⁻¹≤2:=by
      have a: (delta ((1:Mat)+t•X) (fluxPoint ω))⁻¹≤(1/2:ℝ)⁻¹:=
        (inv_le_inv₀ D (by norm_num)).mpr P.le
      norm_num at a
      exact a
    have Q:(roundQ X ω)^2≤M^2:=by
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hi ω) _
    unfold roundMd
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num:0≤(4:ℝ)),
      abs_of_nonneg (sq_nonneg _),abs_of_nonneg (pow_nonneg (inv_nonneg.mpr D.le) _)]
    calc
      _≤4*M^2*(delta ((1:Mat)+t•X) (fluxPoint ω))⁻¹^5:=by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Q (by norm_num:0≤(4:ℝ)))
          (pow_nonneg (inv_nonneg.mpr D.le) _)
      _≤4*M^2*2^5:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr D.le) I _) (by positivity)
      _=_:=by ring
  have I0:Integrable (roundM X 0) sphereMeasure:=by
    apply (integrable_const M).mono' (roundM_meas X 0).aestronglyMeasurable
    filter_upwards with ω
    simpa [roundM,roundQ,identity_delta,Real.norm_eq_abs] using hi ω
  have J:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=sphereMeasure)
    (F:=roundM X) (F':=roundMd X) (bound:=fun _=>128*M^2) hs
    (Eventually.of_forall fun t=>(roundM_meas X t).aestronglyMeasurable)
    I0 (roundMd_meas X 0).aestronglyMeasurable
    (Eventually.of_forall fun ω t ht=>bound t ht ω) (integrable_const _)
    (Eventually.of_forall fun ω t ht=>actual_roundM_jet X t ω (by linarith [b t ht ω]))
  have E:(fun ω=>roundMd X 0 ω)=(fun ω=>-4*(roundQ X ω)^2):=by
    funext ω
    simp [roundMd,identity_delta]
  have R:=J.2
  rw [E,integral_const_mul] at R
  exact R
#print axioms actual_roundM_jet
#print axioms actual_roundM_integral_jet
end AdS5CFT4.Gauge.KKNonAbelian
