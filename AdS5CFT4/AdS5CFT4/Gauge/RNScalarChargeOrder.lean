import AdS5CFT4.Gauge.RNScalarNearLapse
/-! At fixed horizon radius and AdS radius the same selected homogeneous
charged static fluctuation becomes less costly as the physical RN charge
is raised. This is a statement about the original exterior quadratic
density on the exactly equal-charge line, not a spectral crossing or
an assertion of dynamic instability. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open Set MeasureTheory Real
open scoped Interval Topology
open AdS5CFT4.Moduli.Charge

theorem radial_lapse_strict {L H a u l m:ℝ}
    (lp:0<L) (hp:0<H) (hu:H<u) (A:a≠0) (l0:0≤l) (lm:l<m) :
    exteriorF L H (m*a) u<exteriorF L H (l*a) u:=by
  have up:0<u:=hp.trans hu
  have S:l^2<m^2:=(sq_lt_sq₀ l0 (l0.trans lm.le)).mpr lm
  have Q:0<u^2-H^2:=sub_pos.mpr ((sq_lt_sq₀ hp.le up.le).mpr hu)
  have E:exteriorF L H (l*a) u-exteriorF L H (m*a) u=
      (m^2-l^2)*a^2*(u^2-H^2)/(3*H^2*u^4):=by
    unfold exteriorF blackF horizonM
    field_simp [lp.ne',hp.ne',up.ne'] <;>ring
  apply sub_pos.mp
  rw [E]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr S) (sq_pos_of_ne_zero A)) Q) (by positivity)

theorem aphys_multiple (L H a u t:ℝ):Aphys L H (t*a) u=t*Aphys L H a u:=by
  unfold Aphys phi
  ring

theorem aphys_nonzero {L H a u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u)(A:a≠0):
    Aphys L H a u≠0:=by
  have up:0<u:=hp.trans hu
  rw [true_factor_A lp hp up]
  unfold throatC
  exact mul_ne_zero (sub_pos.mpr hu).ne'
    (div_ne_zero (mul_ne_zero A (by positivity)) (by positivity))

theorem electric_ratio_strict {L H a u l m:ℝ}(lp:0<L)(hp:0<H)(hu:H<u)
    (ext:a^2*L^2=6*H^6)(l0:0≤l)(lm:l<m)(m1:m≤1):
    (Aphys L H (l*a) u)^2/exteriorF L H (l*a) u<
      (Aphys L H (m*a) u)^2/exteriorF L H (m*a) u:=by
  have A:a≠0:=by
    intro h
    rw [h] at ext
    have B:0<6*H^6:=by positivity
    norm_num at ext
    linarith
  have P:=capped_lapse_positive lp hp hu ext l0 (lm.le.trans m1)
  have Q:=capped_lapse_positive lp hp hu ext (l0.trans lm.le) m1
  have D:=radial_lapse_strict lp hp hu A l0 lm
  have nonzero:=aphys_nonzero lp hp hu A
  have S:l^2<m^2:=(sq_lt_sq₀ l0 (l0.trans lm.le)).mpr lm
  rw [aphys_multiple,aphys_multiple]
  calc (l*Aphys L H a u)^2/exteriorF L H (l*a) u
       =l^2*(Aphys L H a u)^2/exteriorF L H (l*a) u:=by ring
    _<m^2*(Aphys L H a u)^2/exteriorF L H (l*a) u:=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right S (sq_pos_of_ne_zero nonzero)) P
    _≤m^2*(Aphys L H a u)^2/exteriorF L H (m*a) u:=
      div_le_div_of_nonneg_left (by positivity) Q D.le
    _=_:=by ring

theorem original_radial_order {L H a u l m:ℝ}(lp:0<L)(hp:0<H)(hu:H<u)
    (ext:a^2*L^2=6*H^6)(l0:0≤l)(lm:l<m)(m1:m≤1)
    (q M2 v d:ℝ):
    radialDensity L H (m*a) q M2 u v d≤radialDensity L H (l*a) q M2 u v d:=by
  have up:0<u:=hp.trans hu
  have A:a≠0:=by
    intro h
    rw [h] at ext
    have B:0<6*H^6:=by positivity
    norm_num at ext
    linarith
  have slope:=mul_le_mul_of_nonneg_right (radial_lapse_strict lp hp hu A l0 lm).le (sq_nonneg d)
  have mass:=mul_le_mul_of_nonneg_left (electric_ratio_strict lp hp hu ext l0 lm m1).le (sq_nonneg q)
  have E:radialDensity L H (m*a) q M2 u v d≤radialDensity L H (l*a) q M2 u v d:=by
    unfold radialDensity
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add slope
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg v)
    have T:=sub_le_sub_left mass M2
    simpa only [← mul_div_assoc] using T
  exact E

theorem actual_raw_order {L H a u l m:ℝ}(lp:0<L)(hp:0<H)(hu:H<u)
    (ext:a^2*L^2=6*H^6)(l0:0≤l)(lm:l<m)(m1:m≤1)
    (q M2 v d:ℝ):
    rawDensity L u (exteriorF L H (m*a) u) q (Aphys L H (m*a) u) M2 v d≤
    rawDensity L u (exteriorF L H (l*a) u) q (Aphys L H (l*a) u) M2 v d:=by
  rw [nonext_actual_density lp hp hu ext (l0.trans lm.le) m1,
    nonext_actual_density lp hp hu ext l0 (lm.le.trans m1)]
  exact original_radial_order lp hp hu ext l0 lm m1 q M2 v d

#print axioms actual_raw_order
#print axioms electric_ratio_strict
end AdS5CFT4.Gauge.RNScalar
