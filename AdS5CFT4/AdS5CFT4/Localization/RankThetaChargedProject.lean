import AdS5CFT4.Localization.RankThetaChargedRow
/-! # True arbitrary-rank nonzero harmonic projection on the complete lattice
The charged character is bounded on the genuine unit axion interval.
Thus the verified absolute signed majorant controls every row and the
actual infinite lattice integral can be regrouped. The common periodic
character projection kills precisely nondivisors, not guessed sectors.
-/
noncomputable section
open Real Filter MeasureTheory Set Matrix
open scoped Topology
namespace AdS5CFT4.Localization.RankTheta
open DGWRankLattice IIBR4Lattice

def charged(n k:ℕ)(y:ℝ)(Y:0<y)(v:Lattice)(x:ℝ):ℝ:=osc k x*vsrc n y Y v x

theorem charged_measurable(n k:ℕ)(y:ℝ)(Y:0<y)(v:Lattice):Measurable (charged n k y Y v):=
  (show Measurable (osc (k:ℝ)) by unfold osc RectangleBorel.osc;fun_prop).mul (v_measurable n y Y v)

theorem charged_int{n:ℕ}(N:2≤n)(k:ℕ)(y:ℝ)(Y:0<y)(v:Lattice):Integrable (charged n k y Y v) unit:=
  (v_int N y Y v).bdd_mul (c:=1) (f:=osc (k:ℝ))
    (by unfold osc RectangleBorel.osc;fun_prop) (Eventually.of_forall (fun x↦by rw [Real.norm_eq_abs];exact abs_cos_le_one _))

theorem charged_bound{n:ℕ}(N:2≤n)(k:ℕ)(y:ℝ)(Y:0<y)(v:Lattice){x:ℝ}(X:|x|≤1):
    ‖charged n k y Y v x‖≤vcap n y Y v:=by
  unfold charged
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (vbound N y x Y X v)

theorem charged_norm_sum{n:ℕ}(N:2≤n)(k:ℕ)(y:ℝ)(Y:0<y):
    Summable (fun v:Lattice↦∫x,‖charged n k y Y v x‖ ∂unit):=by
  apply (v_abs_sum N y Y).of_nonneg_of_le (fun _↦integral_nonneg (fun _↦norm_nonneg _))
  intro v
  apply integral_mono (charged_int N k y Y v).norm (v_int N y Y v).norm
  intro x
  unfold charged
  dsimp only []
  rw [norm_mul,Real.norm_eq_abs (osc _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)

def mode(n k:ℕ)(y:ℝ)(Y:0<y):ℝ:=∫x in (0:ℝ)..1,osc k x*rankTheta n (point x y Y)

theorem actual_project_charged{n:ℕ}(N:2≤n){k:ℕ}(K:0<k)(y:ℝ)(Y:0<y):
    mode n k y Y=1/2*∑'v,∫x,charged n k y Y v x ∂unit:=by
  have I:=charged_int N k y Y
  have S:=charged_norm_sum N k y Y
  have P:Integrable (fun x:ℝ↦∑'v,charged n k y Y v x) unit:=by
    apply (integrable_const (∑'v,vcap n y Y v)).mono' (Measurable.tsum (fun v↦charged_measurable n k y Y v)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x A
    have H(v:Lattice):‖charged n k y Y v x‖≤vcap n y Y v:=
      charged_bound N k y Y v (abs_le.mpr ⟨by linarith [A.1],A.2⟩)
    have S0:Summable (fun v:Lattice↦‖charged n k y Y v x‖):=(vcap_sum n y Y).of_nonneg_of_le (fun _↦norm_nonneg _) H
    exact (norm_tsum_le_tsum_norm S0).trans (S0.tsum_le_tsum H (vcap_sum n y Y))
  have E(x:ℝ):osc k x*rankTheta n (point x y Y)=
      ((1/2)*(∫t in Ioi (0:ℝ),DGWRankPolynomial.B n t))*osc k x+
        1/2*∑'v,charged n k y Y v x:=by
    unfold rankTheta charged vsrc
    rw [tsum_mul_left]
    ring
  have J:Integrable (osc (k:ℝ)) unit:=((show Continuous (osc (k:ℝ)) by unfold osc RectangleBorel.osc;fun_prop).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have Z:(∫x:ℝ,osc k x ∂unit)=0:=RectangleBorel.cos_average_zero k K
  unfold mode
  simp_rw [E]
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫x:ℝ,((1/2)*(∫t in Ioi (0:ℝ),DGWRankPolynomial.B n t))*osc k x+1/2*∑'v,charged n k y Y v x ∂unit)=_
  rw [integral_add (J.const_mul _) (P.const_mul _),integral_const_mul,integral_const_mul,Z,mul_zero,zero_add,
    ←integral_tsum_of_summable_integral_norm I S]

def projection(n k:ℕ)(y:ℝ)(c:ℤ):ℝ:=∫x,osc k x*line n y c x ∂unit

theorem proj_norm_pair_sum{n:ℕ}(N:2≤n)(k:ℕ)(y:ℝ)(Y:0<y):
    Summable (fun a:ℤ×ℤ↦∫x,‖charged n k y Y ![a.1,a.2] x‖ ∂unit):=by
  have E:Summable (fun a:ℤ×ℤ↦∫x,‖charged n k y Y ((finTwoArrowEquiv ℤ).symm a) x‖ ∂unit):=
    (charged_norm_sum N k y Y).comp_injective (finTwoArrowEquiv ℤ).symm.injective
  simpa only [finTwoArrowEquiv_symm_apply] using E

theorem proj_pair_sum{n:ℕ}(N:2≤n)(k:ℕ)(y:ℝ)(Y:0<y):
    Summable (fun a:ℤ×ℤ↦∫x,charged n k y Y ![a.1,a.2] x ∂unit):=
  (proj_norm_pair_sum N k y Y).of_norm_bounded (fun _↦norm_integral_le_integral_norm _)

theorem projection_group{n:ℕ}(N:2≤n)(k:ℕ)(y:ℝ)(Y:0<y)(c:ℤ):
    projection n k y c=∑'d:ℤ,∫x,charged n k y Y ![c,d] x ∂unit:=by
  have H(d:ℤ):Integrable (charged n k y Y ![c,d]) unit:=charged_int N k y Y _
  have S:=(proj_norm_pair_sum N k y Y).prod_factor c
  have E(x:ℝ):osc k x*line n y c x=∑'d:ℤ,charged n k y Y ![c,d] x:=by
    unfold charged vsrc line periodize
    simp_rw [coordinates n Y x c,tsum_mul_left]
  unfold projection
  simp_rw [E]
  exact (integral_tsum_of_summable_integral_norm H S).symm

theorem projection_sum{n:ℕ}(N:2≤n)(k:ℕ)(y:ℝ)(Y:0<y):Summable (projection n k y):=by
  change Summable (fun c:ℤ↦projection n k y c)
  simp_rw [projection_group N k y Y]
  exact (proj_pair_sum N k y Y).prod

theorem actual_group{n:ℕ}(N:2≤n){k:ℕ}(K:0<k)(y:ℝ)(Y:0<y):
    mode n k y Y=1/2*∑'c:ℤ,projection n k y c:=by
  rw [actual_project_charged N K y Y]
  have E:(∑'v:Lattice,∫x,charged n k y Y v x ∂unit)=∑'a:ℤ×ℤ,∫x,charged n k y Y ![a.1,a.2] x ∂unit:=by
    have H:=(finTwoArrowEquiv ℤ).symm.tsum_eq (fun v:Lattice↦∫x,charged n k y Y v x ∂unit)
    simpa only [finTwoArrowEquiv_symm_apply] using H.symm
  rw [E,(proj_pair_sum N k y Y).tsum_prod]
  simp_rw [projection_group N k y Y]

theorem line_int{n:ℕ}(N:2≤n)(y:ℝ)(Y:0<y)(c:ℤ):Integrable (line n y c) unit:=by
  have U:Summable (fun d:ℤ↦vcap n y Y ![c,d]):=
    (vcap_sum n y Y).comp_injective (fun i j H↦by have E:=congrArg (fun v:Lattice↦v 1) H;simpa using E)
  apply (integrable_const (∑'d:ℤ,vcap n y Y ![c,d])).mono' (mline n y c).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x A
  have H(d:ℤ):‖w n y (c*y) ((c:ℝ)*x+d)‖≤vcap n y Y ![c,d]:=by
    rw [Real.norm_eq_abs,←coordinates n Y x c d]
    exact vbound N y x Y (abs_le.mpr ⟨by linarith [A.1],A.2⟩) _
  have S:Summable (fun d:ℤ↦‖w n y (c*y) ((c:ℝ)*x+d)‖):=U.of_nonneg_of_le (fun _↦norm_nonneg _) H
  unfold line periodize
  exact (norm_tsum_le_tsum_norm S).trans (S.tsum_le_tsum H U)

theorem projection_kill{n:ℕ}(N:2≤n)(k:ℕ)(y:ℝ)(Y:0<y){c:ℤ}(C:c≠0)(H:¬c∣(k:ℤ)):
    projection n k y c=0:=by
  have I:=line_int N y Y c
  have J:Integrable (fun x:ℝ↦RectangleBorel.char k x*(line n y c x:ℂ)) unit:=by
    have M:Measurable (fun x:ℝ↦RectangleBorel.char k x*(line n y c x:ℂ)):=
      (show Measurable (RectangleBorel.char k) by unfold RectangleBorel.char;fun_prop).mul
        (Complex.continuous_ofReal.measurable.comp (mline n y c))
    apply I.norm.mono' M.aestronglyMeasurable
    filter_upwards with x
    rw [norm_mul,RectangleBorel.char_norm,one_mul,Complex.norm_real]
  have E:=RectangleBorel.periodic_kill k (line n y c) (1/(c:ℝ)) (line_period n y c) (line_short n y C) (RectangleBorel.char_nondivisor k C H)
  rw [intervalIntegral.integral_of_le zero_le_one] at E
  have Z:=integral_re J
  rw [E] at Z
  simpa only [Complex.zero_re,RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    RectangleBorel.char_re,projection,osc] using Z

theorem projection_zero(n k:ℕ)(K:0<k)(y:ℝ):projection n k y 0=0:=by
  have E(x:ℝ):line n y 0 x=periodize n y 0 0:=by unfold line;simp
  unfold projection
  simp_rw [E]
  rw [integral_mul_const,RectangleBorel.cos_average_zero k K,zero_mul]

theorem projection_mirror(n k:ℕ)(y:ℝ)(c:ℤ):projection n k y (-c)=projection n k y c:=by
  unfold projection
  simp_rw [line_mirror]

#print axioms actual_group
#print axioms projection_kill
end AdS5CFT4.Localization.RankTheta
