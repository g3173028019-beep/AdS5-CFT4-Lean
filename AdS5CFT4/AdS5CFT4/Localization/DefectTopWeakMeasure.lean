import AdS5CFT4.Localization.DefectTopFunctional
/-! # Weak limit of the actual compact topological defect measure
For the original sinh density, the scale 2y yields the literal radius
two semicircle as L→0+, with a single compact integrable envelope.
It is distinct from the strong Gaussian saddle scale sqrt(L)y. -/
open Real Set Filter MeasureTheory Polynomial
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectTopFunctional
open DefectTopMoment DefectTopSaddle

def base(y:ℝ):ℝ:=sqrt (1-y^2)
theorem base_bounds(y:ℝ):0≤base y ∧ base y≤1:=by
  unfold base
  exact ⟨sqrt_nonneg _,by simpa using sqrt_le_sqrt (show 1-y^2≤1 by nlinarith [sq_nonneg y])⟩

theorem base_zero(y:ℝ)(H:¬y∈Ioo (-1:ℝ) 1):base y=0:=by
  have E:1-y^2≤0:=by
    rw [mem_Ioo,not_and_or] at H
    rcases H with H|H
    · have U:y≤ -1:=le_of_not_gt H
      nlinarith only [mul_nonneg (show 0≤-1-y by linarith) (show 0≤1-y by linarith)]
    · have U:1≤y:=le_of_not_gt H
      nlinarith only [mul_nonneg (show 0≤y-1 by linarith) (show 0≤y+1 by linarith)]
  unfold base
  exact sqrt_eq_zero_of_nonpos E

theorem base_integrable{f:ℝ→ℝ}(F:Continuous f):Integrable (fun y↦f y*base y):=by
  have B : Continuous (fun y : ℝ ↦ base y) := by unfold base; fun_prop
  apply (F.mul B).integrable_of_hasCompactSupport
  have S:Function.support (fun y:ℝ↦f y*base y)⊆Icc (-1:ℝ) 1:=by
    intro y H
    by_contra K
    exact H (by simp [base_zero y (fun v↦K (Ioo_subset_Icc_self v))])
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc S

theorem sinh_unit_bound{x:ℝ}(H:x∈Icc (0:ℝ) 1):sinh x≤cosh 1*x:=by
  have B(z:ℝ)(hz:z∈Icc (0:ℝ) 1):‖cosh z‖≤cosh 1:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (cosh_pos z).le]
    exact cosh_le_cosh.2 (by rw [abs_of_nonneg hz.1,abs_one];exact hz.2)
  have D:=(convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _↦(hasDerivAt_sinh z).hasDerivWithinAt)
    B (show (0:ℝ)∈Icc 0 1 by norm_num) H
  rw [sinh_zero,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg H.1] at D
  exact (le_abs_self _).trans D

theorem weak_bound{L:ℝ}(H:0<L)(K:L≤1)(y:ℝ):
    0≤weight L y/L ∧ weight L y/L≤cosh 1*base y:=by
  have B:=base_bounds y
  have A:L*base y≤1:= (mul_le_mul_of_nonneg_left B.2 H.le).trans (by linarith)
  refine ⟨div_nonneg (sinh_nonneg_iff.mpr (mul_nonneg H.le B.1)) H.le,?_⟩
  apply (div_le_iff₀ H).2
  have P:=sinh_unit_bound (show L*base y∈Icc (0:ℝ) 1 from ⟨mul_nonneg H.le B.1,A⟩)
  simpa only [weight,base,mul_assoc,mul_left_comm,mul_comm] using P

theorem weak_density(y:ℝ):Tendsto (fun L:ℝ↦weight L y/L) (𝓝[>] 0) (𝓝 (base y)):=by
  have D:HasDerivAt (fun x:ℝ↦sinh (x*base y)) (base y) 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (base y)).sinh
  simpa only [smul_eq_mul,zero_add,zero_mul,sinh_zero,sub_zero,inv_mul_eq_div,base,weight] using D.tendsto_slope_zero_right

theorem raw_weak(f:ℝ→ℝ)(F:Continuous f):
    Tendsto (fun L:ℝ↦(∫y,f y*weight L y)/L) (𝓝[>] 0) (𝓝 (∫y,f y*base y)):=by
  have T:=tendsto_integral_filter_of_dominated_convergence
    (μ:=volume) (l:=𝓝[>] (0:ℝ)) (F:=fun L y↦f y*(weight L y/L)) (f:=fun y↦f y*base y)
    (fun y↦cosh 1*(|f y| *base y)) (Eventually.of_forall (fun L↦(F.mul ((show Continuous (fun y : ℝ ↦ weight L y) by unfold weight;fun_prop).div_const L)).aestronglyMeasurable))
    ?_ ((base_integrable F.abs).const_mul _) ?_
  · simp_rw [←mul_div_assoc,integral_div] at T
    exact T
  · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with L H K
    exact Eventually.of_forall (fun y↦by
      have A:=weak_bound H (le_of_lt K) y
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg A.1]
      exact (mul_le_mul_of_nonneg_left A.2 (abs_nonneg _)).trans_eq (by ring))
  · exact Eventually.of_forall (fun y↦(weak_density y).const_mul (f y))

theorem base_semicircle(f:ℝ→ℝ):
    (∫y:ℝ,f (2*y)*base y)=(π/2)*semicircle f:=by
  let g:ℝ→ℝ:=fun x↦sqrt (4-x^2)*f x
  have E(y:ℝ):g (2*y)=2*(f (2*y)*base y):=by
    unfold g base
    rw [show 4-(2*y)^2=4*(1-y^2) by ring,sqrt_mul (by norm_num),show sqrt (4:ℝ)=2 by norm_num]
    ring
  have A:=Measure.integral_comp_mul_left g (2:ℝ)
  simp_rw [E,integral_const_mul] at A
  rw [abs_of_pos (by norm_num:(0:ℝ)<(2:ℝ)⁻¹),smul_eq_mul] at A
  have S:Function.support g⊆Ioc (-2:ℝ) 2:=by
    intro x X
    by_contra N
    have H:4-x^2≤0:=by
      rw [mem_Ioc,not_and_or] at N
      rcases N with N|N
      · have K:x≤ -2:=le_of_not_gt N
        nlinarith only [mul_nonneg (show 0≤ -2-x by linarith) (show 0≤2-x by linarith)]
      · have K:2≤x:=le_of_not_ge N
        nlinarith only [mul_nonneg (show 0≤x-2 by linarith) (show 0≤x+2 by linarith)]
    exact X (by simp [g,sqrt_eq_zero_of_nonpos H])
  have B:(∫y,g y)=∫y in (-2:ℝ)..2,g y:=(intervalIntegral.integral_eq_integral_of_support_subset S).symm
  rw [B] at A
  unfold semicircle
  change _=(π/2)*(1/(2*π)*(∫y in (-2:ℝ)..2,g y))
  field_simp [Real.pi_ne_zero]
  linarith only [A]

def weakRead(p:ℝ[X]):ℝ:=semicircle fun x↦p.eval x
def semicircleE:ℝ[X] →ₗ[ℝ]ℝ where
  toFun:=weakRead
  map_add':=fun p q↦by
    unfold weakRead semicircle
    simp only [eval_add,mul_add]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),mul_add]
  map_smul':=fun r p↦by
    unfold weakRead semicircle
    simp only [Polynomial.smul_eq_C_mul,eval_mul,eval_C,smul_eq_mul,RingHom.id_apply]
    simp_rw [show ∀x:ℝ,sqrt (4-x^2)*(r*p.eval x)=r*(sqrt (4-x^2)*p.eval x) by intro;ring,intervalIntegral.integral_const_mul]
    ring

theorem weak_functional(p:ℝ[X]):
    Tendsto (fun L:ℝ↦E L 2 p) (𝓝[>] 0) (𝓝 (semicircleE p)):=by
  have A:=raw_weak (fun y↦p.eval (2*y)) (by fun_prop)
  have B:=raw_weak (fun _↦1) continuous_const
  have D:(∫y:ℝ,base y)=π/2:=by simpa [semicircle_mass] using base_semicircle (fun _↦1)
  have C:(∫y:ℝ,p.eval (2*y)*base y)=(π/2)*semicircleE p:=base_semicircle (fun x↦p.eval x)
  simp only [one_mul,D] at B
  rw [C] at A
  have T:=A.div B (by positivity : π/2≠0)
  rw [mul_div_cancel_left₀ _ (by positivity : π/2≠0)] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with L H
  change 0<L at H
  have J0:(∫y:ℝ,weight L y)=J L 0:=by simp [J]
  simp only [Pi.div_apply,E_apply,read,J0]
  field_simp [H.ne', (Jpos H).ne'] <;> ring

theorem semicircle_positive{p:ℝ[X]}(P:p≠0):0<semicircleE (p^2):=by
  have Q:=base_semicircle (fun x↦(p^2).eval x)
  change (∫y:ℝ,(p^2).eval (2*y)*base y)=(π/2)*semicircleE (p^2) at Q
  simp only [eval_pow] at Q
  have E:0<∫y:ℝ,(p.eval (2*y))^2*base y:=by
    let f:ℝ→ℝ:=fun y↦(p.eval (2*y))^2*base y
    have C:Continuous f:=by unfold f base;fun_prop
    apply (integral_pos_iff_support_of_nonneg (fun y↦mul_nonneg (sq_nonneg _) (base_bounds y).1)
      (base_integrable ((p.continuous.comp (show Continuous (fun y:ℝ↦2*y) by fun_prop)).pow 2))).mpr
    obtain ⟨y,Y,V⟩:=nonzero_eval (t:=2) (by norm_num) P
    have B:0<base y:=by
      unfold base
      apply sqrt_pos.mpr
      nlinarith [mul_pos (sub_pos.mpr Y.2) (show 0<1+y by linarith [Y.1])]
    exact (isOpen_ne_fun C continuous_const).measure_pos (μ:=volume)
      ⟨y,(mul_pos (sq_pos_of_ne_zero V) B).ne'⟩
  rw [Q] at E
  exact pos_of_mul_pos_right E (by positivity)

#print axioms weak_functional
#print axioms semicircle_positive
end AdS5CFT4.Localization.DefectTopFunctional
