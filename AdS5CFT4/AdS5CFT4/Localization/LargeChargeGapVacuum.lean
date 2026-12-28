import AdS5CFT4.Localization.LargeChargeGapBarnesSum
/-! The genuine connected large-charge mass response subtracts the
ordinary vacuum at the same shrinking bare coupling. This subtraction
vanishes uniformly by the actual finite-rank tracefree gap moment. -/
noncomputable section
open Real Finset MvPolynomial MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.LargeChargeGap
open MassKernel MatrixStein ChiralQuadratic TTStarRadialMeasure TTStarLaguerreTower TTStarHankel

theorem density_zero{N:ℕ}(x:cartan N):density 0 x=(partition N)⁻¹:=by
  simp [density,tower,towerNorm,MassLocal.Lp,P,h,rising_zero]

theorem vacuum_Q_integrable{N:ℕ}(N2:1<N):
    Integrable (fun x:cartan N↦density 0 x*Q x) (weylMeasure N):=by
  simp_rw [density_zero,←Q_eval (by omega:0<N)]
  exact (poly_integrable _).const_mul _

theorem vacuum_Q_read{N:ℕ}(N2:1<N):
    (∫x:cartan N,density 0 x*Q x ∂weylMeasure N)=ChiralQuadratic.d N:=by
  simp_rw [density_zero,←Q_eval (by omega:0<N)]
  rw [integral_const_mul,mul_comm,←div_eq_mul_inv,←MatrixStein.measured]
  simpa [pow_one,pow_zero,W_one] using (Q_recurrence (by omega:0<N) 0)

def vacuumAverage(N:ℕ)(c:ℝ)(j:ℕ):ℝ:=∫x:cartan N,density 0 x*∑i:Fin N,∑k:Fin N,kernel (arg c j x i k) ∂weylMeasure N

def vacuumCap(N:ℕ)(c:ℝ)(j:ℕ):ℝ:=6*moment 3*c^2*((2*(j:ℝ))⁻¹)*(2*(N:ℝ))

theorem gapSq_sum{N:ℕ}(N2:1<N)(c:ℝ)(j:ℕ)(x:cartan N):
    ∑i:Fin N,∑k:Fin N,(arg c j x i k)^2=c^2*((2*(j:ℝ))⁻¹)*(2*(N:ℝ)*Q x):=by
  have E:=arg_moment c j 1 x
  simp only [gapScaledPoly,map_mul,eval_C,pow_one,gap2_point (by omega:0<N)] at E
  norm_num [←sum_div] at E
  have S:((2*(j:ℝ))⁻¹)=(j:ℝ)⁻¹*(1/2):=by
    by_cases J:j=0
    · subst j;simp
    · have Z:(j:ℝ)≠0:=by exact_mod_cast J
      field_simp [Z]
  rw [S]
  linear_combination 2*E

theorem vacuum_point{N:ℕ}(N2:1<N)(c:ℝ)(j:ℕ)(x:cartan N):
    0≤density 0 x*∑i:Fin N,∑k:Fin N,kernel (arg c j x i k) ∧
    density 0 x*∑i:Fin N,∑k:Fin N,kernel (arg c j x i k)≤vacuumCap N c j*(density 0 x*Q x):=by
  refine ⟨mul_nonneg (density_nonneg N2 _ _) (sum_nonneg fun _ _↦sum_nonneg fun _ _↦(bounds _).1),?_⟩
  have E:(∑i:Fin N,∑k:Fin N,kernel (arg c j x i k)) ≤
      (6*moment 3)*∑i:Fin N,∑k:Fin N,(arg c j x i k)^2:=by
    simp only [mul_sum]
    apply sum_le_sum;intro i _
    apply sum_le_sum;intro k _
    exact (bounds _).2.1.trans_eq (by ring)
  rw [gapSq_sum N2 c j x] at E
  exact (mul_le_mul_of_nonneg_left E (density_nonneg N2 0 x)).trans_eq (by unfold vacuumCap;ring)

theorem kernel_meas:Measurable kernel:=by
  unfold kernel
  apply Measurable.tsum
  intro m
  unfold curvature
  fun_prop

theorem vacuum_integrable{N:ℕ}(N2:1<N)(c:ℝ)(j:ℕ):
    Integrable (fun x:cartan N↦density 0 x*∑i:Fin N,∑k:Fin N,kernel (arg c j x i k)) (weylMeasure N):=by
  have M:Measurable (fun x:cartan N↦density 0 x*∑i:Fin N,∑k:Fin N,kernel (arg c j x i k)):=by
    apply Measurable.mul (density_meas 0)
    apply Finset.measurable_sum;intro i _
    apply Finset.measurable_sum;intro k _
    exact kernel_meas.comp (by unfold arg;fun_prop)
  apply ((vacuum_Q_integrable N2).const_mul (vacuumCap N c j)).mono' M.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (vacuum_point N2 c j x).1]
  exact (vacuum_point N2 c j x).2

theorem vacuum_bound{N:ℕ}(N2:1<N)(c:ℝ)(j:ℕ):
    0≤vacuumAverage N c j∧vacuumAverage N c j≤vacuumCap N c j*ChiralQuadratic.d N:=by
  refine ⟨integral_nonneg (fun x↦(vacuum_point N2 c j x).1),?_⟩
  calc _≤∫x:cartan N,vacuumCap N c j*(density 0 x*Q x) ∂weylMeasure N:=
      integral_mono (vacuum_integrable N2 c j) ((vacuum_Q_integrable N2).const_mul _) (fun x↦(vacuum_point N2 c j x).2)
       _=_:=by rw [integral_const_mul,vacuum_Q_read N2]

theorem vacuum_limit{N:ℕ}(N2:1<N)(c:ℝ):Tendsto (vacuumAverage N c) atTop (𝓝 0):=by
  have T:Tendsto (fun j:ℕ↦(2*(j:ℝ))⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:0<(2:ℝ)))
  have H:Tendsto (fun j:ℕ↦vacuumCap N c j*ChiralQuadratic.d N) atTop (𝓝 0):=by
    unfold vacuumCap
    simpa using ((T.const_mul (6*moment 3*c^2)).mul_const (2*(N:ℝ))).mul_const (ChiralQuadratic.d N)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall (fun j↦(vacuum_bound N2 c j).1)) (Eventually.of_forall (fun j↦(vacuum_bound N2 c j).2))

def connected(N:ℕ)(c:ℝ)(j:ℕ):ℝ:=barnesAverage N c j-vacuumAverage N c j
theorem connected_limit{N:ℕ}(N2:1<N)(c:ℝ):
    Tendsto (connected N c) atTop (𝓝 (limitingBarnes N c)):=by
  unfold connected
  simpa using (barnes_limit N2 c).sub (vacuum_limit N2 c)
#print axioms connected_limit
end AdS5CFT4.Localization.LargeChargeGap
