import AdS5CFT4.Localization.OneBoxWilsonConnected
import AdS5CFT4.Localization.OneBoxWeakCoefficient
import AdS5CFT4.Localization.OneBoxWeakEven

/-! Actual weighted residue scale derivatives at independently fixed
Wilson source t. The unbounded Wilson factor is included in the true
integrable majorant before differentiating. -/
noncomputable section
open MeasureTheory Real Filter Finset Set
open scoped Topology
namespace AdS5CFT4.Localization.OneBox
open MassLinear MassWilson

def weightedWeak {N : ℕ} (b : Bool) (t : ℝ) (k : ℕ) (s : ℝ) (p : cartan N×ℝ) : ℝ :=
  traceCircle b t p.1 * (if k=0 then weak0 s p else if k=1 then weak1 s p else weak2 s p)

def weightedMeas {N : ℕ} (b : Bool) (t : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∫ p : cartan N×ℝ,weightedWeak b t k s p ∂(weylMeasure N).prod volume

def weightedMajor {N : ℕ} (b : Bool) (t : ℝ) (p : cartan N×ℝ) : ℝ :=
  traceCircle b t p.1*major p

theorem rdom_exp {N : ℕ} (x : cartan N) :
    rdom x≤((N:ℝ)+1)*exp (2*size x) := by
  have S:=size_nonneg x
  have B : ∀ i : Fin N, (x i)^2≤exp (2*size x) := by
    intro i
    have E : |x i|≤exp (size x):=(coord_le x i).trans (by linarith [Real.add_one_le_exp (size x)])
    have K := pow_le_pow_left₀ (abs_nonneg (x i)) E 2
    simpa only [sq_abs,←Real.exp_natCast_mul,Nat.cast_ofNat] using K
  have C : (∑ i : Fin N,(x i)^2) ≤ N*exp (2*size x) := by
    simpa using sum_le_sum (s:=univ) (fun i _ ↦ B i)
  have D : 1≤exp (2*size x) := Real.one_le_exp (by positivity)
  unfold rdom
  linarith

theorem weighted_radial_i {N : ℕ} (hN : 0<N) (b : Bool) (t : ℝ) :
    Integrable (fun x : cartan N ↦ traceCircle b t x*(rdom x)^3) (weylMeasure N) := by
  have C : Measurable (fun x : cartan N ↦ traceCircle b t x*(rdom x)^3) :=
    (trace_meas b t).mul (by unfold rdom;fun_prop)
  refine ((size_exp N (2*|t|+6)).const_mul (((N:ℝ)+1)^3)).mono' C.aestronglyMeasurable ?_
  filter_upwards with x
  have P : 0≤rdom x := by unfold rdom;positivity
  have Q := pow_le_pow_left₀ P (rdom_exp x) 3
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (trace_positive hN b t x),
      Real.norm_eq_abs,abs_of_nonneg (pow_nonneg P _)]
  calc
    _≤exp (2*|t| * size x)*(((N:ℝ)+1)*exp (2*size x))^3 :=
      mul_le_mul (trace_bound hN b t x) Q (pow_nonneg P _) (exp_pos _).le
    _=_:=by rw [mul_pow,←Real.exp_natCast_mul,add_mul,Real.exp_add]; norm_num;ring

theorem weightedMajor_i {N : ℕ} (hN : 0<N) (b : Bool) (t : ℝ) :
    Integrable (weightedMajor (N:=N) b t) ((weylMeasure N).prod volume) := by
  refine (((weighted_radial_i hN b t).const_mul ((N:ℝ)*(8*(N:ℝ)+20))).mul_prod integrable_inv_one_add_sq).congr ?_
  filter_upwards with p
  unfold weightedMajor major
  ring

theorem weightedWeak_meas {N : ℕ} (b : Bool) (t : ℝ) (k : ℕ) (s : ℝ) :
    Measurable (weightedWeak (N:=N) b t k s) := by
  unfold weightedWeak
  apply (trace_meas b t).comp measurable_fst |>.mul
  split
  · exact (joint_cont N s).measurable
  · split
    · exact (weak1_cont s).measurable
    · exact (weak2_cont s).measurable

theorem weighted_bounds {N : ℕ} (hN : 0<N) (b : Bool) (t : ℝ) (p : cartan N×ℝ)
    {s : ℝ} (S : |s|≤1) :
    ‖weightedWeak b t 1 s p‖≤weightedMajor b t p ∧
    ‖weightedWeak b t 2 s p‖≤weightedMajor b t p := by
  unfold weightedWeak weightedMajor
  norm_num only [Nat.reduceEqDiff,if_false,if_true]
  simp only [norm_mul,Real.norm_eq_abs (traceCircle b t p.1),abs_of_pos (trace_positive hN b t p.1)]
  exact ⟨mul_le_mul_of_nonneg_left (derivative1_bound p s S) (trace_positive hN b t p.1).le,
    mul_le_mul_of_nonneg_left (derivative2_bound p s S) (trace_positive hN b t p.1).le⟩

local instance (N:ℕ):IsFiniteMeasure (weylMeasure N):=by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero:(1:ℝ)≠0)).1
  apply Integrable.of_integral_ne_zero
  rw [MassLinear.measure_one]
  exact (partition_pos N).ne'

theorem weightedWeak0_i {N : ℕ} (hN : 0<N) (b : Bool) (t s : ℝ) :
    Integrable (weightedWeak (N:=N) b t 0 s) ((weylMeasure N).prod volume) := by
  have C : AEStronglyMeasurable (weightedWeak (N:=N) b t 0 s) ((weylMeasure N).prod volume) := (weightedWeak_meas (N:=N) b t 0 s).aestronglyMeasurable
  rw [integrable_prod_iff C]
  refine ⟨Eventually.of_forall (fun x ↦ ?_),?_⟩
  · simpa [weightedWeak,weak0,jointKernel] using (kernel_integrable (scaled s x)).const_mul (traceCircle b t x)
  · refine ((observable_int (circleTest hN b t)).mul_const ((N:ℝ)*Real.pi)).mono'
      C.norm.integral_prod_right' ?_
    filter_upwards with x
    have E : (∫u:ℝ,‖weightedWeak b t 0 s (x,u)‖) =
      traceCircle b t x * ∫u:ℝ,positiveKernel (scaled s x) u := by
      simp_rw [weightedWeak,if_true,weak0,jointKernel,norm_mul,
        Real.norm_eq_abs,abs_of_pos (trace_positive hN b t x),abs_of_nonneg (kernel_nonneg _ _)]
      rw [integral_const_mul]
    rw [E,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (trace_positive hN b t x).le (kernel_mass_bound _).1)]
    exact mul_le_mul_of_nonneg_left (kernel_mass_bound _).2 (trace_positive hN b t x).le

theorem weightedWeak_d1 {N : ℕ} (b : Bool) (t s : ℝ) (p : cartan N×ℝ) :
    HasDerivAt (weightedWeak b t 0 · p) (weightedWeak b t 1 s p) s := by
  simpa [weightedWeak] using (weak_d1 p s).const_mul (traceCircle b t p.1)

theorem weightedWeak_d2 {N : ℕ} (b : Bool) (t s : ℝ) (p : cartan N×ℝ) :
    HasDerivAt (weightedWeak b t 1 · p) (weightedWeak b t 2 s p) s := by
  simpa [weightedWeak] using (weak_d2 p s).const_mul (traceCircle b t p.1)

theorem weightedMeas_first {N : ℕ} (hN : 0<N) (b : Bool) (t : ℝ) {s : ℝ}
    (S : s∈Ioo (-1:ℝ) 1) :
    HasDerivAt (weightedMeas (N:=N) b t 0) (weightedMeas (N:=N) b t 1 s) s :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=weightedWeak (N:=N) b t 0) (F':=weightedWeak (N:=N) b t 1)
    (Icc_mem_nhds S.1 S.2)
    (Eventually.of_forall (fun r ↦ (weightedWeak_meas b t 0 r).aestronglyMeasurable))
    (weightedWeak0_i hN b t s) (weightedWeak_meas b t 1 s).aestronglyMeasurable
    (Eventually.of_forall (fun p r R ↦ (weighted_bounds hN b t p (abs_le.mpr R)).1))
    (weightedMajor_i hN b t) (Eventually.of_forall (fun p r _ ↦ weightedWeak_d1 b t r p))).2

theorem weightedMeas_second {N : ℕ} (hN : 0<N) (b : Bool) (t : ℝ) :
    HasDerivAt (deriv (weightedMeas (N:=N) b t 0))
      (weightedMeas (N:=N) b t 2 0) 0 := by
  have S:(0:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  have E:deriv (weightedMeas (N:=N) b t 0)=ᶠ[𝓝 (0:ℝ)] weightedMeas (N:=N) b t 1:=by
    filter_upwards [Ioo_mem_nhds S.1 S.2] with s M
    exact (weightedMeas_first hN b t M).deriv
  have I:Integrable (weightedWeak (N:=N) b t 1 0) ((weylMeasure N).prod volume):=
    (weightedMajor_i hN b t).mono' (weightedWeak_meas b t 1 0).aestronglyMeasurable
      (Eventually.of_forall (fun p↦(weighted_bounds hN b t p (by norm_num : |(0:ℝ)|≤1)).1))
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=weightedWeak (N:=N) b t 1) (F':=weightedWeak (N:=N) b t 2)
    (Icc_mem_nhds S.1 S.2)
    (Eventually.of_forall (fun r ↦ (weightedWeak_meas b t 1 r).aestronglyMeasurable))
    I (weightedWeak_meas b t 2 0).aestronglyMeasurable
    (Eventually.of_forall (fun p r R ↦ (weighted_bounds hN b t p (abs_le.mpr R)).2))
    (weightedMajor_i hN b t) (Eventually.of_forall (fun p r _ ↦ weightedWeak_d2 b t r p))).2).congr_of_eventuallyEq E

#print axioms weightedMeas_first
#print axioms weightedMeas_second
end AdS5CFT4.Localization.OneBox
