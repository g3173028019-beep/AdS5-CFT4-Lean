import AdS5CFT4.Localization.MassHessian
import AdS5CFT4.Localization.MassPairs
/-! # Uniform finite-rank zero-instanton mass response and first weak-coupling jet
Remainders are integrated over the entire (unbounded) original Cartan ensemble.
No formal expansion commuted blindly with Gaussian integration. -/
open MeasureTheory Real Finset Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.MassPerturbation
open MassKernel MassAction MassEnvelope MassHessian MassPairs

theorem int_kernel {N} (i j : Fin N) (s : ℝ) :
    Integrable (fun x : cartan N ↦kernel (gap s x i j)) (weylMeasure N) := by
  apply ((int_gap i j 2).const_mul (6*s^2*moment 3)).mono' ((m_kernel.comp (by unfold gap;fun_prop)).aestronglyMeasurable)
  filter_upwards with x
  rw [norm_eq_abs,Function.comp_apply,abs_of_nonneg (bounds _).1]
  exact (bounds _).2.1.trans_eq (by unfold gap;ring)
theorem int_insert (N : ℕ) (s : ℝ) : Integrable (insert (N:=N) s) (weylMeasure N) :=
  integrable_finsetSum univ (fun i _ ↦integrable_finsetSum univ (fun j _ ↦int_kernel i j s))

theorem point_bounds {N} (x : cartan N) (s : ℝ) :
    6*s^2*moment 3*pair 2 x-10*s^4*moment 5*pair 4 x ≤ insert s x ∧
    insert s x ≤ 6*s^2*moment 3*pair 2 x ∧
    insert s x ≤ 6*s^2*moment 3*pair 2 x-10*s^4*moment 5*pair 4 x+14*s^6*moment 7*pair 6 x := by
  have h (i j : Fin N) := perturbative_band (gap s x i j)
  simp only [MassAction.insert,pair,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  refine ⟨sum_le_sum (fun i _ ↦sum_le_sum (fun j _ ↦?_)),sum_le_sum (fun i _ ↦sum_le_sum (fun j _ ↦?_)),
    sum_le_sum (fun i _ ↦sum_le_sum (fun j _ ↦?_))⟩
  · have H := (h i j).1;unfold gap at H ⊢;linarith
  · have H := (bounds (gap s x i j)).2.1;unfold gap at H ⊢;linarith
  · have H := (h i j).2;unfold gap at H ⊢;linarith

theorem band (N : ℕ) (s : ℝ) :
    6*s^2*moment 3*P N 2-10*s^4*moment 5*P N 4 ≤ response N s ∧
    response N s ≤ 6*s^2*moment 3*P N 2 ∧
    response N s ≤ 6*s^2*moment 3*P N 2-10*s^4*moment 5*P N 4+14*s^6*moment 7*P N 6 := by
  let A := 6*s^2*moment 3
  let B := 10*s^4*moment 5
  let C := 14*s^6*moment 7
  have I := (int_pair N 2).const_mul A
  have J := (int_pair N 4).const_mul B
  have K := (int_pair N 6).const_mul C
  have Q := int_insert N s
  have H := integral_mono (I.sub J) Q (fun x ↦(point_bounds x s).1)
  have V := integral_mono Q I (fun x ↦(point_bounds x s).2.1)
  have W := integral_mono Q ((I.sub J).add K) (fun x ↦(point_bounds x s).2.2)
  rw [integral_add' (I.sub J) K] at W
  simp only [Pi.add_apply,Pi.sub_apply,integral_add (I.sub J) K,integral_sub I J,integral_const_mul] at H V W
  unfold response P
  unfold A B C at *
  have Z := partition_pos N
  constructor
  · field_simp;linarith only [H]
  constructor
  · field_simp;linarith only [V]
  · field_simp;linarith only [W]

/-- First perturbative coefficient for the physical mass deformation, before the
Laplace operator in the separate SUSY Ward identity. Parameter s=g/(4π). -/
theorem leading {N : ℕ} (hN : 0<N) :
    Tendsto (fun s : ℝ ↦deriv (deriv (fun m ↦log (Z N s m))) 0 /s^2)
      (𝓝[≠] 0) (𝓝 (12*moment 3*N*((N:ℝ)^2-1))) := by
  simp only [log_mass_hessian]
  have F : Tendsto (fun s : ℝ ↦6*moment 3*P N 2-10*s^2*moment 5*P N 4)
    (𝓝[≠] 0) (𝓝 (6*moment 3*P N 2)) := by
    have H : Continuous (fun s : ℝ ↦6*moment 3*P N 2-10*s^2*moment 5*P N 4) := by fun_prop
    have T := (H.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
    simpa only [zero_pow (by decide : 2≠0),mul_zero,zero_mul,sub_zero] using T
  have ID : 12*moment 3*N*((N:ℝ)^2-1)=6*moment 3*P N 2 := by rw [measured_pair_two hN];ring
  rw [ID]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' F tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have nz : 0<s^2 := sq_pos_of_ne_zero hs
    apply (le_div_iff₀ nz).2;have H := (band N s).1;linarith only [H]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have nz : 0<s^2 := sq_pos_of_ne_zero hs
    apply (div_le_iff₀ nz).2;have H := (band N s).2.1;linarith only [H]
#print axioms leading
end AdS5CFT4.Localization.MassPerturbation
