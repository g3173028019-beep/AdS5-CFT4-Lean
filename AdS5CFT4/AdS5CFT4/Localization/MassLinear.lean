import AdS5CFT4.Localization.SpectralMoments
/-! # Joint Gaussian-Weyl exponential domination
Only the norm envelope is bounded by a sum over orthants. All Cartan linear
source MGFs and polynomial integrability statements use the true Weyl measure. -/
open MeasureTheory ProbabilityTheory Real Finset Filter Set
open scoped ENNReal Topology
noncomputable section
namespace AdS5CFT4.Localization.MassLinear

def lin {N} (h x : cartan N) := ∑ i,h i*x i
def size {N} (x : cartan N) := ∑ i,|x i|

theorem finite_exp {N} (h : cartan N) :
    Integrable (fun x ↦ exp (lin h x)) (weylMeasure N) := by
  have W : Measurable (weylWeight (N:=N)) := by
    simp_rw [show (weylWeight : cartan N → ℝ) = fun x ↦
      (∏ i : Fin N,∏ j ∈ Finset.Ioi i,(x j-x i))^2 from funext weylWeight_differences]
    fun_prop
  rw [weylMeasure, integrable_withDensity_iff_integrable_smul₀' (f:=fun x : cartan N ↦ ENNReal.ofReal (weylWeight x))
    (ENNReal.measurable_ofReal.comp W).aemeasurable (by simp)]
  refine (integrable_sourceWeight h).congr (Eventually.of_forall (fun x ↦ ?_))
  simp [sourceWeight,lin,Real.exp_sum,ENNReal.toReal_ofReal (show 0≤weylWeight x from sq_nonneg _)]

theorem expSet {N} (h : cartan N) : integrableExpSet (lin h) (weylMeasure N)=univ := by
  ext t
  simp only [integrableExpSet,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
  exact (finite_exp (fun i ↦ t*h i)).congr (Eventually.of_forall (fun x ↦ by simp only [lin,Finset.mul_sum,mul_assoc]))

theorem mgf_eq {N} (h : cartan N) (t : ℝ) : mgf (lin h) (weylMeasure N) t =
    sourceIntegral (fun i ↦ t*h i) := by
  simp [mgf,integral_weylMeasure,lin,Finset.mul_sum,sourceIntegral,sourceWeight,Real.exp_sum,mul_assoc]

theorem power {N} (h : cartan N) (d : ℕ) : Integrable (fun x ↦ (lin h x)^d) (weylMeasure N) :=
  integrable_pow_of_mem_interior_integrableExpSet (by rw [expSet];simp) d

theorem size_nonneg {N} (x : cartan N) : 0≤size x := sum_nonneg (fun _ _ ↦abs_nonneg _)
theorem coord_le {N} (x : cartan N) (i : Fin N) : |x i|≤size x :=
  single_le_sum (f:=fun j ↦|x j|) (fun _ _ ↦abs_nonneg _) (mem_univ i)

theorem size_exp (N : ℕ) (D : ℝ) :
    Integrable (fun x : cartan N ↦ exp (D*size x)) (weylMeasure N) := by
  let h := fun (b : Fin N→Bool) (i : Fin N) ↦ if b i then D else -D
  have H := integrable_finsetSum univ (fun b _ ↦ finite_exp (h b))
  apply H.mono' (Continuous.aestronglyMeasurable (by unfold size;fun_prop))
  filter_upwards with x
  let choose := fun (i : Fin N) ↦ decide (0≤x i)
  have E (i : Fin N) : D*|x i|=h choose i*x i := by
    by_cases hi : 0≤x i
    · simp [h,choose,hi,abs_of_nonneg hi]
    · simp [h,choose,hi,abs_of_neg (lt_of_not_ge hi)]
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),size,Finset.mul_sum]
  simp_rw [E]
  exact single_le_sum (f:=fun b ↦exp (lin (h b) x)) (fun b _ ↦(exp_pos _).le) (mem_univ choose)

theorem measure_one (N : ℕ) : ∫ _ : cartan N, (1:ℝ) ∂weylMeasure N = partition N := by
  rw [integral_weylMeasure];simp [partition,sourceIntegral,sourceWeight]
#print axioms size_exp
end AdS5CFT4.Localization.MassLinear
