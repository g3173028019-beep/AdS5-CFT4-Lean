import AdS5CFT4.Localization.MassModular
/-! # First SU(N) integrated four-point coefficient from the true S⁴ mass response
θ-independent (perturbative zero-instanton) sector only. The equality of the
spacetime CFT Ward functional and this partition response is separate physics. -/
open MeasureTheory Real Filter Finset Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.MassIntegrated
open MassKernel MassCurvature MassLaplacianKernel MassModular MassCoupling MassPairs

def pairJ {N} (s : ℝ) (x : cartan N) := ∑ i,∑ j,J (s*X i j x)
theorem int_pairJ {N} (s : ℝ) (i j : Fin N) :
    Integrable (fun x : cartan N ↦J (s*X i j x)) (weylMeasure N) := by
  let μ := weylMeasure N
  have m : Measurable (X i j) := by unfold X;fun_prop
  have h := (((i2 μ (X i j) m (int_gap i j 2) s).const_mul (s^2)).add
    ((i1 μ (X i j) m (int_gap i j 2) s).const_mul (3*s))).div_const 16
  apply h.congr;filter_upwards with x
  unfold J;dsimp;ring
theorem true_integral (N : ℕ) (s : ℝ) : G N s=(∫ x,pairJ s x ∂weylMeasure N)/partition N := by
  unfold pairJ G W sourceJ
  rw [integral_finsetSum _ (fun i _ ↦integrable_finsetSum _ (fun j _ ↦int_pairJ s i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦int_pairJ s _ j)]

theorem band (N : ℕ) (s : ℝ) : 3*s^2*moment 3*P N 2-15*s^4*moment 5*P N 4 ≤ G N s ∧
    G N s ≤ 3*s^2*moment 3*P N 2 ∧
    G N s ≤ 3*s^2*moment 3*P N 2-15*s^4*moment 5*P N 4+42*s^6*moment 7*P N 6 := by
  let A := 3*s^2*moment 3
  let B := 15*s^4*moment 5
  let C := 42*s^6*moment 7
  have p (x : cartan N) : A*pair 2 x-B*pair 4 x ≤ pairJ s x ∧ pairJ s x ≤ A*pair 2 x ∧
      pairJ s x ≤ A*pair 2 x-B*pair 4 x+C*pair 6 x := by
    simp only [pairJ,pair,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    refine ⟨sum_le_sum (fun i _ ↦sum_le_sum (fun j _ ↦?_)),sum_le_sum (fun i _ ↦sum_le_sum (fun j _ ↦?_)),
      sum_le_sum (fun i _ ↦sum_le_sum (fun j _ ↦?_))⟩ <;> simp only [A,B,C,X]
    · linarith only [(bracket (s*(x i-x j))).1]
    · linarith only [(bracket (s*(x i-x j))).2.1]
    · linarith only [(bracket (s*(x i-x j))).2.2]
  have I := (int_pair N 2).const_mul A
  have J := (int_pair N 4).const_mul B
  have K := (int_pair N 6).const_mul C
  have Q : Integrable (pairJ (N:=N) s) (weylMeasure N) :=
    integrable_finsetSum _ (fun i _ ↦integrable_finsetSum _ (fun j _ ↦int_pairJ s i j))
  have H := integral_mono (I.sub J) Q (fun x ↦(p x).1)
  have V := integral_mono Q I (fun x ↦(p x).2.1)
  have W := integral_mono Q ((I.sub J).add K) (fun x ↦(p x).2.2)
  rw [integral_add' (I.sub J) K] at W
  simp only [Pi.sub_apply,integral_sub I J,integral_const_mul] at H V W
  rw [true_integral]
  unfold P;unfold A B C at *
  have Z := partition_pos N
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> linarith only [H,V,W]

/-- a=N g²/(4π²)=4Ns². G/a→3(N²−1)ζ(3)/2 for every N>0, in particular it
vanishes in the SU(1) case. -/
theorem weak {N : ℕ} (hN : 0<N) :
    Tendsto (fun s : ℝ ↦G N s/(4*N*s^2)) (𝓝[≠] 0) (𝓝 ((3/2)*((N:ℝ)^2-1)*moment 3)) := by
  have F : Tendsto (fun s : ℝ ↦(3*moment 3*P N 2-15*s^2*moment 5*P N 4)/(4*N))
    (𝓝[≠] 0) (𝓝 (3*moment 3*P N 2/(4*N))) := by
    have H : Continuous (fun s : ℝ ↦(3*moment 3*P N 2-15*s^2*moment 5*P N 4)/(4*N)) := by fun_prop
    have T := (H.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
    simpa only [zero_pow (by decide : 2≠0),mul_zero,zero_mul,sub_zero] using T
  have Z : 0<(N:ℝ) := by exact_mod_cast hN
  have ID : (3/2)*((N:ℝ)^2-1)*moment 3=3*moment 3*P N 2/(4*N) := by rw [measured_pair_two hN];field_simp;ring
  rw [ID]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' F tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have nz : 0<s^2 := sq_pos_of_ne_zero hs
    apply (le_div_iff₀ (by positivity)).2
    have H := (band N s).1
    field_simp;linarith only [H]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have nz : 0<s^2 := sq_pos_of_ne_zero hs
    apply (div_le_iff₀ (by positivity)).2
    have H := (band N s).2.1
    field_simp;linarith only [H]
#print axioms weak
end AdS5CFT4.Localization.MassIntegrated
