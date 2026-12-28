import AdS5CFT4.Localization.ClassicalRootPairCounting
import AdS5CFT4.Localization.SelectedHermiteGap
import AdS5CFT4.Localization.SelectedHermiteOnePoint
import AdS5CFT4.Localization.SelectedParityReflection
import AdS5CFT4.Localization.ClassicalRootMassWeak
/-! The exact all-coupling finite-rank perturbative B/C/D integrated
mass observable of the already proved actual root Gaussian measure.
Both pair roots (sum and difference) are measured by the selected
even/odd joint Hermite kernel and true reflected Gaussian law.
The remaining B/C axis roots use the independently measured
single-orbital density at the actual root length k. -/
open MeasureTheory ProbabilityTheory Finset Real
noncomputable section
namespace AdS5CFT4.Localization.ClassicalRootMass
open MassKernel MassLaplacianKernel MassCoupling SelectedJoint SelectedHermiteIntegral
def occ(N k:ℕ):Fin N→ℕ:=OrientifoldWilson.chosen (parity k) N
lemma occ_injective(N k:ℕ):Function.Injective (occ N k):=OrientifoldWilson.chosen_injective (parity k) N
lemma source_weight(N k:ℕ):weight (occ N k)=OrientifoldHermiteParity.parityWeyl (parity k):=
  funext (OrientifoldWilson.measure_weight (parity k) (parity_le k))
lemma source_partition(N k:ℕ):part (occ N k)=P N k:=(part_exact N (parity k) (parity_le k)).symm
def test(s z:ℝ):ℝ:=J (s*z)
lemma test_even(s z:ℝ):test s (-z)=test s z:=by
  unfold test
  rw [←(as_sum (s*(-z))).tsum_eq,←(as_sum (s*z)).tsum_eq]
  congr 1
  funext j
  simp [MassLaplacianKernel.term,mul_neg]
lemma test_meas(s:ℝ):Measurable (test s):=DGWThreeGap.J_measurable.comp (by fun_prop)
def testBound(s:ℝ):ℝ:=3*s^2*MassKernel.moment 3
lemma testBound_nonneg(s:ℝ):0≤testBound s:=by
  unfold testBound
  have H:0≤MassKernel.moment 3:=tsum_nonneg (fun j↦by have P:=p_pos j;positivity)
  positivity
lemma test_bound(s z:ℝ):|test s z|≤testBound s*(1+z^2):=by
  have H:|test s z|≤testBound s*z^2:=by unfold test testBound;convert DGWThreeGap.J_abs (s*z) using 1 <;>ring
  exact H.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (testBound_nonneg s))
def axisTest(k:ℕ)(s z:ℝ):ℝ:=test (s*(k:ℝ)) z
lemma axis_read(k:ℕ)(s z:ℝ):axisTest k s z=J (s*((k:ℝ)*z)):=by unfold axisTest test;rw [mul_assoc]
def pairRaw(n k:ℕ)(s:ℝ)(sgn:Bool)(x:cartan (n+2)):ℝ:=
  weight (occ (n+2) k) x*(∑i:Fin (n+2),∑l:Fin (n+1),
      if sgn then test s (x i+x (i.succAbove l)) else test s (x i-x (i.succAbove l)))
def axisRaw(n k:ℕ)(s:ℝ)(x:cartan (n+2)):ℝ:=
  weight (occ (n+2) k) x*∑i:Fin (n+2),axisTest k s (x i)
lemma pairRaw_int(n k:ℕ)(s:ℝ)(sgn:Bool):Integrable (pairRaw n k s sgn) (gaussianCartan (n+2)):=by
  let ν:=occ (n+2) k
  let f:ℝ×ℝ→ℝ:=fun p↦if sgn then test s (p.1+p.2) else test s (p.1-p.2)
  have M:=test_meas s
  have H:=testBound_nonneg s
  have A:admissible ν f:=by
    cases sgn
    · exact SelectedJoint.gap_admissible ν (test s) M H (test_bound s)
    · exact plus_admissible (parity k) _ (parity_le k) _ M H (test_bound s)
  unfold pairRaw
  simp_rw [mul_sum]
  exact integrable_finsetSum _ (fun i _↦integrable_finsetSum _ (fun l _↦marked_int n ν f A i l))
lemma axisRaw_int(n k:ℕ)(K:k≤2)(s:ℝ):Integrable (axisRaw n k s) (gaussianCartan (n+2)):=by
  unfold axisRaw
  simp_rw [mul_sum,axis_read,source_weight]
  apply integrable_finsetSum
  intro i _
  have H:=intJ k K (Sum.inr i : Root (n+2)) s
  rw [root_integrability] at H
  exact H
lemma G_raw(n k:ℕ)(K:k≤2)(s:ℝ):
    G (n+2) k s=
      2*(∫x:cartan (n+2),weight (occ (n+2) k) x*∑r∈roots (n+2) k,test s (rootVal k x r)
        ∂gaussianCartan (n+2))/part (occ (n+2) k):=by
  unfold G W sourceJ
  rw [←integral_finsetSum _ (fun r _↦intJ k K r s),measured_root,source_weight,source_partition]
  rfl
lemma raw_split(n k:ℕ)(s:ℝ)(x:cartan (n+2)):
    weight (occ (n+2) k) x*(∑r∈roots (n+2) k,test s (rootVal k x r))=
      (pairRaw n k s false x+pairRaw n k s true x)/2+(if k=0 then 0 else axisRaw n k s x):=by
  rw [count_positive_roots n k x (test s) (test_even s)]
  unfold pairRaw axisRaw
  simp only [Bool.false_eq_true,if_false,if_true]
  have E:∀i:Fin (n+2),test s ((k:ℝ)*x i)=axisTest k s (x i):=by intro i;rw [axis_read];rfl
  simp_rw [E]
  by_cases K:k=0 <;>simp [K] <;>ring
theorem G_observed(n k:ℕ)(K:k≤2)(s:ℝ):
    G (n+2) k s=
      2*observed n (occ (n+2) k) (fun p↦test s (p.1-p.2))+
      (if k=0 then 0 else 2*oneObserved (occ (n+2) k) (axisTest k s)):=by
  rw [G_raw n k K s]
  simp_rw [raw_split]
  have I:Integrable (fun x↦(pairRaw n k s false x+pairRaw n k s true x)/2) (gaussianCartan (n+2)):=
    ((pairRaw_int n k s false).add (pairRaw_int n k s true)).div_const 2
  have P:0<part (occ (n+2) k):=part_positive _ (occ_injective _ _)
  have E:=plus_minus_actual (parity k) n (parity_le k) (test s) (test_meas s) (testBound_nonneg s) (test_bound s)
  change observed n (occ (n+2) k) (fun p↦test s (p.1+p.2))=
    observed n (occ (n+2) k) (fun p↦test s (p.1-p.2)) at E
  have EP:(∫x,pairRaw n k s true x ∂gaussianCartan (n+2))=
      ∫x,pairRaw n k s false x ∂gaussianCartan (n+2):=by
    unfold observed at E
    apply (div_left_inj₀ P.ne').mp
    exact E
  by_cases K0:k=0
  · simp only [K0,if_true,add_zero]
    rw [integral_div,integral_add (pairRaw_int n _ s false) (pairRaw_int n _ s true)]
    rw [show (∫x,pairRaw n 0 s true x ∂gaussianCartan (n+2))=
      ∫x,pairRaw n 0 s false x ∂gaussianCartan (n+2) by simpa [K0] using EP]
    unfold pairRaw observed
    simp
    ring
  · simp only [K0,if_false]
    rw [integral_add I (axisRaw_int n k K s),integral_div,integral_add (pairRaw_int n k s false) (pairRaw_int n k s true),EP]
    unfold pairRaw axisRaw observed oneObserved
    simp
    ring
theorem G_spectral(n k:ℕ)(K:k≤2)(s:ℝ):
    G (n+2) k s=
      2*(∫z:ℝ,test s z*(gapPoly (occ (n+2) k)).eval z ∂gaussianReal 0 2)+
        (if k=0 then 0 else 2*(∫z:ℝ,axisTest k s z*SelectedJoint.kernel (occ (n+2) k) z z ∂stdGaussian)):=by
  rw [G_observed n k K s,actual_gap n _ (occ_injective _ _) _ (test_meas s) (testBound_nonneg s) (test_bound s)]
  congr 1
  by_cases K0:k=0
  · simp [K0]
  · rw [if_neg K0,if_neg K0]
    unfold axisTest
    rw [actual_one n _ (occ_injective _ _) _ (test_meas _) (testBound_nonneg _) (test_bound _)]
#print axioms G_spectral
end AdS5CFT4.Localization.ClassicalRootMass
