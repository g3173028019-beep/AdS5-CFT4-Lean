import AdS5CFT4.Localization.JointHermiteProductLimit
import AdS5CFT4.Localization.PlanarGapSemicircle
/-! # All measured Wigner gap moments converge to the true two-semicircle law
The finite-rank gap is taken in the original Hermite joint pair
measure. The limiting convolution has independent semicircles,
with the finite-rank exchange contribution controlled previously.
-/
noncomputable section
open Real MeasureTheory Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.JointHermite
def scaledGap(N:ℕ)(p:ℝ×ℝ):ℝ:=scale N*(p.1-p.2)
def gapAverage(N:ℕ)(g:ℝ→ℝ):ℝ:=
  (∫p:ℝ×ℝ,g (scaledGap N p)*pairKernel N p.1 p.2 ∂plane)/(N:ℝ)^2
def binomial(d i:ℕ):ℝ:=(-1)^(i+d)*(d.choose i:ℝ)
theorem gap_power_binomial(u:ℝ)(p:ℝ×ℝ)(d:ℕ):
    (u*(p.1-p.2))^d=∑i∈range (d+1),binomial d i*((u*p.1)^i*(u*p.2)^(d-i)):=by
  rw [mul_sub,sub_pow]
  apply sum_congr rfl
  intro i _
  unfold binomial
  ring
theorem gap_power_admissible(N d:ℕ):
    jointAdmissible N (fun p↦(scaledGap N p)^d):=by
  intro a b c e
  have I(i:ℕ):Integrable (fun p:ℝ×ℝ↦((scale N*p.1)^i*(scale N*p.2)^(d-i))*
      orbitalPair a b p.1*orbitalPair c e p.2) plane:=monomial_admissible N i (d-i) (scale N) (scale N) a b c e
  have H:=integrable_finsetSum (range (d+1)) (fun i _↦(I i).const_mul (binomial d i))
  apply H.congr
  exact Filter.Eventually.of_forall (fun p↦by
    change (∑i∈range (d+1),binomial d i*(((scale N*p.1)^i*(scale N*p.2)^(d-i))*orbitalPair a b p.1*orbitalPair c e p.2))=(scale N*(p.1-p.2))^d*orbitalPair a b p.1*orbitalPair c e p.2
    rw [gap_power_binomial,sum_mul,sum_mul]
    apply sum_congr rfl
    intro i _
    ring)
theorem gap_power_L1(N d:ℕ):
    Integrable (fun p:ℝ×ℝ↦(scaledGap N p)^d*pairKernel N p.1 p.2) plane:=
  joint_product_integrable N (fun p↦(scaledGap N p)^d) (gap_power_admissible N d)

theorem gap_power_eq(N d:ℕ):
    gapAverage N (fun z↦z^d)=∑i∈range (d+1),binomial d i*productMoment N i (d-i):=by
  have I(i:ℕ):Integrable (fun p:ℝ×ℝ↦((scale N*p.1)^i*(scale N*p.2)^(d-i))*pairKernel N p.1 p.2) plane:=
    joint_product_integrable N _ (monomial_admissible N i (d-i) (scale N) (scale N))
  have E(p:ℝ×ℝ):(scaledGap N p)^d*pairKernel N p.1 p.2=
      ∑i∈range (d+1),binomial d i*(((scale N*p.1)^i*(scale N*p.2)^(d-i))*pairKernel N p.1 p.2):=by
    unfold scaledGap
    rw [gap_power_binomial,sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  change (∫p,(scaledGap N p)^d*pairKernel N p.1 p.2 ∂plane)/(N:ℝ)^2=_
  rw [show (fun p:ℝ×ℝ↦(scaledGap N p)^d*pairKernel N p.1 p.2)=_ from funext E]
  rw [integral_finsetSum _ (fun i _↦(I i).const_mul (binomial d i)),sum_div]
  simp_rw [integral_const_mul,productMoment]
  apply sum_congr rfl
  intro i _
  ring

theorem planar_gap_power_eq(d:ℕ):
    PlanarGap.average (fun z↦z^d)=∑i∈range (d+1),binomial d i*
      (semicircle (fun z↦z^i)*semicircle (fun z↦z^(d-i))):=by
  have E(p:ℝ×ℝ):(p.1-p.2)^d=∑i∈range (d+1),binomial d i*(p.1^i*p.2^(d-i)):=by
    simpa using gap_power_binomial 1 p d
  change (∫p:ℝ×ℝ,(p.1-p.2)^d ∂PlanarGap.plane)=_
  simp_rw [E]
  rw [integral_finsetSum _ (fun i _↦((PlanarGap.sphere_power_int i).mul_prod (PlanarGap.sphere_power_int (d-i))).const_mul _)]
  apply sum_congr rfl
  intro i _
  change (∫p:ℝ×ℝ,binomial d i*(p.1^i*p.2^(d-i)) ∂PlanarGap.plane)=_
  rw [integral_const_mul,integral_prod_mul (μ:=PlanarGap.sphereMeasure) (ν:=PlanarGap.sphereMeasure)
    (fun x:ℝ↦x^i) (fun y:ℝ↦y^(d-i)),PlanarGap.sphere_integral,PlanarGap.sphere_integral]

theorem gap_power_limit(d:ℕ):
    Tendsto (fun n:ℕ↦gapAverage (n+2) (fun z↦z^d)) atTop (𝓝 (PlanarGap.average (fun z↦z^d))) :=by
  simp_rw [gap_power_eq,planar_gap_power_eq]
  exact tendsto_finsetSum _ (fun i _↦(product_moment_limit i (d-i)).const_mul (binomial d i))
#print axioms gap_power_admissible
#print axioms gap_power_limit
end AdS5CFT4.Localization.JointHermite
