import AdS5CFT4.Localization.SpectralMoments
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
/-! # Actual independent Gaussian Cartan linear coordinates
The unweighted product Gaussian underneath the physical squared
Vandermonde measure is jointly Gaussian. Its actual arbitrary
real linear combinations have centered laws with covariance
the coefficient inner product; orthogonal combinations therefore
are independent in the literal probability measure. This is
not an independence assertion after Vandermonde weighting.
-/
noncomputable section
open Real ProbabilityTheory MeasureTheory Finset
open scoped ProbabilityTheory NNReal
namespace AdS5CFT4.Localization.DGWGapGaussian

def coordinate {n:ℕ}(i:Fin n)(x:cartan n):ℝ:=x i
theorem coordinate_law {n:ℕ}(i:Fin n):HasLaw (coordinate i) stdGaussian (gaussianCartan n):=
  (measurePreserving_eval (fun _:Fin n↦stdGaussian) i).hasLaw
theorem coordinate_gaussian {n:ℕ}(i:Fin n):HasGaussianLaw (coordinate i) (gaussianCartan n):=
  (coordinate_law i).hasGaussianLaw
theorem coordinates_independent(n:ℕ):iIndepFun (fun i:Fin n↦coordinate i) (gaussianCartan n):=
  iIndepFun_pi (X:=fun _:Fin n↦(id:ℝ→ℝ)) (fun _↦aemeasurable_id)
theorem cartan_gaussian(n:ℕ):HasGaussianLaw (id:cartan n→cartan n) (gaussianCartan n):=
  (coordinates_independent n).hasGaussianLaw (fun i↦coordinate_gaussian i)
theorem coordinate_mean{n:ℕ}(i:Fin n):∫x,coordinate i x ∂gaussianCartan n=0:=by
  rw [(coordinate_law i).integral_eq]
  exact integral_id_gaussianReal
theorem coordinate_cov{n:ℕ}(i j:Fin n):
    cov[coordinate i,coordinate j;gaussianCartan n]=(if i=j then 1 else 0):=by
  by_cases H:i=j
  · subst j
    rw [covariance_self (coordinate_law i).aemeasurable,(coordinate_law i).variance_eq]
    simp [variance_id_gaussianReal]
  · rw [if_neg H]
    exact ((coordinates_independent n).indepFun H).covariance_eq_zero
      (coordinate_gaussian i).memLp_two (coordinate_gaussian j).memLp_two

def linCLM {n:ℕ}(a:Fin n→ℝ):cartan n→L[ℝ]ℝ:=
  ∑i,a i • ContinuousLinearMap.proj i
def lin {n:ℕ}(a:Fin n→ℝ)(x:cartan n):ℝ:=∑i,a i*x i
theorem lin_apply{n:ℕ}(a:Fin n→ℝ)(x:cartan n):linCLM a x=lin a x:=by
  simp [linCLM,lin]
theorem lin_gaussian{n:ℕ}(a:Fin n→ℝ):HasGaussianLaw (lin a) (gaussianCartan n):=by
  simpa only [id_eq,lin_apply] using (cartan_gaussian n).map_fun (linCLM a)
theorem lin_joint{n:ℕ}(a b:Fin n→ℝ):HasGaussianLaw (fun x↦(lin a x,lin b x)) (gaussianCartan n):=by
  simpa only [id_eq,ContinuousLinearMap.prod_apply,lin_apply] using
    (cartan_gaussian n).map_fun ((linCLM a).prod (linCLM b))
theorem lin_mean {n:ℕ}(a:Fin n→ℝ):∫x,lin a x ∂gaussianCartan n=0:=by
  change (∫x,∑i,a i*coordinate i x ∂gaussianCartan n)=0
  rw [integral_finsetSum _ (fun i _↦(coordinate_gaussian i).integrable.const_mul (a i))]
  simp only [integral_const_mul,coordinate_mean,mul_zero,sum_const_zero]
theorem lin_cov{n:ℕ}(a b:Fin n→ℝ):
    cov[lin a,lin b;gaussianCartan n]=∑i,a i*b i:=by
  change cov[(fun x↦∑i,a i*coordinate i x),(fun x↦∑j,b j*coordinate j x);gaussianCartan n]=_
  rw [covariance_fun_sum_fun_sum (fun i↦(coordinate_gaussian i).memLp_two.const_mul _) 
    (fun i↦(coordinate_gaussian i).memLp_two.const_mul _)]
  simp_rw [covariance_const_mul_left,covariance_const_mul_right,coordinate_cov]
  simp
theorem lin_map{n:ℕ}(a:Fin n→ℝ):
    (gaussianCartan n).map (lin a)=gaussianReal 0 ⟨∑i,a i^2,by positivity⟩:=by
  rw [(lin_gaussian a).map_eq_gaussianReal,lin_mean]
  have J:=lin_cov a a
  rw [covariance_self (lin_gaussian a).aemeasurable] at J
  congr 1
  apply NNReal.eq
  change (Var[lin a;gaussianCartan n].toNNReal:ℝ)=∑i,a i^2
  rw [J,Real.coe_toNNReal']
  have N:0≤∑i:Fin n,a i*a i:=sum_nonneg fun i _↦mul_self_nonneg _
  rw [max_eq_left N]
  simp [pow_two]
theorem lin_pair_map{n:ℕ}(a b:Fin n→ℝ)(H:∑i,a i*b i=0):
    (gaussianCartan n).map (fun x↦(lin a x,lin b x))=
      (gaussianReal 0 ⟨∑i,a i^2,by positivity⟩).prod (gaussianReal 0 ⟨∑i,b i^2,by positivity⟩):=by
  have I:IndepFun (lin a) (lin b) (gaussianCartan n):=(lin_joint a b).indepFun_of_covariance_eq_zero ((lin_cov a b).trans H)
  rw [I.map_prod_eq_prod_map_map (lin_gaussian a).aemeasurable (lin_gaussian b).aemeasurable,lin_map,lin_map]
#print axioms cartan_gaussian
#print axioms lin_cov
#print axioms lin_pair_map
end AdS5CFT4.Localization.DGWGapGaussian
