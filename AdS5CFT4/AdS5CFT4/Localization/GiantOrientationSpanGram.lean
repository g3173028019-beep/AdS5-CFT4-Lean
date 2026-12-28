import AdS5CFT4.Localization.GiantOrientationFeatureSpan
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
/-! Equality of Gram kernels upgrades to actual finite sums of
determinants, not merely matching the number of monomials. The
measured polynomial null space and finite feature null space agree
for every finitely supported coherent superposition. -/
noncomputable section
open Finset MvPolynomial
open scoped Classical ComplexConjugate
namespace AdS5CFT4.Localization.GiantOrientation
open AdS5CFT4.Protected WickReal.Frame
variable {N:ℕ}
lemma feature_sum_left{ι:Type*}(s:Finset ι)(F:ι→Features N)(g:Features N):
    featureInner (∑i∈s,F i) g=∑i∈s,featureInner (F i) g:=by
  unfold featureInner
  simp_rw [Finset.sum_apply,map_sum,sum_mul]
  rw [Finset.sum_comm]
lemma feature_sum_right{ι:Type*}(s:Finset ι)(f:Features N)(G:ι→Features N):
    featureInner f (∑i∈s,G i)=∑i∈s,featureInner f (G i):=by
  unfold featureInner
  simp_rw [Finset.sum_apply,mul_sum]
  rw [Finset.sum_comm]
lemma feature_scale_left(x:ℂ)(f g:Features N):
    featureInner (x • f) g=conj x*featureInner f g:=by
  unfold featureInner
  simp_rw [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,Finset.mul_sum]
lemma feature_scale_right(x:ℂ)(f g:Features N):
    featureInner f (x • g)=x*featureInner f g:=by
  unfold featureInner
  simp_rw [Pi.smul_apply,smul_eq_mul,show ∀a b:ℂ,a*(x*b)=x*(a*b) by intros;ring,Finset.mul_sum]
lemma feature_null(f:Features N):featureInner f f=0↔f=0:=by
  constructor
  · intro H
    have E:=congrArg Complex.re H
    simp_rw [featureInner,mul_comm (conj (f _) ) (f _),Complex.mul_conj,Complex.re_sum,Complex.ofReal_re,Complex.zero_re] at E
    ext d
    exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun d _↦Complex.normSq_nonneg _)).mp E d (mem_univ _))
  · intro E;subst f;simp [featureInner]
def colorLin(N:ℕ):(Mode→₀ℂ)→ₗ[ℂ]Poly3 N:=Finsupp.linearCombination ℂ (coherent N)
def featureLin(N:ℕ):(Mode→₀ℂ)→ₗ[ℂ]Features N:=Finsupp.linearCombination ℂ (feature N)
lemma color_read(N:ℕ)(f:Mode→₀ℂ):colorLin N f=∑ a∈f.support,C (f a)*coherent N a:=by
  rw [colorLin,Finsupp.linearCombination_apply]
  simp [Finsupp.sum,smul_eq_C_mul]
lemma feature_read(N:ℕ)(f:Mode→₀ℂ):featureLin N f=∑ a∈f.support,(f a) • feature N a:=by
  rfl
theorem superposition_Gram(N:ℕ)(f g:Mode→₀ℂ):
    Gaussian.inner (colorLin N f) (colorLin N g)=featureInner (featureLin N f) (featureLin N g):=by
  rw [color_read,color_read,feature_read,feature_read]
  simp_rw [Perturbative.BargmannTransport.inner_sum_left,Perturbative.BargmannTransport.inner_sum_right,
    inner_scalarL,inner_scalarR,feature_sum_left,feature_sum_right,feature_scale_left,feature_scale_right,exact_feature_Gram]
theorem equal_ker(N:ℕ):LinearMap.ker (colorLin N)=LinearMap.ker (featureLin N):=by
  ext f
  simp only [LinearMap.mem_ker]
  rw [←Gaussian.inner_self_zero_iff,superposition_Gram,feature_null]
def actualSpan(N:ℕ):Submodule ℂ (Poly3 N):=Submodule.span ℂ (Set.range (coherent N))
lemma color_range(N:ℕ):LinearMap.range (colorLin N)=actualSpan N:=Finsupp.range_linearCombination _
lemma feature_range(N:ℕ):LinearMap.range (featureLin N)=⊤:=by
  rw [featureLin,Finsupp.range_linearCombination,feature_span]
/-- Actual determinant superposition space, not just its kernel function,
is isomorphic to the degree-N symmetric feature space. -/
def occupationEquiv(N:ℕ):actualSpan N ≃ₗ[ℂ] Features N:=
  (LinearEquiv.ofEq _ _ (color_range N).symm).trans
    ((colorLin N).quotKerEquivRange.symm.trans
      ((Submodule.quotEquivOfEq _ _ (equal_ker N)).trans
        ((featureLin N).quotKerEquivRange.trans
          ((LinearEquiv.ofEq _ _ (feature_range N)).trans Submodule.topEquiv))))
theorem exact_coherent_dimension(N:ℕ):Module.finrank ℂ (actualSpan N)=(N+2).choose 2:=by
  rw [(occupationEquiv N).finrank_eq,Module.finrank_pi]
  simpa using finite_occupation_card N
#print axioms exact_coherent_dimension
#print axioms superposition_Gram
#print axioms equal_ker
end AdS5CFT4.Localization.GiantOrientation
