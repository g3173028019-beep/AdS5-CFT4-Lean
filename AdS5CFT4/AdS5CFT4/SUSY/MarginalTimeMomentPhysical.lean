import AdS5CFT4.SUSY.MarginalTimeMomentSigned
import AdS5CFT4.SUSY.MarginalQGTPhysical
import AdS5CFT4.SUSY.MarginalSpectralRead

/-! Bind the convergent time-direction moments to
the actual previously proved finite measured spectral
path derivatives. Project out the state itself; dummy
gap δ assigned to that zero coefficient never
contributes. Physical raw-source sign and S³ angular
normalization are inherited explicitly. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalTimeMoment
open Real Complex Finset MarginalSpectral MarginalQGT
open scoped ComplexConjugate
variable {I:Type*}[Fintype I][DecidableEq I]

def physicalData(a:I)(E:I→ℝ)(C D:I→I→ℂ)(δ:ℝ)(P:0<δ)
    (G:∀i≠a,δ≤|E i-E a|):Data I where
  gap i:=if i=a then δ else E i-E a
  δ:=δ
  positive:=P
  isolated i:=by by_cases H:i=a <;>simp [H,abs_of_pos P,G]
  x i:=if i=a then 0 else -cylinderTransition (C i a)
  y i:=if i=a then 0 else -cylinderTransition (D i a)
  x_ref:=Summable.of_finite
  y_ref:=Summable.of_finite

lemma physical_first_sum(a:I)(E:I→ℝ)(C:I→I→ℂ)(δ:ℝ)(P:0<δ)(G:∀i≠a,δ≤|E i-E a|):
    directedFirst (physicalData a E C C δ P G)=
      ((4*π^4*∑j∈univ.erase a,Complex.normSq (C j a)/(E j-E a)):ℝ):=by
  rw [actual_directed_first,tsum_fintype]
  have H:∀i≠a,cross (physicalData a E C C δ P G) i/
      ((physicalData a E C C δ P G).gap i:ℂ)=
      ((4*π^4:ℝ):ℂ)*((Complex.normSq (C i a)/(E i-E a):ℝ):ℂ):=by
    intro i K
    simp only [cross,physicalData,K,if_false]
    rw [actual_transition_cross]
    rw [mul_assoc,mul_comm (conj (C i a)),Complex.mul_conj]
    push_cast
    ring
  have B:cross (physicalData a E C C δ P G) a/
      ((physicalData a E C C δ P G).gap a:ℂ)=0:=by
    simp [cross,physicalData]
  rw [←sum_erase_add _ _ (mem_univ a),B,add_zero]
  push_cast
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_sub] using H i (mem_erase.mp hi).1

lemma physical_second_sum(a:I)(E:I→ℝ)(C D:I→I→ℂ)(δ:ℝ)(P:0<δ)(G:∀i≠a,δ≤|E i-E a|):
    directedSecond (physicalData a E C D δ P G)=(4*π^4:ℝ) • gapTensor a E C D:=by
  rw [actual_directed_second,tsum_fintype]
  have H:∀i≠a,cross (physicalData a E C D δ P G) i/
      ((physicalData a E C D δ P G).gap i:ℂ)^2=
      ((4*π^4:ℝ):ℂ)*(conj (C i a)*D i a/((E a-E i:ℝ):ℂ)^2):=by
    intro i K
    simp only [cross,physicalData,K,if_false]
    rw [actual_transition_cross]
    push_cast
    ring
  have B:cross (physicalData a E C D δ P G) a/
      ((physicalData a E C D δ P G).gap a:ℂ)^2=0:=by
    simp [cross,physicalData]
  rw [←sum_erase_add _ _ (mem_univ a),B,add_zero]
  unfold gapTensor
  simp only [Complex.real_smul,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  exact H i (mem_erase.mp hi).1

theorem actual_euclidean_curvature(P:SpectralPath I){a:I}{E:I→ℝ}
    (F:InitialFrame P a E)(C:I→I→ℂ)(R:∀i j,P.H1 0 i j= -cylinderTransition (C i j))
    (δ:ℝ)(D:0<δ)(G:∀i≠a,δ≤|E i-E a|):
    P.e2=P.H2 a a-2*directedFirst (physicalData a E C C δ D G):=by
  rw [physical_curvature_complex P F C R,physical_first_sum]
  have H:(∑j∈univ.erase a,Complex.normSq (C j a)/(E a-E j))=
      -(∑j∈univ.erase a,Complex.normSq (C j a)/(E j-E a)):=by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [←div_neg_eq_neg_div]
    congr 1
    ring
  rw [H]
  push_cast
  ring

theorem actual_euclidean_QGT(P Q:SpectralPath I){a:I}{E:I→ℝ}
    (F:InitialFrame P a E)(J:InitialFrame Q a E)
    (C D:I→I→ℂ)(R:∀i j,P.H1 0 i j= -cylinderTransition (C i j))
    (S:∀i j,Q.H1 0 i j= -cylinderTransition (D i j))
    (δ:ℝ)(B:0<δ)(G:∀i≠a,δ≤|E i-E a|):
    pathTensor P Q a=directedSecond (physicalData a E C D δ B G):=by
  rw [actual_marginal_QGT P Q F J C D R S,physical_second_sum]

#print axioms actual_euclidean_curvature
#print axioms actual_euclidean_QGT
end AdS5CFT4.SUSY.MarginalTimeMoment
