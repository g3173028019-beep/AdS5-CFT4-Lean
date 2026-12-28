import AdS5CFT4.Localization.SchurFlavorPochhammer
import AdS5CFT4.Localization.SchurFlavorResidue
/-! # Exact connection to the original matched Pochhammer contour
The paired complex q-Pochhammer truncations of source Eq.(2.2)
are the actual nonnegative normalized integrands. Their limits give
the normalized density used in the scalar-pole proof. We take the
physical localization formula as input; no elliptic-Cauchy identity
or formal power-series residue is needed.
-/
noncomputable section
open Real MeasureTheory Filter Finset Complex
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.SchurFlavor
open SchurGas
def rootFirst(z:ℝ)(w:ℂ):ℂ:=(1-w)/(1-(z:ℂ)*w)
theorem first_pair(z:ℝ)(w:ℂ):
    rootFirst z w*rootFirst z (conj w)=(rootRatio z w:ℂ):=by
  have E:rootFirst z (conj w)=conj (rootFirst z w):=by unfold rootFirst;simp
  rw [E,Complex.mul_conj,←Complex.sq_norm]
  unfold rootFirst rootRatio
  rw [norm_div,div_pow]
def normalizedPartial{N:ℕ}(q z:ℝ)(D:ℕ)(x:Fin N→ℝ):ℂ:=
    (matchedPartial q z 1 D)^N*
      ∏e∈pairs N,(rootFirst z (rootAngle x e.1 e.2)*rootFirst z (conj (rootAngle x e.1 e.2)))*
        (matchedPartial q z (rootAngle x e.1 e.2) D*matchedPartial q z (conj (rootAngle x e.1 e.2)) D)
set_option maxHeartbeats 400000 in
theorem normalized_original_limit{N:ℕ}{q z:ℝ}(Q:0<q)(Z:q<z)(Z1:z<1)(x:Fin N→ℝ):
    Tendsto (fun D:ℕ↦normalizedPartial q z D x) atTop (𝓝 (normalizedIntegrand q z x:ℂ)):=by
  have A:=(diagonal_tail_limit Q Z Z1).pow N
  have B:=tendsto_finsetProd (pairs N) (fun e _↦
      (paired_tail_limit Q Z Z1 (root_unit x e.1 e.2)).const_mul
        (rootFirst z (rootAngle x e.1 e.2)*rootFirst z (conj (rootAngle x e.1 e.2))))
  have H:=A.mul B
  have E:((Real.exp (regularLog q z 1):ℂ)^N)*
    (∏e∈pairs N,(rootFirst z (rootAngle x e.1 e.2)*rootFirst z (conj (rootAngle x e.1 e.2)))*
      (Real.exp (2*regularLog q z (rootAngle x e.1 e.2)):ℂ))=
      (normalizedIntegrand q z x:ℂ):=by
    simp_rw [first_pair]
    unfold normalizedIntegrand logWeight
    rw [Real.exp_add,Real.exp_natCast_mul,Real.exp_sum,Complex.ofReal_mul,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_prod,Complex.ofReal_prod,prod_mul_distrib]
    ac_rfl
  rw [E] at H
  exact H
#print axioms first_pair
#print axioms normalized_original_limit
end AdS5CFT4.Localization.SchurFlavor
