import AdS5CFT4.Localization.BetaMomentDiagonal
import Mathlib.Analysis.Matrix.PosDef
/-! The positive Gram metric in the finite complex matrix moment-map
uniqueness calculation need not be diagonal in the given coordinates.
Use the actual Hermitian unitary spectral theorem and transport both
true matrix moment maps. The diagonal positive-sum argument then
proves the genuine original metric commutes with every color field. -/
open Matrix Finset Complex Unitary
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace AdS5CFT4.Localization.BetaMoment
lemma diag_inv_right{d:ℕ}(g:Fin d→ℝ)(G:∀i,0<g i):
    diagMetric g*diagInverse g=1:=by
  ext i j
  rw [diagMetric,diagInverse,Matrix.diagonal_mul_diagonal]
  by_cases E:i=j
  · subst j
    simp [Matrix.diagonal_apply,Matrix.one_apply,Complex.ofReal_inv,(G i).ne']
  · simp [Matrix.diagonal_apply,Matrix.one_apply,E]
lemma diag_inv_left{d:ℕ}(g:Fin d→ℝ)(G:∀i,0<g i):
    diagInverse g*diagMetric g=1:=by
  ext i j
  rw [diagInverse,diagMetric,Matrix.diagonal_mul_diagonal]
  by_cases E:i=j
  · subst j
    simp [Matrix.diagonal_apply,Matrix.one_apply,Complex.ofReal_inv,(G i).ne']
  · simp [Matrix.diagonal_apply,Matrix.one_apply,E]
lemma conj_normal{d m:ℕ}(C:MatC d ≃⋆ₐ[ℂ] MatC d)(A:Fin m→MatC d):
    C (normalMoment A)=normalMoment (fun r↦C (A r)):=by
  simp only [normalMoment,map_sum,map_sub,map_mul,←Matrix.star_eq_conjTranspose,map_star]
lemma conj_metric{d m:ℕ}(C:MatC d ≃⋆ₐ[ℂ] MatC d)(G GI:MatC d)(A:Fin m→MatC d):
    C (metricMoment G GI A)=metricMoment (C G) (C GI) (fun r↦C (A r)):=by
  simp only [metricMoment,adjMetric,map_sum,map_sub,map_mul,←Matrix.star_eq_conjTranspose,map_star]
theorem actual_metric_commutes{d m:ℕ}(G GI:MatC d)(P:G.PosDef)(L:GI*G=1)
    (A:Fin m→MatC d)(D0:normalMoment A=0)(D1:metricMoment G GI A=0)(r:Fin m):
    Commute G (A r):=by
  let C:MatC d ≃⋆ₐ[ℂ] MatC d:=conjStarAlgAut ℂ _ (star P.1.eigenvectorUnitary)
  let g:Fin d→ℝ:=P.1.eigenvalues
  have g0:∀i,0<g i:=P.eigenvalues_pos
  have CG:C G=diagMetric g:=P.1.conjStarAlgAut_star_eigenvectorUnitary
  have LL:C GI*C G=1:=by rw [←map_mul,L,map_one]
  rw [CG] at LL
  have CI:C GI=diagInverse g:=by
    calc
      _=C GI*(diagMetric g*diagInverse g):=by rw [diag_inv_right g g0,mul_one]
      _=_:=by rw [←Matrix.mul_assoc,LL,one_mul]
  have D0':normalMoment (fun r↦C (A r))=0:=by rw [←conj_normal C A,D0,map_zero]
  have D1':metricMoment (diagMetric g) (diagInverse g) (fun r↦C (A r))=0:=by
    rw [←CG,←CI,←conj_metric C G GI A,D1,map_zero]
  have H:=actual_diag_commutes g g0 (fun r↦C (A r)) D0' D1' r
  change G*A r=A r*G
  apply C.injective
  simp only [map_mul]
  change C G*C (A r)=C (A r)*C G
  rw [CG]
  exact H.eq
#print axioms actual_metric_commutes
end AdS5CFT4.Localization.BetaMoment
