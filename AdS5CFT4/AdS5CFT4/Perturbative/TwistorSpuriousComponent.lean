import AdS5CFT4.Perturbative.TwistorSpuriousPole
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! # Regularity of actual scalar components after clearing the spurious pole.
A component readout is any linear functional on the actual exterior
algebra. Expand the true degree-four wedge multilinearly into finite
scalar products with fixed component coefficients. Hence complex
differentiability of each physical twistor entry suffices for
differentiability of the cleared component: no topological algebra
structure or commuting replacement for odd variables is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Twistor
open Matrix Finset
open scoped Topology
theorem actual_extended_diff (z:ℂ→Six) (t:ℂ)
    (H:∀i r,DifferentiableAt ℂ (fun w=>z w i r) t) (i j r k:Fin 6):
    DifferentiableAt ℂ (fun w=>extended (z w) i j r k) t:=by
  fin_cases r
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact H _ 0
  · exact H _ 1
  · exact H _ 2
  · exact H _ 3
theorem actual_gale_diff (z:ℂ→Six) (t:ℂ)
    (H:∀i r,DifferentiableAt ℂ (fun w=>z w i r) t) (i j:Fin 6):
    DifferentiableAt ℂ (fun w=>gale (z w) i j) t:=by
  unfold gale
  simp only [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_finsetProd
  intro k _
  exact actual_extended_diff z t H i j (σ k) k
theorem actual_reducedDenom_diff (z:ℂ→Six) (t:ℂ)
    (H:∀i r,DifferentiableAt ℂ (fun w=>z w i r) t) (i j:Fin 6):
    DifferentiableAt ℂ (fun w=>reducedDenom (z w) i j) t:=by
  unfold reducedDenom
  exact DifferentiableAt.fun_finsetProd fun k _=>actual_gale_diff z t H i k
theorem actual_rowDenom_diff (z:ℂ→Six) (t:ℂ)
    (H:∀i r,DifferentiableAt ℂ (fun w=>z w i r) t) (i:Fin 6):
    DifferentiableAt ℂ (fun w=>rowDenom (z w) i) t:=by
  unfold rowDenom
  exact DifferentiableAt.fun_finsetProd fun k _=>actual_gale_diff z t H i k
section Odd
variable {V:Type*}[AddCommGroup V][Module ℂ V]
abbrev Reader (V:Type*) [AddCommGroup V][Module ℂ V]:=ExteriorAlgebra ℂ V→ₗ[ℂ] ℂ
def deltaComponent (z:Six) (χ:Fin 6→Fin 4→V) (r:Reader V) (i:Fin 6):ℂ:=r (rowDelta z χ i)
theorem actual_component_expand (z:Six) (χ:Fin 6→Fin 4→V) (r:Reader V) (i:Fin 6):
    deltaComponent z χ r i=∑f:Fin 4→Fin 6,
      (∏a:Fin 4,gale z i (f a))*r (ExteriorAlgebra.ιMulti ℂ 4 (fun a=>χ (f a) a)):=by
  unfold deltaComponent rowDelta rowQ
  change r ((ExteriorAlgebra.ιMulti ℂ 4 (M:=V)).toMultilinearMap
    (fun a=>∑j:Fin 6,gale z i j•χ j a))=_
  rw [MultilinearMap.map_sum,map_sum]
  apply sum_congr rfl
  intro f _
  change r (ExteriorAlgebra.ιMulti ℂ 4 (fun a=>gale z i (f a)•χ (f a) a))=_
  rw [(ExteriorAlgebra.ιMulti ℂ 4 (M:=V)).map_smul_univ,map_smul,smul_eq_mul]
theorem actual_component_diff (z:ℂ→Six) (t:ℂ)
    (H:∀i a,DifferentiableAt ℂ (fun w=>z w i a) t)
    (χ:Fin 6→Fin 4→V) (r:Reader V) (i:Fin 6):
    DifferentiableAt ℂ (fun w=>deltaComponent (z w) χ r i) t:=by
  simp only [actual_component_expand]
  apply DifferentiableAt.fun_sum
  intro f _
  exact (DifferentiableAt.fun_finsetProd fun a _=>actual_gale_diff z t H i (f a)).mul_const _
theorem actual_reducedComponent_diff (z:ℂ→Six) (t:ℂ)
    (H:∀i a,DifferentiableAt ℂ (fun w=>z w i a) t)
    (χ:Fin 6→Fin 4→V) (r:Reader V) (i j:Fin 6) (R:reducedDenom (z t) i j≠0):
    DifferentiableAt ℂ (fun w=>r (reducedPole (z w) χ i j)) t:=by
  have E:(fun w=>r (reducedPole (z w) χ i j))=
      fun w=>deltaComponent (z w) χ r i/reducedDenom (z w) i j:=by
    funext w
    unfold reducedPole deltaComponent
    rw [map_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [E]
  exact (actual_component_diff z t H χ r i).div (actual_reducedDenom_diff z t H i j) R
theorem actual_rowComponent_diff (z:ℂ→Six) (t:ℂ)
    (H:∀i a,DifferentiableAt ℂ (fun w=>z w i a) t)
    (χ:Fin 6→Fin 4→V) (r:Reader V) (i:Fin 6) (R:rowDenom (z t) i≠0):
    DifferentiableAt ℂ (fun w=>r (rowBracket (z w) χ i)) t:=by
  have E:(fun w=>r (rowBracket (z w) χ i))=
      fun w=>deltaComponent (z w) χ r i/rowDenom (z w) i:=by
    funext w
    unfold rowBracket deltaComponent rowDelta
    rw [map_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [E]
  exact (actual_component_diff z t H χ r i).div (actual_rowDenom_diff z t H i) R
theorem actual_clearedComponent_diff (z:ℂ→Six) (t:ℂ)
    (H:∀i a,DifferentiableAt ℂ (fun w=>z w i a) t) (χ:Fin 6→Fin 4→V) (r:Reader V)
    (R₀:reducedDenom (z t) 0 2≠0) (R₂:reducedDenom (z t) 2 0≠0)
    (R₄:rowDenom (z t) 4≠0):
    DifferentiableAt ℂ (fun w=>r (treePole02Cleared (z w) χ)) t:=by
  unfold treePole02Cleared
  simp only [map_add,map_sub,map_smul,smul_eq_mul]
  exact ((actual_reducedComponent_diff z t H χ r 0 2 R₀).sub
    (actual_reducedComponent_diff z t H χ r 2 0 R₂)).add
      ((actual_gale_diff z t H 0 2).mul (actual_rowComponent_diff z t H χ r 4 R₄))
end Odd
end AdS5CFT4.Perturbative.Twistor
#print axioms AdS5CFT4.Perturbative.Twistor.actual_clearedComponent_diff
