import AdS5CFT4.Localization.BetaTsTDilaton
/-! # Actual two-torus pullback of the three-angle TsT tensors
Use the two integer phase directions v₁=(1,−1,0), v₂=(0,1,−1)
at fixed sum of angles. The literal induced undeformed Gram is
[[a+b,−b],[−b,b+c]], determinant Δ=ab+bc+ca. From the derived
3×3 tensors, the rank-one metric correction vanishes on these
directions, the pulled B12=γΔ/(1+γ²Δ). This is the actual torus
geometry needed by the wrapped-D5 probe, not a stipulated area.
-/
open Matrix Real Finset
noncomputable section
namespace AdS5CFT4.Localization.BetaWrappedTorus
open BetaTsT
def tangent:Matrix (Fin 3) (Fin 2) ℝ:=!![1,0;-1,1;0,-1]
def original(a b c:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=tangentᵀ*base a b c*tangent
def induced(a b c g:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=tangentᵀ*metric a b c g*tangent
def field(a b c g:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=tangentᵀ*twoForm a b c g*tangent
def areaSq(a b c:ℝ):ℝ:=a*b+b*c+c*a
def eps:Matrix (Fin 2) (Fin 2) ℝ:=!![0,1;-1,0]

theorem original_gram(a b c:ℝ):original a b c=!![a+b,-b;-b,b+c]:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    simp [original,tangent,base,Matrix.mul_apply,Fin.sum_univ_succ] <;>ring

theorem determinant(a b c:ℝ):(original a b c).det=areaSq a b c:=by
  rw [original_gram,Matrix.det_fin_two]
  simp [areaSq];ring

theorem induced_gram(a b c g:ℝ):induced a b c g=(den a b c g)⁻¹ •original a b c:=by
  rw [original_gram]
  ext i j;fin_cases i <;>fin_cases j <;>
    simp [induced,tangent,metric,Matrix.mul_apply,Fin.sum_univ_succ] <;>ring

theorem field_pullback(a b c g:ℝ):
    field a b c g=(g*areaSq a b c/den a b c g) •eps:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    simp [field,tangent,twoForm,eps,areaSq,Matrix.mul_apply,Fin.sum_univ_succ] <;>ring

theorem metric_det(a b c g:ℝ):
    (induced a b c g).det=areaSq a b c/(den a b c g)^2:=by
  rw [induced_gram,Matrix.det_smul,determinant]
  simp only [Fintype.card_fin,div_eq_mul_inv,inv_pow]
  ring

#print axioms original_gram
#print axioms field_pullback
#print axioms metric_det
end AdS5CFT4.Localization.BetaWrappedTorus
