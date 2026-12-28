import AdS5CFT4.Moduli.CoulombYukawaFrame
/-! Actual permutation definition of the trace of the fifth
exterior power of the mass-map Maurer form. Its full 120 terms
evaluate using anticommutation and genuine symmetric-group signs. -/
noncomputable section
namespace AdS5CFT4.Moduli.YukawaWinding
open SUSY.Scalar Matrix Equiv
open scoped Matrix InnerProductSpace BigOperators

def tracedFiveForm(n:E6)(v:Fin 5→E6):ℂ:=
  ∑σ:Perm (Fin 5),signInt σ • (prodFive (fun i=>leftMaurer n (v (σ i)))).trace

theorem actual_alternating_term(g:E6≃ₗᵢ[ℝ]E6)(hg:orientationDet g=1)(σ:Perm (Fin 5)):
    signInt σ • (prodFive (fun i=>leftMaurer (transformedNormal g) (transformedTangent g (σ i)))).trace=
      -4*Complex.I:=by
  have H:=actual_left_right_trace (transformedNormal g) (transformedTangent g ∘ σ)
  simp only [Function.comp_apply] at H
  rw [H]
  let A:Fin 5→FourByFour:=fun i=>rightMaurer (transformedNormal g) (transformedTangent g i)
  have h:PairAnti A:=actual_frame_anticommute g
  change signInt σ • (prodFive (A∘σ)).trace=_
  rw [actual_product_perm A h σ]
  rcases Int.units_eq_one_or (Perm.sign σ) with hp|hm
  · have E:signInt σ=1:=by simp [signInt,hp]
    simp only [E,one_zsmul]
    exact actual_oriented_frame_trace g hg
  · have E:signInt σ= -1:=by simp [signInt,hm]
    simp only [E,neg_one_zsmul,Matrix.trace_neg,neg_neg]
    exact actual_oriented_frame_trace g hg

theorem actual_five_form_frame(g:E6≃ₗᵢ[ℝ]E6)(hg:orientationDet g=1):
    tracedFiveForm (transformedNormal g) (transformedTangent g)= -(Nat.factorial 5:ℂ)*4*Complex.I:=by
  unfold tracedFiveForm
  simp_rw [actual_alternating_term g hg]
  simp [Fintype.card_perm,Fintype.card_fin]
  ring

#print axioms actual_alternating_term
#print axioms actual_five_form_frame
end AdS5CFT4.Moduli.YukawaWinding
