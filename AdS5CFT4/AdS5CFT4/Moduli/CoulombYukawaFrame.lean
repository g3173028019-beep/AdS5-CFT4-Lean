import AdS5CFT4.Moduli.CoulombYukawaSphereTrace
/-! Every oriented orthonormal frame obtained by a genuine SO6
rotation of the ordered real/imaginary scalar axes has the same
actual five-Maurer trace. SU4 covariance is a previously proved
group-level theorem, not a newly assumed rotational invariance. -/
noncomputable section
namespace AdS5CFT4.Moduli.YukawaWinding
open SUSY.Scalar Matrix
open scoped Matrix InnerProductSpace

def refFrame(i:Fin 6):E6:=coords.symm (![realAxis 0,imagAxis 0,realAxis 1,imagAxis 1,realAxis 2,imagAxis 2] i)

theorem actual_ref_gram(i j:Fin 6):
    inner ℝ (refFrame i) (refFrame j)=if i=j then 1 else 0:=by
  rw [real_inner_metric]
  unfold refFrame
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  fin_cases i <;>fin_cases j <;>
    norm_num [metric,realAxis,imagAxis,Fin.sum_univ_three,Pi.single_apply,Complex.star_def]

def transformedNormal(g:E6≃ₗᵢ[ℝ]E6):E6:=g (refFrame 0)
def transformedTangent(g:E6≃ₗᵢ[ℝ]E6)(i:Fin 5):E6:=g (refFrame i.succ)

theorem transformed_unit(g:E6≃ₗᵢ[ℝ]E6):‖transformedNormal g‖=1:=by
  unfold transformedNormal
  rw [LinearIsometryEquiv.norm_map]
  exact reference_unit

theorem transformed_tangent(g:E6≃ₗᵢ[ℝ]E6)(i:Fin 5):
    inner ℝ (transformedNormal g) (transformedTangent g i)=0:=by
  unfold transformedNormal transformedTangent
  rw [LinearIsometryEquiv.inner_map_map,actual_ref_gram]
  exact if_neg (Fin.succ_ne_zero i).symm

theorem transformed_tangent_gram(g:E6≃ₗᵢ[ℝ]E6)(i j:Fin 5):
    inner ℝ (transformedTangent g i) (transformedTangent g j)=if i=j then 1 else 0:=by
  unfold transformedTangent
  rw [LinearIsometryEquiv.inner_map_map,actual_ref_gram]
  simp

theorem actual_frame_anticommute(g:E6≃ₗᵢ[ℝ]E6)(i j:Fin 5)(h:i≠j):
    rightMaurer (transformedNormal g) (transformedTangent g i)*
      rightMaurer (transformedNormal g) (transformedTangent g j)=
      -(rightMaurer (transformedNormal g) (transformedTangent g j)*
        rightMaurer (transformedNormal g) (transformedTangent g i)):=by
  apply right_anticommute (transformed_unit g) (transformed_tangent g i) (transformed_tangent g j)
  rw [transformed_tangent_gram,if_neg h]

theorem actual_oriented_frame_trace(g:E6≃ₗᵢ[ℝ]E6)(hg:orientationDet g=1):
    (prodFive (fun i=>rightMaurer (transformedNormal g) (transformedTangent g i))).trace=
    -4*Complex.I:=by
  rw [actual_ordered_right_trace (transformed_unit g) (transformedTangent g) (transformed_tangent g)]
  obtain ⟨U,hU⟩:=covers_special_orthogonal g hg
  rw [←hU]
  simp only [transformedNormal,transformedTangent,spinIsometry_apply,refFrame,LinearEquiv.apply_symm_apply]
  change -chiralTrace (rotateSix U (realAxis 0)) (rotateSix U (imagAxis 0))
    (rotateSix U (realAxis 1)) (rotateSix U (imagAxis 1))
    (rotateSix U (realAxis 2)) (rotateSix U (imagAxis 2))=_
  rw [chiralTrace_invariant,chiralTrace_frame]
  ring

#print axioms actual_ref_gram
#print axioms actual_frame_anticommute
#print axioms actual_oriented_frame_trace
end AdS5CFT4.Moduli.YukawaWinding
