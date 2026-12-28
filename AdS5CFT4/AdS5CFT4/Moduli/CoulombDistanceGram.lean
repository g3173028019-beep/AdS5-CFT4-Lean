import AdS5CFT4.Moduli.CoulombDecayMass
import Mathlib.Analysis.InnerProductSpace.GramMatrix
/-! The physical labelled W-mass matrix recovers the complete
Euclidean affine Gram matrix of the six commuting scalar positions.
No assignment or unlabelled inverse-spectrum claim is used. -/
noncomputable section
namespace AdS5CFT4.Moduli.DistanceGeometry
open AdS5CFT4.Moduli.StaticForce
open scoped InnerProductSpace
variable {N:ℕ}

def centered(x:Positions N)(o a:Fin N):D3Transverse:=point x a-point x o

def massGram(g:ℝ)(x:Positions N)(o:Fin N):Matrix (Fin N) (Fin N) ℝ:=
  fun a b=>(physicalMass g x o a^2+physicalMass g x o b^2-physicalMass g x a b^2)/(2*g^2)

theorem actual_mass_gram {g:ℝ}(gp:0<g)(x:Positions N)(o a b:Fin N):
    massGram g x o a b=⟪centered x o a,centered x o b⟫_ℝ:=by
  unfold massGram
  simp only [norm_point_mass gp,mul_pow]
  have E:point x b-point x a=centered x o b-centered x o a:=by unfold centered;abel
  rw [E,norm_sub_sq_real (centered x o b) (centered x o a),real_inner_comm (centered x o a) (centered x o b)]
  change (g^2*‖centered x o a‖^2+g^2*‖centered x o b‖^2-
      g^2*(‖centered x o b‖^2-2*⟪centered x o a,centered x o b⟫_ℝ+‖centered x o a‖^2))/(2*g^2)=_
  field_simp [gp.ne']
  <;> ring

theorem actual_gram_matrix {g:ℝ}(gp:0<g)(x:Positions N)(o:Fin N):
    massGram g x o=Matrix.gram ℝ (centered x o):=by
  ext a b
  exact actual_mass_gram gp x o a b

theorem grams_equal {g:ℝ}(gp:0<g)(x y:Positions N)(o:Fin N)
    (h:∀ a b,physicalMass g x a b=physicalMass g y a b):
    ∀ a b,⟪centered x o a,centered x o b⟫_ℝ=⟪centered y o a,centered y o b⟫_ℝ:=by
  intro a b
  rw [←actual_mass_gram gp,←actual_mass_gram gp]
  unfold massGram
  rw [h o a,h o b,h a b]

theorem physical_massGram_psd {g:ℝ}(gp:0<g)(x:Positions N)(o:Fin N):
    (massGram g x o).PosSemidef:=by
  rw [actual_gram_matrix gp]
  exact Matrix.posSemidef_gram _ _

theorem detected_independent {g:ℝ}(gp:0<g)(x:Positions N)(o:Fin N)
    {k:ℕ}(a:Fin k→Fin N)
    (h:((massGram g x o).submatrix a a).det≠0):
    LinearIndependent ℝ (centered x o ∘ a):=by
  rw [actual_gram_matrix gp,Matrix.submatrix_gram] at h
  exact Matrix.linearIndependent_of_det_gram_ne_zero h

theorem detected_dimension_bound {g:ℝ}(gp:0<g)(x:Positions N)(o:Fin N)
    {k:ℕ}(a:Fin k→Fin N)
    (h:((massGram g x o).submatrix a a).det≠0):k≤6:=by
  simpa using (detected_independent gp x o a h).fintype_card_le_finrank

#print axioms actual_mass_gram
#print axioms grams_equal
#print axioms physical_massGram_psd
#print axioms detected_dimension_bound
end AdS5CFT4.Moduli.DistanceGeometry
