import AdS5CFT4.Perturbative.TwistorSpuriousTransverse
import AdS5CFT4.SUSY.MHVComponent
/-! # Necessary and sufficient dressed spurious-pole condition.
The scalar functions dressing six-point R-invariants in the loop ratio
are separate dynamical inputs. At an isolated spurious divisor the
actual reduced exterior residues of the two terms coincide; this
common component is nonzero on the independent odd-coordinate space.
Consequently cancellation is equivalent to equality of their two
boundary dressing values, not just a sufficient constraint. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Twistor
open Finset Matrix AdS5CFT4.SUSY AdS5CFT4.Perturbative.Dual
open scoped Matrix
abbrev Odd6:=Ward.LegVector 6
def actualOdds (i:Fin 6) (a:Fin 4):Odd6:=eta i a
def legProj (k:Fin 6):Odd6→ₗ[ℂ](Fin 4→ℂ) where
  toFun w:=fun a=>w (k,a)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def gradeRow (z:Six) (i:Fin 6):⋀[ℂ]^4 Odd6:=
  exteriorPower.ιMulti ℂ 4 (rowQ z actualOdds i)
def readLeg (k:Fin 6):(⋀[ℂ]^4 Odd6)→ₗ[ℂ]ℂ:=
  exteriorPower.alternatingMapLinearEquiv
    ((Pi.basisFun ℂ (Fin 4)).det.compLinearMap (legProj k))
theorem legProj_rowQ (z:Six) (i k:Fin 6) (a b:Fin 4):
    legProj k (rowQ z actualOdds i a) b=if b=a then gale z i k else 0:=by
  change (∑j:Fin 6,gale z i j•actualOdds j a) (k,b)=_
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,actualOdds,eta,Pi.single_apply]
  by_cases B:b=a
  · subst b
    simp [Prod.mk.injEq]
  · simp [Prod.mk.injEq,B,Ne.symm B]
theorem actual_row_component (z:Six) (i k:Fin 6):readLeg k (gradeRow z i)=(gale z i k)^4:=by
  unfold readLeg gradeRow
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,AlternatingMap.compLinearMap_apply,Module.Basis.det_apply]
  have E:(Pi.basisFun ℂ (Fin 4)).toMatrix (fun a=>legProj k (rowQ z actualOdds i a))=
    Matrix.diagonal (fun _:Fin 4=>gale z i k):=by
    ext b a
    change legProj k (rowQ z actualOdds i a) b=_
    rw [legProj_rowQ]
    simp [Matrix.diagonal_apply]
  rw [E,Matrix.det_diagonal,prod_const,card_univ,Fintype.card_fin]
theorem actual_delta_nonzero (z:Six) (i k:Fin 6) (H:gale z i k≠0):
    rowDelta z actualOdds i≠0:=by
  intro E
  have G:gradeRow z i=0:=Subtype.ext E
  have Q:=actual_row_component z i k
  rw [G,map_zero] at Q
  exact pow_ne_zero _ H Q.symm
theorem actual_reducedPole_nonzero (z:Six) (i j k:Fin 6) (H:gale z i k≠0)
    (R:∀l:Fin 6,l≠i→l≠j→gale z i l≠0):
    reducedPole z actualOdds i j≠0:=by
  unfold reducedPole
  exact smul_ne_zero (inv_ne_zero (actual_reduced_nz z i j R)) (actual_delta_nonzero z i k H)
def dressedPole (z:Six) (i j:Fin 6) (f g:ℂ):ExteriorAlgebra ℂ Odd6:=
    f•reducedPole z actualOdds i j-g•reducedPole z actualOdds j i
theorem actual_dressed_cancel_iff (z:Six) (P:(pivot z).det≠0) (i j k:Fin 6)
    (I:i≠j) (Z:gale z i j=0) (K:gale z i k≠0) (L:gale z j k≠0)
    (R:∀l:Fin 6,l≠i→l≠j→gale z i l≠0) (f g:ℂ):
    dressedPole z i j f g=0↔f=g:=by
  unfold dressedPole
  rw [actual_pole_residue_equal z P i j k I Z K L R actualOdds,←sub_smul]
  constructor
  · intro H
    exact sub_eq_zero.mp ((smul_eq_zero.mp H).resolve_right (actual_reducedPole_nonzero z i j k K R))
  · intro H
    rw [H,sub_self,zero_smul]
theorem actual_dressed_isolated02 (z:Six) (Z:gale z 0 2=0) (R:isolated02 z)
    (f g:ℂ):dressedPole z 0 2 f g=0↔f=g:=by
  have P:(pivot z).det≠0:=by rw [←gale_pivot];exact R 4 5 (by decide) (by decide) (by decide)
  exact actual_dressed_cancel_iff z P 0 2 1 (by decide) Z
    (isolated02_row0 R 1 (by decide) (by decide))
    (isolated02_row2 R 1 (by decide) (by decide)) (isolated02_row0 R) f g
/-- For the standard even/odd coefficient decomposition at this divisor,
the two dressing values are (V+Ṽ)/2 and (V′+Ṽ′)/2 (literature input).
The coefficient consistency condition is derived from actual nonzero
exterior residue, not postulated about unknown loop functions. -/
theorem actual_even_odd_condition (z:Six) (Z:gale z 0 2=0) (R:isolated02 z)
    (v v' vt vt':ℂ):
    dressedPole z 0 2 ((v+vt)/2) ((v'+vt')/2)=0↔v-v'+vt-vt'=0:=by
  rw [actual_dressed_isolated02 z Z R,div_left_inj₀ (by norm_num : (2:ℂ)≠0)]
  constructor <;> intro H
  · calc
      _=(v+vt)-(v'+vt'):=by ring
      _=0:=by rw [H,sub_self]
  · apply sub_eq_zero.mp
    calc
      _=v-v'+vt-vt':=by ring
      _=0:=H
end AdS5CFT4.Perturbative.Twistor
#print axioms AdS5CFT4.Perturbative.Twistor.actual_row_component
#print axioms AdS5CFT4.Perturbative.Twistor.actual_even_odd_condition
