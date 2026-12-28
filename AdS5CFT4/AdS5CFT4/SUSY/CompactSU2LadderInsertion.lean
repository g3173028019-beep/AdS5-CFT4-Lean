import AdS5CFT4.SUSY.CompactSU2LadderMeasured
/-! Exact normalized extremal insertion of the actual centered charge
two half-BPS trace on all four selected physical rank-two towers.
The normalization is the independently measured tree Bargmann Gram;
the energies are the actual one-loop H eigenvalues, not finite-g
anomalous dimensions. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def unitInsert:Op 2:=((1/Real.sqrt 6:ℝ):ℂ) • R

def insertionCoeff(s:Fin 4)(k:ℕ):ℝ:=
  Real.sqrt (familyNormSq s (k+1))/(Real.sqrt 6*Real.sqrt (familyNormSq s k))

theorem actual_insert_ladder(s:Fin 4)(k:ℕ):
    unitInsert (unitFamily s k)=(insertionCoeff s k:ℂ) • unitFamily s (k+1):=by
  simp only [unitInsert,unitFamily,LinearMap.smul_apply,map_smul,R_family,smul_smul]
  congr 1
  unfold insertionCoeff
  norm_cast
  have h0:Real.sqrt (familyNormSq s k)≠0:=
    (Real.sqrt_pos.2 (actual_family_norm_pos s k)).ne'
  have h1:Real.sqrt (familyNormSq s (k+1))≠0:=
    (Real.sqrt_pos.2 (actual_family_norm_pos s (k+1))).ne'
  have h6:Real.sqrt 6≠0:=(Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp

theorem actual_insertion_squared(s:Fin 4)(k:ℕ):
    insertionCoeff s k^2=ladderCoeff s k/6:=by
  unfold insertionCoeff
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num: (0:ℝ)≤6),
    Real.sq_sqrt (actual_family_norm_pos s k).le,
    Real.sq_sqrt (actual_family_norm_pos s (k+1)).le,actual_family_norm_step]
  have h:familyNormSq s k≠0:=(actual_family_norm_pos s k).ne'
  field_simp

/-- Genuine measured matrix element, including the vanishing of
all other four-family radial channels. -/
theorem actual_extremal_insert(s t:Fin 4)(k l:ℕ):
    gram (unitFamily t l) (unitInsert (unitFamily s k))=
      if (t,l)=(s,k+1) then (insertionCoeff s k:ℂ) else 0:=by
  rw [actual_insert_ladder,gram_smul_right]
  split
  next h=>
    have H:=Prod.mk.inj h
    rw [H.1,H.2,actual_unit_family_norm,mul_one]
  next h=>
    rw [actual_unit_family_orthogonal (t,l) (s,k+1) h,mul_zero]

theorem actual_unit_insertion_vacuum_norm:
    gram (unitInsert scalarVac) (unitInsert scalarVac)=1:=by
  have H:unitFamily 0 0=scalarVac:=by
    have g:familyNormSq 0 0=1:=by
      simpa [familyNormSq,physicalFamily,scalarTower] using congrArg Complex.re actual_scalarVac_norm
    simp [unitFamily,g,physicalFamily,scalarTower]
  have h:insertionCoeff 0 0=1:=by
    have g:familyNormSq 0 0=1:=by
      simpa [familyNormSq,physicalFamily,scalarTower] using congrArg Complex.re actual_scalarVac_norm
    have h6:Real.sqrt 6≠0:=(Real.sqrt_pos.2 (by norm_num)).ne'
    simp [insertionCoeff,actual_radial_creation_norm,g,h6]
  rw [←H,actual_insert_ladder,h,Complex.ofReal_one,one_smul,actual_unit_family_norm]

#print axioms actual_insert_ladder
#print axioms actual_insertion_squared
#print axioms actual_extremal_insert
#print axioms actual_unit_insertion_vacuum_norm
end AdS5CFT4.SUSY.CompactMixed
