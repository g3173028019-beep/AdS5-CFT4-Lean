import AdS5CFT4.Perturbative.GiantOpenDirichlet
import Mathlib.Data.Complex.Basic

/-! Actual reflection of the four selected scalar impurities from the
maximal determinant giant, with Y-chain vacuum, Berenstein–Vázquez
hep-th/0501078v2 Eqs.3.3,3.12,3.18. The planar projected one-loop
Hamiltonians are physical input; their distinct boundary equations
are independently solved, not imposed as desired reflection phases.
The closed-chain bulk SO6 interaction has already been formalized. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantBoundary
open Complex Matrix

def wave(x A B:ℂ)(j:ℕ):ℂ:=A*x^j+B*(x⁻¹)^j
def dispersion(x:ℂ):ℂ:=2-x-x⁻¹

theorem bulk_step(x A B:ℂ)(X:x≠0)(j:ℕ):
    2*wave x A B (j+1)-wave x A B j-wave x A B (j+2)=
      dispersion x*wave x A B (j+1):=by
  unfold wave dispersion
  rw [show j+2=j+1+1 by rfl]
  simp only [pow_succ]
  field_simp [X]
  ring

/-- X and conjugate X have physical left difference diagonal 1.
The ordinary bulk equation then forces the zero-normal-difference
ghost-cell condition, and independently fixes the reflection ratio. -/
theorem neumann_left(x A B:ℂ)(X:x≠0)(Q:x≠1):
    wave x A B 1-wave x A B 2=dispersion x*wave x A B 1 ↔ A=x⁻¹*B:=by
  have T:=bulk_step x A B X 0
  change _ ↔ _
  constructor
  · intro E
    have H:wave x A B 1=wave x A B 0:=by linear_combination T-E
    simp [wave] at H
    have J:(x-1)*(A-x⁻¹*B)=0:=by
      field_simp [X] at H ⊢
      linear_combination H
    exact sub_eq_zero.mp ((mul_eq_zero.mp J).resolve_left (sub_ne_zero.mpr Q))
  · intro E
    have H:wave x A B 1=wave x A B 0:=by simp [wave,E];field_simp [X] <;> ring
    linear_combination T-H

/-- Z impurity excludes the leftmost site. The projected bond still
contributes its diagonal 2 on the next site, so the ghost at 1 is
zero rather than a reflecting Neumann value. -/
theorem holomorphic_left(x A B:ℂ)(X:x≠0):
    2*wave x A B 2-wave x A B 3=dispersion x*wave x A B 2 ↔ A= -(x⁻¹)^2*B:=by
  have T:=bulk_step x A B X 1
  constructor
  · intro E
    have H:wave x A B 1=0:=by linear_combination E-T
    simp [wave] at H
    field_simp [X] at H ⊢
    linear_combination H
  · intro E
    have H:wave x A B 1=0:=by simp [wave,E,pow_two,mul_assoc];field_simp [X] <;> ring
    linear_combination T+H

/-- The conjugate brane letter can occupy the boundary, with an
extra diagonal boundary energy, hence its ghost at 0 vanishes. -/
theorem conjugate_left(x A B:ℂ)(X:x≠0):
    2*wave x A B 1-wave x A B 2=dispersion x*wave x A B 1 ↔ A= -B:=by
  have T:=bulk_step x A B X 0
  constructor
  · intro E
    have H:wave x A B 0=0:=by linear_combination E-T
    simpa [wave,eq_neg_iff_add_eq_zero] using H
  · intro E
    have H:wave x A B 0=0:=by simp [wave,E]
    linear_combination T+H

/-- binary tensor reference for X, Z, conjugate Z, conjugate X.
The reflection factor of each was derived from the literal endpoint
difference equation above. -/
abbrev Flavor:=Fin 2×Fin 2

def kFactor(x:ℂ)(a:Flavor):ℂ:=
  if a.1=a.2 then x⁻¹ else if a.1=0 then -(x⁻¹)^2 else -1

def kLeft(x:ℂ):Matrix Flavor Flavor ℂ:=Matrix.diagonal (kFactor x)

theorem reflection_unitary(x:ℂ)(X:x≠0)(a:Flavor):kFactor x a*kFactor x⁻¹ a=1:=by
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [kFactor,X,pow_two] <;> field_simp [X]

#print axioms neumann_left
#print axioms holomorphic_left
#print axioms conjugate_left
#print axioms reflection_unitary
end AdS5CFT4.Perturbative.GiantBoundary
