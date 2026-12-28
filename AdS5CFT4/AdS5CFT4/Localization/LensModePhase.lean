import AdS5CFT4.Localization.LensModeSum
import AdS5CFT4.Localization.LensAdjointBasis
import AdS5CFT4.Localization.CircleWilsonHolonomy
/-! # Actual lens angular phases and almost-commuting mode character
Use the earlier exact compact phase periodicity theorem, not an
assumed residue projection. Both scalar and conjugate fermion have
the same residue for the selected self-inverse spatial holonomies.
-/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.LensHolonomy
open CircleWilsonHolonomy
def lensPhase(r:ℕ)(k:ℤ):ℂ:=phase (shift (r:ℝ) k)
theorem exact_phase{r:ℕ}(R:0<r)(k m:ℤ):
    lensPhase r k=lensPhase r m↔m ≡ k [ZMOD (r:ℤ)]:=by
  unfold lensPhase shift
  rw [phase_equal,Int.modEq_iff_add_fac]
  have A:(r:ℝ)≠0:=by exact_mod_cast R.ne'
  constructor
  · rintro ⟨n,H⟩
    refine ⟨n,?_⟩
    field_simp [A] at H
    exact_mod_cast H
  · rintro ⟨n,H⟩
    refine ⟨n,?_⟩
    have E:(k:ℝ)=(m:ℝ)+(r:ℝ)*(n:ℝ):=by exact_mod_cast H
    rw [E]
    field_simp [A] <;>ring
theorem actual_mode_phase{r:ℕ}(R:0<r)(m a b:ℕ):
    lensPhase r ((a:ℤ)-b)=lensPhase r m↔(m:ℤ)≡(a:ℤ)-b [ZMOD (r:ℤ)]:=
  exact_phase R _ _
theorem opposite_half_phase{m:ℕ}(M:0 < m):lensPhase (2*m) m= -1:=by
  have J:shift (2*m:ℕ) (m:ℤ)=Real.pi:=by
    unfold shift
    push_cast
    field_simp [show (m:ℝ)≠0 by exact_mod_cast M.ne'] <;>ring
  rw [lensPhase,J,phase,mul_comm]
  exact Complex.exp_pi_mul_I
theorem neutral_phase(r:ℕ):lensPhase r 0=1:=by simp [lensPhase,phase,shift]
def spatialResidue(m:ℕ):Fin 3→ℕ:=![m,m,0]
theorem actual_adjoint_phase{m:ℕ}(M:0 < m)(i:Fin 3):
    lensPhase (2*m) (spatialResidue m i)=(signG i:ℂ):=by
  fin_cases i <;>simp [spatialResidue,signG,opposite_half_phase M,neutral_phase]
theorem residue_self_inverse{m:ℕ}(M:0 < m)(i:Fin 3):
    ((spatialResidue m i:ℕ):ℤ)≡ -((spatialResidue m i:ℕ):ℤ) [ZMOD (2*m:ℕ)]:=by
  fin_cases i
  · apply Int.modEq_iff_add_fac.mpr
    refine ⟨-1,?_⟩;simp [spatialResidue];ring
  · apply Int.modEq_iff_add_fac.mpr
    refine ⟨-1,?_⟩;simp [spatialResidue];ring
  · simp [spatialResidue]
theorem temporal_self_inverse(i:Fin 3):(signH i)⁻¹=signH i:=by
  fin_cases i <;>norm_num [signH]
/-- Actual one-letter derivative trace of the selected almost-commuting
adjoint chiral multiplet at a given positive PE winding. X,Y are the
independently supplied scalar and conjugate fermion weights. -/
def almostChiralWinding(m w:ℕ)(p q X Y:ℝ):ℝ:=
  ∑i:Fin 3,(signH i)^w*(X^w-Y^w)*modeSum (2*m) (spatialResidue m i) (p^w) (q^w)
theorem actual_winding(m w:ℕ)(p q X Y:ℝ):
    almostChiralWinding m w p q X Y=
      (X^w-Y^w)*(((-1:ℝ)^w)*modeSum (2*m) 0 (p^w) (q^w)+
        (1+(-1:ℝ)^w)*modeSum (2*m) m (p^w) (q^w)):=by
  unfold almostChiralWinding
  simp [Fin.sum_univ_three,spatialResidue,signH] <;>ring
theorem first_winding_cancellation(m:ℕ)(p q X Y:ℝ):
    almostChiralWinding m 1 p q X Y= -(X-Y)*modeSum (2*m) 0 p q:=by
  rw [actual_winding];simp;ring
theorem second_winding_retains_half(m:ℕ)(p q X Y:ℝ):
    almostChiralWinding m 2 p q X Y=
      (X^2-Y^2)*(modeSum (2*m) 0 (p^2) (q^2)+2*modeSum (2*m) m (p^2) (q^2)):=by
  rw [actual_winding];norm_num
#print axioms exact_phase
#print axioms actual_adjoint_phase
#print axioms actual_winding
end AdS5CFT4.Localization.LensHolonomy
