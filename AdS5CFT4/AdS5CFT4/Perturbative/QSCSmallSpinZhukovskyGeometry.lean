import AdS5CFT4.Perturbative.QSCSmallSpinEvenGluing
/-! Actual two-sheet uniformization and analyticity of the
even-twist leading finite-g P functions on C*. The original
spectral map has just the two critical values ±2g. This is
the finite-g selected short-cut solution, not all QSC sheets. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex Set Finset
open scoped Topology

theorem uniformU_fiber(g:ℝ)(z w:ℂ)(G:0<g)(Z:z≠0)(W:w≠0):
    uniformU g z=uniformU g w ↔ w=z ∨ w=z⁻¹:=by
  have N:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.ne'
  constructor
  · intro H
    have A:z+z⁻¹=w+w⁻¹:=mul_left_cancel₀ N H
    have E:(w-z)*(w*z-1)=0:=by
      field_simp [Z,W] at A
      linear_combination -A
    rcases mul_eq_zero.mp E with D|D
    · exact Or.inl (sub_eq_zero.mp D)
    · right
      rw [←one_div]
      exact (eq_div_iff Z).mpr (sub_eq_zero.mp D)
  · rintro (rfl|rfl)
    · rfl
    · exact (xy_same_u g z).symm

theorem uniformU_jet(g:ℝ)(z:ℂ)(Z:z≠0):
    HasDerivAt (uniformU g) ((g:ℂ)*(1-z⁻¹^2)) z:=by
  have A:=((hasDerivAt_id' z).add ((hasDerivAt_id' z).inv Z)).const_mul (g:ℂ)
  convert A using 1
  · rfl
  · rw [inv_pow]
    ring

theorem uniformU_critical(g:ℝ)(z:ℂ)(G:0<g)(Z:z≠0):
    deriv (uniformU g) z=0 ↔ z=1 ∨ z= -1:=by
  rw [(uniformU_jet g z Z).deriv,mul_eq_zero]
  have N:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.ne'
  rw [or_iff_right N]
  constructor
  · intro E
    have A:z^2=1:=by field_simp [Z] at E; linear_combination E
    have B:(z-1)*(z+1)=0:=by rw [show (z-1)*(z+1)=z^2-1 by ring,A,sub_self]
    rcases mul_eq_zero.mp B with B|B
    · exact Or.inl (sub_eq_zero.mp B)
    · right;linear_combination B
  · rintro (rfl|rfl) <;> norm_num

theorem uniformU_branches(g:ℝ):
    uniformU g 1=(2*g:ℝ) ∧ uniformU g (-1)=(-2*g:ℝ):=by
  unfold uniformU
  constructor <;> push_cast <;> norm_num <;>ring

theorem oddHead_entire(c:ℝ)(j:ℕ):Differentiable ℂ (oddHead c j):=by
  unfold oddHead
  fun_prop

theorem oddTail_entire(c:ℝ)(j:ℕ)(C:0<c):Differentiable ℂ (oddTail c j):=by
  have A:oddTail c j=(fun w=>oddPlus c w-oddHead c j w):=by
    funext w
    rw [head_tail c j w C]
    ring
  rw [A]
  exact (oddPlus_entire c C).sub (oddHead_entire c j)

theorem analyticP(c:ℝ)(j:ℕ)(ε:ℂ)(C:0<c):
    ∀a:Fin 4,DifferentiableOn ℂ (fun z=>actualP c j ε z a) {z:ℂ|z≠0}:=by
  have A:DifferentiableOn ℂ (fun z:ℂ=>z⁻¹) {z:ℂ|z≠0}:=by
    intro z Z
    exact ((hasDerivAt_id' z).inv Z).differentiableAt.differentiableWithinAt
  have B:DifferentiableOn ℂ (fun z:ℂ=>oddPlus c z⁻¹) {z:ℂ|z≠0}:=
    (oddPlus_entire c C).comp_differentiableOn A
  have D:DifferentiableOn ℂ (fun z:ℂ=>oddHead c j z⁻¹) {z:ℂ|z≠0}:=
    (oddHead_entire c j).comp_differentiableOn A
  have E:DifferentiableOn ℂ (fun z:ℂ=>oddTail c j z⁻¹) {z:ℂ|z≠0}:=
    (oddTail_entire c j C).comp_differentiableOn A
  intro a
  fin_cases a
  · change DifferentiableOn ℂ (Pone j ε) _
    unfold Pone
    exact (A.pow j).const_mul ε
  · change DifferentiableOn ℂ (Ptwo c j ε) _
    unfold Ptwo
    exact (((differentiable_id.pow j).differentiableOn).const_mul (-ε)).mul E
  · change DifferentiableOn ℂ (Pthree j ε) _
    unfold Pthree
    exact ((A.pow j).sub (differentiable_id.pow j).differentiableOn).const_mul ε
  · change DifferentiableOn ℂ (Pfour c j ε) _
    unfold Pfour oddMinus
    exact ((((differentiable_id.pow j).differentiableOn.sub (A.pow j)).const_mul ε).mul B).sub
      ((((differentiable_id.pow j).differentiableOn.mul D).add
       ((A.pow j).mul (oddHead_entire c j).differentiableOn)).const_mul ε)

#print axioms uniformU_fiber
#print axioms uniformU_critical
#print axioms analyticP
end AdS5CFT4.Perturbative.QSC.SmallSpin
