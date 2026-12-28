import AdS5CFT4.Moduli.CoulombVectorPhotonAction
/-! The actual free inverse operator of the selected massive root
is the ungauge-fixed Proca kinetic matrix. Its off-shell inverse
has the physical longitudinal numerator and its on-shell kernel is
the transverse massive three-dimensional polarization space. -/
noncomputable section
namespace AdS5CFT4.Moduli.ScalarPhoton
open Real Finset
open scoped BigOperators

theorem dot_smul_left(a:ℝ)(p q:V4):mdot (a • p) q=a*mdot p q:=by
  unfold mdot
  rw [Finset.mul_sum]
  apply sum_congr rfl;intro μ _
  simp [Pi.smul_apply,smul_eq_mul]
  ring

theorem dot_smul_right(a:ℝ)(p q:V4):mdot p (a • q)=a*mdot p q:=by
  rw [dot_symm p _,dot_smul_left,dot_symm q p]

theorem dot_zero_right(p:V4):mdot p 0=0:=by rw [dot_symm,dot_zero_left]

def waveTensor(p u:V4)(μ ν:Fin 4):ℝ:=lower p μ*lower u ν-lower p ν*lower u μ
def freeVectorBilinear(M:ℝ)(p u v:V4):ℝ:=
    -(1/2)*(∑μ:Fin 4,∑ν:Fin 4,eta μ*eta ν*waveTensor p u μ ν*waveTensor p v μ ν)-
      M^2*mdot u v

def inverseKinetic(M:ℝ)(p u:V4):V4:=(mdot p p+M^2) • u-(mdot p u) • p

theorem actual_free_proca(M:ℝ)(p u v:V4):
    freeVectorBilinear M p u v= -mdot v (inverseKinetic M p u):=by
  unfold inverseKinetic
  rw [dot_sub_right,dot_smul_right,dot_smul_right]
  unfold freeVectorBilinear mdot waveTensor lower eta
  simp [Fin.sum_univ_four]
  ring

theorem inverse_kinetic_contraction(M:ℝ)(p u:V4):
    mdot p (inverseKinetic M p u)=M^2*mdot p u:=by
  unfold inverseKinetic
  rw [dot_sub_right,dot_smul_right,dot_smul_right]
  ring

def propagatorNumerator(M:ℝ)(p u:V4):V4:=u+(mdot p u/M^2) • p
def procaPropagator(M:ℝ)(p u:V4):V4:=(1/(mdot p p+M^2)) • propagatorNumerator M p u

theorem propagator_numerator_contraction {M:ℝ}(Mn:M≠0)(p u:V4):
    mdot p (propagatorNumerator M p u)=(mdot p p+M^2)*mdot p u/M^2:=by
  unfold propagatorNumerator
  rw [dot_add_right,dot_smul_right]
  field_simp [Mn] <;>ring

theorem true_right_inverse {M:ℝ}(Mn:M≠0){p:V4}(h:mdot p p+M^2≠0)(u:V4):
    inverseKinetic M p (procaPropagator M p u)=u:=by
  unfold procaPropagator inverseKinetic
  rw [dot_smul_right,propagator_numerator_contraction Mn]
  unfold propagatorNumerator
  funext μ
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [Mn,h] <;>ring

theorem true_left_inverse {M:ℝ}(Mn:M≠0){p:V4}(h:mdot p p+M^2≠0)(u:V4):
    procaPropagator M p (inverseKinetic M p u)=u:=by
  unfold procaPropagator propagatorNumerator
  rw [inverse_kinetic_contraction]
  have E:M^2*mdot p u/M^2=mdot p u:=by field_simp [Mn]
  rw [E]
  unfold inverseKinetic
  funext μ
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [Mn,h] <;>ring

theorem actual_on_shell_kernel {M:ℝ}(Mp:0<M){p:V4}(mass:mdot p p= -M^2)(u:V4):
    inverseKinetic M p u=0 ↔ mdot p u=0:=by
  constructor
  · intro h
    have H:=inverse_kinetic_contraction M p u
    rw [h,dot_zero_right] at H
    exact (mul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ Mp.ne')
  · intro h
    unfold inverseKinetic
    rw [mass,h,neg_add_cancel,zero_smul,zero_smul,sub_self]

#print axioms actual_free_proca
#print axioms true_left_inverse
#print axioms true_right_inverse
#print axioms actual_on_shell_kernel
end AdS5CFT4.Moduli.ScalarPhoton
