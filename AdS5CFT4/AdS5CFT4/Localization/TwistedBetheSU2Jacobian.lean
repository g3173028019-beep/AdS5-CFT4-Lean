import AdS5CFT4.Localization.TwistedBethePhase
import AdS5CFT4.Localization.TwistedBetheHolomorphic
/-! Actual SU(2) Bethe Jacobian in normalized additive variables
u₀=−u,u₁=u and multiplier exp(2πiw). Differentiate the literal
holomorphic exponentiated equations, rather than a formal branch
of the logarithm. At a regular Bethe root the logarithmic B
Jacobian follows from the local invertible exponential. -/
noncomputable section
open Complex Matrix
namespace AdS5CFT4.Localization.TwistedBethe
open DefectIndexTheta
def L(τ:ℂ)(δ:Fin 3→ℂ)(z:ℂ):ℂ:=deriv (kernel τ δ) z/kernel τ δ z
def nonpole(τ:ℂ)(δ:Fin 3→ℂ)(z:ℂ):Prop:=∀a,
    physical τ (δ a+z)≠0 ∧ physical τ (δ a-z)≠0
theorem nonpole_neg {τ:ℂ}{δ:Fin 3→ℂ}{z:ℂ}(R:nonpole τ δ z):nonpole τ δ (-z):=by
  intro a
  rw [←sub_eq_add_neg,sub_neg_eq_add]
  exact (R a).symm
theorem nonpole_ne {τ:ℂ}{δ:Fin 3→ℂ}{z:ℂ}(R:nonpole τ δ z):kernel τ δ z≠0:=by
  unfold kernel pair
  apply Finset.prod_ne_zero_iff.mpr;intro a _
  exact mul_ne_zero (exp2_ne _) (div_ne_zero (R a).1 (R a).2)
theorem kernelD {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(z:ℂ)(R:nonpole τ δ z):
    HasDerivAt (kernel τ δ) (deriv (kernel τ δ) z) z:=
  (kernel_diff T δ z (fun a↦(R a).2)).hasDerivAt
theorem L_even {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(z:ℂ)(R:nonpole τ δ z):
    L τ δ (-z)=L τ δ z:=by
  have A:= (kernelD T δ (-z) (nonpole_neg R)).comp z ((hasDerivAt_id' z).neg)
  have B:HasDerivAt (fun w↦kernel τ δ (-w))
      (-(deriv (kernel τ δ) z)/(kernel τ δ z)^2) z:=by
    convert (kernelD T δ z R).inv (nonpole_ne R) using 1
    funext w;exact kernelNeg τ δ w
  have E:=A.unique B
  unfold L
  rw [kernelNeg]
  simp only [mul_neg,mul_one] at E
  field_simp [nonpole_ne R] at E ⊢
  linear_combination -E
def q0(τ:ℂ)(δ:Fin 3→ℂ)(u w:ℂ):ℂ:=exp2 w/kernel τ δ (2*u)
def q1(τ:ℂ)(δ:Fin 3→ℂ)(u w:ℂ):ℂ:=exp2 w/kernel τ δ (-2*u)
theorem expD(w:ℂ):HasDerivAt exp2 (2*(Real.pi:ℂ)*Complex.I*exp2 w) w:=by
  unfold exp2
  convert (((hasDerivAt_id' w).const_mul (2*(Real.pi:ℂ)*Complex.I)).cexp) using 1 <;>ring
theorem q0_u {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(u w:ℂ)(R:nonpole τ δ (2*u))
    (E:exp2 w=kernel τ δ (2*u)):
    HasDerivAt (fun x↦q0 τ δ x w) (-2*L τ δ (2*u)) u:=by
  unfold q0 L
  have K:HasDerivAt (fun x↦kernel τ δ (2*x)) (deriv (kernel τ δ) (2*u)*2) u:=by
    exact (kernelD T δ (2*u) R).comp u (by simpa using (hasDerivAt_id' u).const_mul (2:ℂ))
  convert (hasDerivAt_const u (exp2 w)).div K (nonpole_ne R) using 1
  rw [E]
  field_simp [nonpole_ne R]
  <;>ring
theorem q1_u {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(u w:ℂ)(R:nonpole τ δ (2*u))
    (E:exp2 w=kernel τ δ (-2*u)):
    HasDerivAt (fun x↦q1 τ δ x w) (2*L τ δ (2*u)) u:=by
  have H:nonpole τ δ (-2*u):=by rw [neg_mul];exact nonpole_neg R
  have G:HasDerivAt (fun x↦kernel τ δ (-2*x)) (deriv (kernel τ δ) (-2*u)*(-2)) u:=
    (kernelD T δ (-2*u) H).comp u (by simpa only [mul_one] using (hasDerivAt_id' u).const_mul (-2:ℂ))
  rw [←L_even T δ (2*u) R,←neg_mul]
  unfold q1 L
  convert (hasDerivAt_const u (exp2 w)).div G (nonpole_ne H) using 1
  rw [E]
  field_simp [nonpole_ne H]
  <;>ring
theorem q0_w {τ:ℂ}(δ:Fin 3→ℂ)(u w:ℂ)(R:nonpole τ δ (2*u))(E:exp2 w=kernel τ δ (2*u)):
    HasDerivAt (q0 τ δ u) (2*(Real.pi:ℂ)*Complex.I) w:=by
  unfold q0
  convert (expD w).div_const (kernel τ δ (2*u)) using 1
  rw [E]
  field_simp [nonpole_ne R]
theorem q1_w {τ:ℂ}(δ:Fin 3→ℂ)(u w:ℂ)(R:nonpole τ δ (2*u))(E:exp2 w=kernel τ δ (-2*u)):
    HasDerivAt (q1 τ δ u) (2*(Real.pi:ℂ)*Complex.I) w:=by
  have H:nonpole τ δ (-2*u):=by rw [neg_mul];exact nonpole_neg R
  unfold q1
  convert (expD w).div_const (kernel τ δ (-2*u)) using 1
  rw [E]
  field_simp [nonpole_ne H,show kernel τ δ (-(2*u))≠0 by rw [←neg_mul];exact nonpole_ne H]
def jac(τ:ℂ)(δ:Fin 3→ℂ)(u w:ℂ):Matrix (Fin 2) (Fin 2) ℂ:=!![
    deriv (fun x↦q0 τ δ x w) u,deriv (q0 τ δ u) w;
    deriv (fun x↦q1 τ δ x w) u,deriv (q1 τ δ u) w]
theorem actual_jacobian {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(u w:ℂ)(R:nonpole τ δ (2*u))
    (E:exp2 w=kernel τ δ (2*u))(F:exp2 w=kernel τ δ (-2*u)):
    (jac τ δ u w).det= -8*(Real.pi:ℂ)*Complex.I*L τ δ (2*u):=by
  unfold jac
  rw [(q0_u T δ u w R E).deriv,(q1_u T δ u w R F).deriv,
    (q0_w δ u w R E).deriv,(q1_w δ u w R F).deriv,Matrix.det_fin_two]
  simp
  ring
theorem physical_log_jacobian {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(u w:ℂ)(R:nonpole τ δ (2*u))
    (E:exp2 w=kernel τ δ (2*u))(F:exp2 w=kernel τ δ (-2*u)):
    (jac τ δ u w).det/(2*(Real.pi:ℂ)*Complex.I)^2=
      2*Complex.I/(Real.pi:ℂ)*L τ δ (2*u):=by
  rw [actual_jacobian T δ u w R E F]
  field_simp [show (Real.pi:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero,Complex.I_ne_zero]
  rw [I_sq]
  ring
#print axioms actual_jacobian
#print axioms physical_log_jacobian
end AdS5CFT4.Localization.TwistedBethe
