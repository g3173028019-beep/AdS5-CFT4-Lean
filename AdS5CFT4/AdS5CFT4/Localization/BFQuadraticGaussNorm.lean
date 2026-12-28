import AdS5CFT4.Localization.BFQuadraticModular
/-! The actual projective scalar of the finite BF modular relation
has unit magnitude after the genuine Fourier √N normalization.
Do not evaluate the arithmetic root-of-unity sign or a full
ten-dimensional modular anomaly. The finite norm calculation uses
only a translation change of variable and primitive character
orthogonality, including composite odd levels. -/
noncomputable section
open Complex ZMod Finset AddChar
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.BFQuadratic
variable {N:ℕ}[NeZero N]
lemma conjugate_char(z:ZMod N):conj (stdAddChar z)=stdAddChar (-z):=by
  rw [stdAddChar_apply,stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
lemma norm_product(h:ZMod N)(H:h+h=1):
    gauss h*conj (gauss h)=(N:ℂ):=by
  have E:conj (gauss h)=∑y:ZMod N,stdAddChar (h*y^2):=by
    unfold gauss
    rw [map_sum]
    apply sum_congr rfl
    intro y _
    rw [conjugate_char]
    congr 1
    ring
  rw [E,gauss,mul_sum]
  simp_rw [sum_mul,←map_add_eq_mul]
  calc
    _=∑y:ZMod N,∑t:ZMod N,stdAddChar (-h*t^2+(-t)*y):=by
      apply sum_congr rfl
      intro y _
      calc
        _=∑t:ZMod N,stdAddChar (-h*(t+y)^2+h*y^2):=
          (Equiv.sum_comp (Equiv.addRight y) (fun t:ZMod N↦stdAddChar (-h*t^2+h*y^2))).symm
        _=_:=by
          apply sum_congr rfl
          intro t _
          congr 1
          linear_combination -(t*y)*H
    _=∑t:ZMod N,stdAddChar (-h*t^2)*(∑y,stdAddChar ((-t)*y)):=by
      rw [sum_comm]
      simp_rw [map_add_eq_mul,←mul_sum]
    _=_:=by
      simp_rw [BFFluxFourier.one_dim_char,neg_eq_zero]
      rw [sum_eq_single 0]
      · simp
      · intro t _ T
        simp [T]
      · simp
theorem gauss_abs_sq(h:ZMod N)(H:h+h=1):‖gauss h‖^2=(N:ℝ):=by
  have E:=norm_product h H
  rw [Complex.mul_conj'] at E
  exact_mod_cast E
/-- The normalized scalar in the projective relation is indeed a phase. -/
theorem normalized_phase(h:ZMod N)(H:h+h=1):‖gauss h/(Real.sqrt (N:ℝ):ℂ)‖=1:=by
  have P:0<(N:ℝ):=by exact_mod_cast (NeZero.pos N)
  have E:‖gauss h‖=Real.sqrt (N:ℝ):=by
    rw [←Real.sqrt_sq (norm_nonneg (gauss h)),gauss_abs_sq h H]
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),E,div_self (Real.sqrt_pos.2 P).ne']
#print axioms gauss_abs_sq
#print axioms normalized_phase
end AdS5CFT4.Localization.BFQuadratic
