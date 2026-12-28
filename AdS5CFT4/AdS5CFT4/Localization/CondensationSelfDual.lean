import AdS5CFT4.Localization.LineGlobalAction
/-! # Exact fixed points for SU(N) center gauging and EM duality
Choi–Córdova–Hsin–Lam–Shao arXiv:2204.09025 §6.3.1 Eq.(6.56).
In their counterterm sign convention SU(N)/Z_N at discrete p is reached
by T^{−p}S. The necessary coupling equation has only the three integer
representatives p=0,±1 in the upper half-plane. The p=0 point is τ=i,
to which the untwisted relative-slab condensation computation applies.
The nonperturbative physical EM/S-wall equivalence is an external input.
-/
open Complex Real ZMod
noncomputable section
namespace AdS5CFT4.Localization.CondensationSlab
def dualityCoupling(p:ℤ)(τ:ℂ):ℂ:= -τ⁻¹-(p:ℂ)
theorem fixed_poly_iff(p:ℤ){τ:ℂ}(T:τ≠0):
    τ=dualityCoupling p τ↔τ^2+(p:ℂ)*τ+1=0:=by
  unfold dualityCoupling
  constructor
  · intro E
    have H:=congrArg (fun z:ℂ↦z*τ) E
    rw [sub_mul,neg_mul,inv_mul_cancel₀ T] at H
    linear_combination H
  · intro H
    apply (mul_right_inj' T).mp
    rw [mul_sub,mul_neg,mul_inv_cancel₀ T]
    linear_combination H
theorem fixed_upper_half(p:ℤ){τ:ℂ}(Y:0<τ.im)(H:τ=dualityCoupling p τ):
    τ.re= -(p:ℝ)/2 ∧ τ.im^2=1-(p:ℝ)^2/4 ∧ (p=-1∨p=0∨p=1):=by
  have T:τ≠0:=by intro E;rw [E] at Y;simp at Y
  have E:τ^2+(p:ℂ)*τ+1=0:=(fixed_poly_iff p T).mp H
  have A:=congrArg Complex.re E
  have B:=congrArg Complex.im E
  simp [pow_two,Complex.mul_re,Complex.mul_im] at A B
  have F:(2*τ.re+(p:ℝ))*τ.im=0:=by linarith only [B]
  have R:τ.re= -(p:ℝ)/2:=by
    have I:2*τ.re+(p:ℝ)=0:=(mul_eq_zero.mp F).resolve_right Y.ne'
    linarith
  have I:τ.im^2=1-(p:ℝ)^2/4:=by rw [R] at A;nlinarith only [A]
  have L: -(2:ℝ)<p:=by nlinarith [I,sq_pos_of_pos Y]
  have U:(p:ℝ)<2:=by nlinarith [I,sq_pos_of_pos Y]
  have L':(-2:ℤ)<p:=by exact_mod_cast L
  have U':p<(2:ℤ):=by exact_mod_cast U
  exact ⟨R,I,by omega⟩
theorem fixed_point_S{τ:ℂ}(Y:0<τ.im):τ=dualityCoupling 0 τ↔τ=Complex.I:=by
  constructor
  · intro H
    obtain ⟨R,J,_⟩:=fixed_upper_half 0 Y H
    simp at R J
    apply Complex.ext <;>simp [R]
    rcases J with P|P
    · exact P
    · linarith
  · rintro rfl
    unfold dualityCoupling
    simp [Complex.inv_I]
def centerAfterS(p:ℤ){N:ℕ}(a:ZMod N):LineGlobalIdeal.Charge N:=
    LineGlobalAction.S (a,0)
def counterterm(p:ℤ){N:ℕ}(a:LineGlobalIdeal.Charge N):LineGlobalIdeal.Charge N:=
    (a.1-(p:ZMod N)*a.2,a.2)
theorem center_gauged_generator{N:ℕ}(p:ℤ)(a:ZMod N):
    counterterm p (centerAfterS p a)=(-(p:ZMod N)*a,a):=by
  simp [counterterm,centerAfterS,LineGlobalAction.S]
#print axioms fixed_upper_half
#print axioms fixed_point_S
#print axioms center_gauged_generator
end AdS5CFT4.Localization.CondensationSlab
