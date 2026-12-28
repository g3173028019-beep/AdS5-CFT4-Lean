import AdS5CFT4.Moduli.TauKKOffModeHarmonic
import AdS5CFT4.Protected.TauKKQuarticAngular
/-! Independent measured round-S5 orthogonality and nonzero
norm of the cubic-source harmonic, using true sphere moments
of the selected normalized complex mode. -/
noncomputable section
namespace AdS5CFT4.Moduli.TauOffMode
open AdS5CFT4.Protected KK.ThreeForm Complex Real MeasureTheory
open scoped ComplexConjugate

lemma u_pow(k:ℕ)(s:RoundFive.S):(u s)^k=normSq (selectedGlobal k s):=by
  unfold u Y selectedGlobal
  rw [pow_one,map_pow]

lemma u_int(k:ℕ):Integrable (fun s:RoundFive.S=>u s^k) RoundFive.angular:=by
  simp_rw [u_pow]
  exact selected_integrable k

theorem u_measured(k:ℕ):(∫s:RoundFive.S,u s^k ∂RoundFive.angular)=
    2*π^3/((4:ℝ)^k*((k:ℝ)+1)*(k+2)):=by
  simp_rw [u_pow]
  exact external_measured_norm k

lemma bilinear_YH(s:RoundFive.S):conj (Y s)*H s=((u s*(u s-1/8):ℝ):ℂ):=by
  unfold H
  rw [←mul_assoc,←normSq_eq_conj_mul_self]
  unfold u
  push_cast
  ring

theorem orthogonal_YH:
    (∫s:RoundFive.S,conj (Y s)*H s ∂RoundFive.angular)=0:=by
  simp_rw [bilinear_YH]
  rw [integral_complex_ofReal]
  have E:(fun s:RoundFive.S=>u s*(u s-1/8))=fun s=>u s^2-(1/8:ℝ)*u s^1:=by funext s;ring
  rw [E,integral_sub (u_int 2) ((u_int 1).const_mul _),integral_const_mul,u_measured,u_measured]
  push_cast
  ring

lemma norm_H(s:RoundFive.S):normSq (H s)=u s*(u s-1/8)^2:=by
  unfold H
  rw [normSq_mul,show ((u s:ℂ)-1/8)=((u s-1/8:ℝ):ℂ) by push_cast;rfl,Complex.normSq_ofReal]
  change u s*((u s-1/8)*(u s-1/8))=_
  ring

theorem actual_H_norm:
    (∫s:RoundFive.S,normSq (H s) ∂RoundFive.angular)=π^3/3840:=by
  simp_rw [norm_H]
  have E:(fun s:RoundFive.S=>u s*(u s-1/8)^2)=
      fun s=>u s^3-(1/4:ℝ)*u s^2+(1/64:ℝ)*u s^1:=by funext s;ring
  have I1:Integrable (fun s:RoundFive.S=>u s^3-(1/4:ℝ)*u s^2) RoundFive.angular:=(u_int 3).sub ((u_int 2).const_mul _)
  have I2:Integrable (fun s:RoundFive.S=>(1/64:ℝ)*u s^1) RoundFive.angular:=(u_int 1).const_mul _
  rw [E,integral_add I1 I2,integral_sub (u_int 3) ((u_int 2).const_mul _),integral_const_mul,integral_const_mul,
    u_measured,u_measured,u_measured]
  norm_num
  ring

theorem H_positive:(0:ℝ)<∫s:RoundFive.S,normSq (H s) ∂RoundFive.angular:=by
  rw [actual_H_norm];positivity

theorem not_same_mode:¬∃ c:ℂ,∀ s:RoundFive.S,H s=c*Y s:=by
  rintro ⟨c,h⟩
  have Z:=orthogonal_YH
  have S(s:RoundFive.S):conj (Y s)*H s=c*(u s:ℂ):=by
    rw [h]
    unfold u
    rw [normSq_eq_conj_mul_self]
    ring
  simp_rw [S,integral_const_mul,integral_complex_ofReal] at Z
  have E:(∫s:RoundFive.S,u s ∂RoundFive.angular)=π^3/12:=by
    have F:=u_measured 1
    norm_num at F
    linarith
  rw [E,mul_eq_zero] at Z
  have C:c=0:=Z.resolve_right (by exact_mod_cast (show π^3/12≠0 by positivity))
  have A:=H_positive
  simp [h,C] at A

#print axioms orthogonal_YH
#print axioms actual_H_norm
#print axioms not_same_mode
end AdS5CFT4.Moduli.TauOffMode
