import AdS5CFT4.Protected.IIBExternalAngularGradient

/-! Genuine round S5 angular selection of the non-Hermitian two-form
cubic bilinear with a constant τ mode. A selected degree-k null
polynomial pairs bilinearly with its conjugate but has zero same-
polarization integral for k>0. The same is true for the actual
projected ambient angular gradients; their opposite-polarization
integral is the independently measured k(k+4) coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauCubic
open InternalTwo Finset Complex MeasureTheory
open scoped Classical ComplexConjugate

theorem same_harmonic_zero(n:ℕ):
 (∫s:RoundFive.S,selectedGlobal (n+1) s*selectedGlobal (n+1) s ∂RoundFive.angular)=0:=by
 unfold selectedGlobal
 simp_rw [div_pow,div_mul_div_comm]
 rw [integral_div,RoundFive.two_null polar polar polar_null polar_null,polar_null,zero_pow (Nat.succ_ne_zero n)]
 simp

theorem opposite_harmonic(n:ℕ):
 (∫s:RoundFive.S,selectedGlobal n s*conj (selectedGlobal n s) ∂RoundFive.angular)=
 (externalAngularNorm n:ℂ):=by
 have E(s:RoundFive.S):selectedGlobal n s*conj (selectedGlobal n s)=(normSq (selectedGlobal n s):ℂ):=by
  rw [mul_comm,←normSq_eq_conj_mul_self]
 simp_rw [E]
 rw [integral_complex_ofReal]
 rfl

lemma complex_projection(x:Chart6)(g:Axis→ℂ)(hx:q6 x=1):
 (∑i:Axis,(g i-(x i:ℂ)*normalComponent x g)^2)=
 (∑i:Axis,(g i)^2)-(normalComponent x g)^2:=by
 let R:=normalComponent x g
 have E(i:Axis):(g i-(x i:ℂ)*R)^2=(g i)^2+(x i:ℂ)^2*R^2-2*((x i:ℂ)*g i)*R:=by ring
 change (∑i:Axis,(g i-(x i:ℂ)*R)^2)=_ - R^2
 simp_rw [E]
 rw [sum_sub_distrib,sum_add_distrib,←sum_mul]
 have H:(∑i:Axis,2*((x i:ℂ)*g i)*R)=2*R*R:=by
  rw [←sum_mul,←mul_sum]
  unfold R normalComponent
  ring
 rw [H]
 have K:(∑i:Axis,(x i:ℂ)^2)=1:=by exact_mod_cast hx
 rw [K]
 ring

lemma ambient_null:∑i:Axis,(ambientPol i)^2=0:=by
 norm_num [ambientPol,polar,Fin.sum_univ_succ,Complex.I_sq]
 rw [div_pow,Complex.I_sq];norm_num

lemma ambient_bilinear_zero(n:ℕ)(s:RoundFive.S):∑i:Axis,(gradient (n+1) s i)^2=0:=by
 simp_rw [gradient_read,mul_pow,←mul_sum]
 rw [ambient_null,mul_zero]

theorem tangent_bilinear(n:ℕ)(s:RoundFive.S):
 (∑i:Axis,(tangentGradient (n+1) s i)^2)=-((n:ℂ)+1)^2*(selectedGlobal (n+1) s)^2:=by
 unfold tangentGradient
 rw [complex_projection _ _ (sphere_unit_norm s),ambient_bilinear_zero,radial_gradient_read]
 ring

theorem same_gradient_zero(n:ℕ):
 (∫s:RoundFive.S,∑i:Axis,(tangentGradient (n+1) s i)^2 ∂RoundFive.angular)=0:=by
 simp_rw [tangent_bilinear,pow_two (selectedGlobal (n+1) _)]
 rw [integral_const_mul,same_harmonic_zero,mul_zero]

theorem opposite_gradient(n:ℕ):
 (∫s:RoundFive.S,∑i:Axis,tangentGradient (n+1) s i*conj (tangentGradient (n+1) s i) ∂RoundFive.angular)=
 ((((n:ℝ)+1)*((n:ℝ)+5)*externalAngularNorm (n+1):ℝ):ℂ):=by
 have H(s:RoundFive.S)(i:Axis):tangentGradient (n+1) s i*conj (tangentGradient (n+1) s i)=
  (normSq (tangentGradient (n+1) s i):ℂ):=by rw [mul_comm,←normSq_eq_conj_mul_self]
 simp_rw [H,←Complex.ofReal_sum]
 rw [integral_complex_ofReal]
 exact congrArg Complex.ofReal (measured_gradient_eigen n)

#print axioms same_harmonic_zero
#print axioms opposite_harmonic
#print axioms same_gradient_zero
#print axioms opposite_gradient
end AdS5CFT4.Protected.KK.ThreeForm.TauCubic
