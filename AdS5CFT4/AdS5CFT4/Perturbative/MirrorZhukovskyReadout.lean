import AdS5CFT4.Perturbative.MirrorZhukovskyPhysical

/-! Actual unique lower-half-plane spectral roots and principal
square-root sign, then actual source mirror momentum and spectral
energy readout. These agree with the independent double-Wick shell.
No choice of sheet is hidden in the logarithm of the positive ratio. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MirrorZhukovsky
open Real Complex
open MagnonRep.Mirror (massRadius radius_pos mirrorEnergy rapidity)
set_option backward.isDefEq.respectTransparency false

theorem lower_nonzero {x:ℂ}(X:x.im<0):x≠0:=by
  intro E;rw [E,Complex.zero_im] at X;linarith

theorem inverse_upper {x:ℂ}(X:x.im<0):0<(x⁻¹).im:=by
  rw [Complex.inv_im]
  exact div_pos (neg_pos.mpr X) (Complex.normSq_pos.mpr (lower_nonzero X))

theorem lower_root_unique {x y z:ℂ}(X:x.im<0)(Y:y.im<0)
    (A:x+x⁻¹=z)(B:y+y⁻¹=z):x=y:=by
  by_contra! C
  have P:x≠0:=lower_nonzero X
  have Q:y≠0:=lower_nonzero Y
  have E:x+x⁻¹=y+y⁻¹:=A.trans B.symm
  field_simp [P,Q] at E
  have T:(x-y)*(x*y-1)=0:=by linear_combination E
  have N:x*y=1:=sub_eq_zero.mp ((mul_eq_zero.mp T).resolve_left (sub_ne_zero.mpr C))
  have V:x⁻¹=y:=inv_eq_of_mul_eq_one_right N
  have I0:=inverse_upper X
  rw [V] at I0
  exact (not_lt_of_ge Y.le) I0

theorem principal_root_unique {r s z:ℂ}(R:0<r.re)(S:0<s.re)
    (A:r^2=z)(B:s^2=z):r=s:=by
  have E:(r-s)*(r+s)=0:=by linear_combination A-B
  obtain T|T:=mul_eq_zero.mp E
  · exact sub_eq_zero.mp T
  · have J:=congrArg Complex.re T
    simp only [Complex.add_re,Complex.zero_re] at J
    linarith

/-- The actual source formula x=(z−i sqrt(4−z²))/2 selects the
square root with positive real part here; that condition is unique. -/
theorem principal_radical {x z:ℂ}(X:x.im<0)(E:x+x⁻¹=z):
    ∃! r:ℂ, r^2=4-z^2 ∧ 0<r.re ∧ x=(z-I*r)/2:=by
  let r:=I*(x-x⁻¹)
  have P:=lower_nonzero X
  have R:0<r.re:=by
    unfold r
    simp only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,Complex.sub_im]
    linarith [inverse_upper X]
  have Q:r^2=4-z^2:=by
    unfold r
    rw [←E,mul_pow,Complex.I_sq]
    field_simp [P] <;>ring
  have F:x=(z-I*r)/2:=by
    unfold r
    rw [←E,←mul_assoc,←pow_two,Complex.I_sq]
    ring
  exact ⟨r,⟨Q,R,F⟩,fun s S=>principal_root_unique S.2.1 R S.1 Q⟩

theorem actual_xMinus_branch {G:ℝ}(H:0<G){Q:ℕ}(J:0<Q)(v:ℝ):
    ∃! x:ℂ, x+x⁻¹=(uSpec G Q v:ℂ)-I*((Q:ℝ)/G:ℝ) ∧ x.im<0:=by
  exact ⟨xMinus G Q v,⟨xMinus_shell H J v,xMinus_im G J v⟩,
    fun x X=>lower_root_unique X.2 (xMinus_im G J v) X.1 (xMinus_shell H J v)⟩

theorem actual_xPlus_branch {G:ℝ}(H:0<G){Q:ℕ}(J:0<Q)(v:ℝ):
    ∃! x:ℂ, x+x⁻¹=(uSpec G Q v:ℂ)+I*((Q:ℝ)/G:ℝ) ∧ x.im<0:=by
  exact ⟨xPlus G Q v,⟨xPlus_shell H J v,xPlus_im G J v⟩,
    fun x X=>lower_root_unique X.2 (xPlus_im G J v) X.1 (xPlus_shell H J v)⟩

theorem spectral_ratio(G:ℝ){Q:ℕ}(J:0<Q)(v:ℝ):
    xMinus G Q v/xPlus G Q v=(Real.exp (2*h G Q v):ℂ):=by
  unfold xMinus xPlus
  rw [mul_div_mul_right _ _ (direction_nonzero J v),←Complex.ofReal_div,←Real.exp_sub]
  rw [show h G Q v-(-h G Q v)=2*h G Q v by ring]

theorem spectral_energy(G:ℝ){Q:ℕ}(J:0<Q)(v:ℝ):
    Complex.log (xMinus G Q v/xPlus G Q v)=(2*h G Q v:ℝ):=by
  rw [spectral_ratio G J,←Complex.ofReal_log (Real.exp_nonneg _),Real.log_exp]

theorem spectral_momentum {G:ℝ}(H:0<G){Q:ℕ}(J:0<Q)(v:ℝ):
    (G:ℂ)*(xMinus G Q v-xPlus G Q v)+I*(Q:ℂ)=(v:ℂ):=by
  have R:((massRadius Q v:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (radius_pos J v).ne'
  have D:=congrArg (fun w:ℝ=>(w:ℂ)) (h_sinh G Q v)
  rw [Real.sinh_eq] at D
  simp only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat] at D
  field_simp [Complex.ofReal_ne_zero.mpr H.ne'] at D
  unfold xMinus xPlus
  rw [←sub_mul,←mul_assoc,show (G:ℂ)*((Real.exp (h G Q v):ℂ)-(Real.exp (-h G Q v):ℂ))=
    (massRadius Q v:ℂ) by linear_combination D]
  unfold direction
  field_simp [R] <;>ring

theorem independent_mirror_shell(g:ℝ)(Q:ℕ)(v:ℝ):
    2*h (2*g) Q v=mirrorEnergy g Q v:=by
  unfold h mirrorEnergy rapidity
  rw [show 2*(2*g)=4*g by ring]

#print axioms principal_radical
#print axioms actual_xMinus_branch
#print axioms spectral_energy
#print axioms spectral_momentum
end AdS5CFT4.Perturbative.MirrorZhukovsky
