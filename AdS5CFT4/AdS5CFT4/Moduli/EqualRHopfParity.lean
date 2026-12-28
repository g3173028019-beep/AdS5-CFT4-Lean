import AdS5CFT4.Moduli.EqualRHopfQuantized
/-! Full physical angular phase and antipodal parity of the true
S5 charge eigenmodes. Homogeneity supplies the antipodal sign and
the actual differential equation supplies the character; parity is
not imported from an SO(6) representation table. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualR.HopfWave
open Complex Real MvPolynomial
theorem actual_rotate_character(p:P)(m:ℝ)(eig:chargeOp p=C (m:ℂ)*p)(x:V)(t:ℝ):
    evalReal p (rotate x t)=Complex.exp (I*(m:ℂ)*(t:ℂ))*evalReal p x:=by
  let f:ℝ→ℂ:=fun s=>Complex.exp (-I*(m:ℂ)*(s:ℂ))*evalReal p (rotate x s)
  have h(s:ℝ):HasDerivAt f 0 s:=by
    have aux:HasDerivAt (fun u:ℝ=>-I*(m:ℂ)*(u:ℂ)) (-I*(m:ℂ)) s:=by
      simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (-I*(m:ℂ)))
    apply (aux.cexp.fun_mul (physical_charge_eigenwave p m eig x s)).congr_deriv
    ring
  have c:=is_const_of_deriv_eq_zero (fun s=>(h s).differentiableAt) (fun s=>(h s).deriv) t 0
  change Complex.exp (-I*(m:ℂ)*(t:ℂ))*evalReal p (rotate x t)=
    Complex.exp (-I*(m:ℂ)*(0:ℂ))*evalReal p (rotate x 0) at c
  rw [rotate_zero,mul_zero,Complex.exp_zero,one_mul] at c
  have E:Complex.exp (I*(m:ℂ)*(t:ℂ))*Complex.exp (-I*(m:ℂ)*(t:ℂ))=1:=by
    rw [←Complex.exp_add,show I*(m:ℂ)*(t:ℂ)+(-I)*(m:ℂ)*(t:ℂ)=0 by ring,Complex.exp_zero]
  calc
    _=(Complex.exp (I*(m:ℂ)*(t:ℂ))*Complex.exp (-I*(m:ℂ)*(t:ℂ)))*evalReal p (rotate x t):=by rw [E,one_mul]
    _=_:=by rw [mul_assoc,c]

theorem rotate_antipodal(x:V):rotate x Real.pi= -x:=by
  funext i;simp [rotate,Real.cos_pi,Real.sin_pi,Pi.neg_apply]

theorem actual_charge_parity(p:P)(k:ℕ)(hp:p.IsHomogeneous k)(pn:p≠0)
    (m:ℝ)(eig:chargeOp p=C (m:ℂ)*p):∃j:ℤ,m=(k:ℝ)+2*(j:ℝ):=by
  obtain ⟨x,hx⟩:=real_value_nonzero p pn
  have h:=actual_rotate_character p m eig x Real.pi
  rw [rotate_antipodal] at h
  have scale:castV (-x)=(-1:ℂ) • castV x:=by funext i;simp [castV]
  have ev:evalReal p (-x)=(-1:ℂ)^k*evalReal p x:=by
    unfold evalReal
    rw [scale,hp.eval_smul]
  rw [ev] at h
  have e:Complex.exp (I*(m:ℂ)*(Real.pi:ℂ))=(-1:ℂ)^k:=mul_right_cancel₀ hx h.symm
  have f:Complex.exp (I*(k:ℂ)*(Real.pi:ℂ))=(-1:ℂ)^k:=by
    rw [show I*(k:ℂ)*(Real.pi:ℂ)=(k:ℂ)*((Real.pi:ℂ)*I) by ring,Complex.exp_nat_mul,Complex.exp_pi_mul_I]
  have g:Complex.exp (I*(m:ℂ)*(Real.pi:ℂ)-I*(k:ℂ)*(Real.pi:ℂ))=1:=by
    rw [Complex.exp_sub,e,f,div_self (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
  obtain ⟨j,hj⟩:=Complex.exp_eq_one_iff.mp g
  have hJ:=congrArg Complex.im hj
  simp [Complex.mul_im,Complex.mul_re] at hJ
  have z:(m-(k:ℝ)-2*(j:ℝ))*Real.pi=0:=by linarith
  exact ⟨j,by linarith [(mul_eq_zero.mp z).resolve_right Real.pi_ne_zero]⟩

#print axioms actual_rotate_character
#print axioms actual_charge_parity
end AdS5CFT4.Moduli.EqualR.HopfWave
