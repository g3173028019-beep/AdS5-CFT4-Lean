import AdS5CFT4.Perturbative.GiantFTermPhysical

/-! Independent algebraic-curve comparison in the same strong log-cut
approximation. Source 0801.3671 Eq. (2.5)–(2.7), (2.10), (2.13).
The eight sheets are plus and minus two sphere and two AdS sheets, and the
sixteen physical polarizations connect the two groups. Exponentiating
the actual curve log and twist gives the graded factor independently
of the S-matrix amplitude input (B.1). No full algebraic curve
quantization or finite-volume existence follows from these identities. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantFTerm
open Complex Finset
set_option backward.isDefEq.respectTransparency false

def K(T q:ℝ):ℂ:=(T:ℂ)*x q/(x q^2-1)
def sheet(T q p:ℝ)(b:Fin 4):ℂ:=
 K T q+if b.val<2 then
    -I*Complex.log ((x q-X (Real.cos (p/2)) (Real.sin (p/2)))/
      (x q-Y (Real.cos (p/2)) (Real.sin (p/2))))-(p:ℂ)/2 else 0

theorem physicalX_phase(p:ℝ):
    Complex.exp (I*(p:ℂ)/2)=X (Real.cos (p/2)) (Real.sin (p/2)):=by
  unfold X
  rw [show I*(p:ℂ)/2=((p/2:ℝ):ℂ)*I by push_cast;ring,Complex.exp_mul_I]
  simp [mul_comm]

theorem expK(T q:ℝ):Complex.exp (-I*K T q)=((Real.exp (-T*R q/2):ℝ):ℂ):=by
  unfold K
  rw [mul_div_assoc, (on_shell_chart q).2]
  have E: -I*((T:ℂ)*(-(I*(R q:ℂ))/2))=((-T*R q/2:ℝ):ℂ):=by
    push_cast
    linear_combination ((T:ℂ)*(R q:ℂ)/2)*Complex.I_sq
  rw [E,Complex.ofReal_exp]

theorem exp_sheet(T q p:ℝ)(b:Fin 4)
    (N:x q≠X (Real.cos (p/2)) (Real.sin (p/2)))
    (M:x q≠Y (Real.cos (p/2)) (Real.sin (p/2))):
    Complex.exp (-I*sheet T q p b)=
      (Real.exp (-T*R q/2):ℂ)*amp1 q (Real.cos (p/2)) (Real.sin (p/2)) b:=by
  unfold sheet amp1
  split_ifs with A
  · rw [mul_add,Complex.exp_add,expK]
    congr 1
    rw [mul_sub,show -I*(-I*Complex.log ((x q-X (Real.cos (p/2)) (Real.sin (p/2)))/
      (x q-Y (Real.cos (p/2)) (Real.sin (p/2)))))=
      -Complex.log ((x q-X (Real.cos (p/2)) (Real.sin (p/2)))/
        (x q-Y (Real.cos (p/2)) (Real.sin (p/2)))) by
      rw [←mul_assoc,neg_mul_neg,Complex.I_mul_I,neg_one_mul],
      show -I*((p:ℂ)/2)= -(I*(p:ℂ)/2) by ring,
      sub_neg_eq_add,Complex.exp_add,Complex.exp_neg,
      Complex.exp_log (div_ne_zero (sub_ne_zero.mpr N) (sub_ne_zero.mpr M)),
      physicalX_phase,inv_div]
    unfold a1
    ring
  · rw [add_zero,expK,mul_one]

def curveSum(T q p:ℝ):ℂ:=
  ∑b:Fin 4,∑d:Fin 4,parity b*parity d*
    Complex.exp (-I*(sheet T q p b+sheet T q p d))

theorem actual_curve_factor(T q p:ℝ)
    (N:x q≠X (Real.cos (p/2)) (Real.sin (p/2)))
    (M:x q≠Y (Real.cos (p/2)) (Real.sin (p/2))):
    curveSum T q p=(Real.exp (-T*R q):ℂ)*tracePair q (Real.cos (p/2)) (Real.sin (p/2)):=by
  have H:(Real.exp (-T*R q/2):ℂ)^2=(Real.exp (-T*R q):ℂ):=by
    rw [←Complex.ofReal_pow,pow_two,←Real.exp_add]
    congr 2
    ring
  rw [←H]
  unfold curveSum tracePair
  simp_rw [mul_add,Complex.exp_add,exp_sheet T q p _ N M]
  unfold parity amp1
  simp [Fin.sum_univ_succ] <;> ring

def omegaCurve(c q:ℝ):ℂ:=2/(x q^2-1)*(1-(c:ℂ)*x q)

theorem actual_omega(c q:ℝ):
    omegaCurve c q= -1-I*(q:ℂ)+I*(c:ℂ)*(R q:ℂ):=by
  have N:x q^2-1≠0:=by
    rw [unit_chart_minus]
    exact div_ne_zero (mul_ne_zero (by norm_num) (x_ne q)) (R_nonzero q)
  have A:2/(x q^2-1)=-1-I*(q:ℂ):=by
    calc
      _=(x q^2+1)/(x q^2-1)-1:=by field_simp [N];ring
      _=_:=by
        have T:=(on_shell_chart q).1
        have U:((x q^2+1)/(x q^2-1))=-I*(q:ℂ):=by
          have E:=congrArg (fun z:ℂ=>-I*z) T
          rw [←mul_div_assoc] at E
          linear_combination E+(x q^2+1)/(x q^2-1)*Complex.I_sq
        rw [U];ring
  unfold omegaCurve
  rw [mul_sub,mul_one]
  calc
    _=2/(x q^2-1)-2*(c:ℂ)*(x q/(x q^2-1)):=by ring
    _=_:=by rw [A,(on_shell_chart q).2];ring

theorem actual_omega_derivative(c q:ℝ):
    HasDerivAt (omegaCurve c) (-I*((1-q/R q*c:ℝ):ℂ)) q:=by
  have J:HasDerivAt R (q/R q) q:=by
    unfold R
    have D:HasDerivAt (fun u:ℝ=>1+u^2) (2*q) q:=by
      simpa using ((hasDerivAt_id q).pow 2).const_add 1
    have E:=(Real.hasDerivAt_sqrt (show 1+q^2≠0 by positivity)).comp q D
    convert E using 1
    · rfl
    · have P:Real.sqrt (1+q^2)≠0:=by positivity
      field_simp [P]
  have D:HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 q:=by simpa using (hasDerivAt_id q).ofReal_comp
  have U:=((D.const_mul I).const_sub (-1)).add
    (J.ofReal_comp.const_mul (I*(c:ℂ)))
  convert U using 1
  · funext t;rw [actual_omega];rfl
  · push_cast
    ring

#print axioms actual_curve_factor
#print axioms actual_omega_derivative
end AdS5CFT4.Perturbative.GiantFTerm
