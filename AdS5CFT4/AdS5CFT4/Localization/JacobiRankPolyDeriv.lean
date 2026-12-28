import AdS5CFT4.Localization.JacobiRankCertificate
/-! # Genuine coefficientwise t-derivative calculus for finite polynomial families
All operations are finite polynomial convolutions, and each assertion is
an ordinary HasDerivAt of real coefficient functions. This avoids assuming
commutation of arbitrary mixed infinite jets.
-/
noncomputable section
open Real Polynomial Finset
namespace AdS5CFT4.Localization.JacobiRank

def PD(f:ℝ→ℝ[X])(g:ℝ[X])(t:ℝ):Prop:=∀k:ℕ,HasDerivAt (fun x↦(f x).coeff k) (g.coeff k) t

theorem pd_const(p:ℝ[X])(t:ℝ):PD (fun _↦p) 0 t:=by
  intro k
  simpa using hasDerivAt_const t (p.coeff k)

theorem pd_C(f:ℝ→ℝ)(v t:ℝ)(D:HasDerivAt f v t):PD (fun x↦C (f x)) (C v) t:=by
  intro k
  cases k with
  | zero=>simpa using D
  | succ k=>simpa using hasDerivAt_const t (0:ℝ)

theorem pd_add{f g:ℝ→ℝ[X]}{u v:ℝ[X]}{t:ℝ}(D:PD f u t)(E:PD g v t):
    PD (fun x↦f x+g x) (u+v) t:=by
  intro k
  simpa only [coeff_add] using (D k).fun_add (E k)

theorem pd_mul{f g:ℝ→ℝ[X]}{u v:ℝ[X]}{t:ℝ}(D:PD f u t)(E:PD g v t):
    PD (fun x↦f x*g x) (u*g t+f t*v) t:=by
  intro k
  simp only [coeff_mul,coeff_add]
  have A(i:ℕ×ℕ):HasDerivAt (fun x:ℝ↦(f x).coeff i.1*(g x).coeff i.2)
    (u.coeff i.1*(g t).coeff i.2+(f t).coeff i.1*v.coeff i.2) t:=
    (D i.1).mul (E i.2)
  simpa only [sum_add_distrib] using HasDerivAt.fun_sum (u:=antidiagonal k) (fun i _↦A i)

theorem pd_pow{f:ℝ→ℝ[X]}{u:ℝ[X]}{t:ℝ}(D:PD f u t)(n:ℕ):
    PD (fun x↦(f x)^(n+1)) (C (n+1:ℝ)*(f t)^n*u) t:=by
  induction n with
  | zero=>simpa using D
  | succ n ih=>
    have A:=pd_mul ih D
    have E:(fun x:ℝ↦(f x)^(n+1+1))=(fun x↦(f x)^(n+1)*f x):=by funext x;rw [pow_succ]
    rw [E]
    convert A using 1
    apply Polynomial.funext
    intro x
    simp only [eval_mul,eval_pow,eval_C,eval_add,pow_succ,Nat.cast_succ]
    ring

theorem A_deriv(N t:ℝ):HasDerivAt (A N) (At N t) t:=by
  unfold A At
  have H:=((hasDerivAt_id' t).pow 2).const_mul 3 |>.add ((hasDerivAt_id' t).const_mul (8*N)) |>.sub_const 3
  apply ((hasDerivAt_id' t).mul H).congr_deriv
  simp only [Pi.add_apply,Pi.pow_apply]
  ring
theorem At_deriv(N t:ℝ):HasDerivAt (At N) (Att N t) t:=by
  unfold At Att
  apply (((hasDerivAt_id' t).pow 2).const_mul 9 |>.add ((hasDerivAt_id' t).const_mul (16*N)) |>.sub_const 3).congr_deriv
  ring
theorem B_deriv(N t:ℝ):HasDerivAt (B N) (Bt N t) t:=by
  unfold B Bt
  have H:=((hasDerivAt_id' t).pow 2).const_mul 3 |>.sub ((hasDerivAt_id' t).const_mul (8*N)) |>.sub_const 3
  apply (((hasDerivAt_id' t).pow 2).mul H).congr_deriv
  simp only [Pi.sub_apply,Pi.pow_apply]
  ring
theorem Bt_deriv(N t:ℝ):HasDerivAt (Bt N) (Btt N t) t:=by
  unfold Bt Btt
  apply ((((hasDerivAt_id' t).pow 3).const_mul 12).sub (((hasDerivAt_id' t).pow 2).const_mul (24*N)) |>.sub ((hasDerivAt_id' t).const_mul 6)).congr_deriv
  ring

theorem P_deriv(t:ℝ):PD P (Pt t) t:=by
  unfold P Pt
  have D:HasDerivAt (fun x:ℝ↦x^2) (2*t) t:=by convert (hasDerivAt_id' t).pow 2 using 1 <;>ring
  have H:=pd_mul (pd_const (1+X) t) (pd_add (pd_const X t) (pd_C _ _ _ D))
  convert H using 1
  simp
  ring

theorem Pt_deriv(t:ℝ):PD Pt Ptt t:=by
  unfold Pt Ptt
  have D:HasDerivAt (fun x:ℝ↦2*x) 2 t:=by simpa using (hasDerivAt_id' t).const_mul 2
  simpa using pd_mul (pd_C _ _ _ D) (pd_const (1+X) t)

theorem V_deriv(N t:ℝ):PD (V N) (Vt N t) t:=by
  unfold V Vt
  have H:=pd_mul (pd_const (C (N*(N-1)/2)*(1+X)^3) t)
    (pd_add (pd_mul (pd_C _ _ _ (A_deriv N t)) (pd_const X t)) (pd_C _ _ _ (B_deriv N t)))
  simpa using H

theorem Vt_deriv(N t:ℝ):PD (Vt N) (Vtt N t) t:=by
  unfold Vt Vtt
  have H:=pd_mul (pd_const (C (N*(N-1)/2)*(1+X)^3) t)
    (pd_add (pd_mul (pd_C _ _ _ (At_deriv N t)) (pd_const X t)) (pd_C _ _ _ (Bt_deriv N t)))
  simpa using H

#print axioms pd_mul
#print axioms pd_pow
#print axioms V_deriv
end AdS5CFT4.Localization.JacobiRank
