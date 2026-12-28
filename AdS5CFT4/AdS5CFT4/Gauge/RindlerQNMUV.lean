import AdS5CFT4.Gauge.RindlerQMNHorizon
/-! Normalizable Δ>2 boundary branch of the actual terminated mode.
The weighted radial limit has a nonzero coefficient, proved by the
reflected Gauss equation: otherwise the true recurrence at x=1
kills the entire polynomial, contradicting its fixed horizon value.
Together with the actual ingoing EF profile this gives a genuine
selected QNM family, not a completeness/classification theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real Complex Filter Set Polynomial
open scoped Topology Polynomial
open AdS5CFT4.Gauge.ROptics (gauss gauss_reflect euler)
theorem reflected_coeff_zero {a b c:ℂ}{P:ℂ[X]}(E:gauss a b c P=0)
    (Z:P.coeff 0=0)(N:∀k:ℕ,(k:ℂ)+c≠0):P=0:=by
  have G(k:ℕ):P.coeff k=0:=by
    induction k with
    | zero=>exact Z
    | succ k ih=>
      have D:=congrArg (fun p:ℂ[X]=>p.coeff k) E
      simp only [gauss,coeff_sub,generic_euler_coeff,coeff_derivative,ih,mul_zero,sub_zero,Polynomial.coeff_zero] at D
      exact (mul_eq_zero.mp ((mul_eq_zero.mp D).resolve_left (N k))).resolve_right (by exact_mod_cast Nat.succ_ne_zero k)
  ext k;simpa using G k
theorem reflected_nonres(n:ℕ){Δ:ℝ}(D:2<Δ)(ν:ℝ)(k:ℕ):
    (k:ℂ)+(1-(n:ℂ)+qb n ν-qc n Δ ν)≠0:=by
  intro H
  have E:=congrArg Complex.re H
  simp [qb,qc,Complex.mul_re,Complex.mul_im] at E
  linarith [show 0≤(k:ℝ) by positivity]
theorem uv_coefficient_nonzero(n:ℕ){Δ ν:ℝ}(D:2<Δ)(H:ν≠0):(qP n Δ ν).eval 1≠0:=by
  intro Z
  have A:=genuine_gauss_polynomial n (qb n ν) (qc n Δ ν) (q_nonresonance n Δ H)
  have B:=gauss_reflect A
  have E:((qP n Δ ν).comp (1-X)).coeff 0=0:=by rw [coeff_zero_eq_eval_zero,eval_comp];simpa using Z
  have C:=reflected_coeff_zero B E (reflected_nonres n D ν)
  have F:=congrArg (fun p:ℂ[X]=>p.eval 1) C
  simp only [eval_comp,eval_sub,eval_one,eval_X,sub_self,eval_zero] at F
  rw [gauss_poly_value_zero] at F
  exact one_ne_zero F
theorem exact_UV_profile {L r:ℝ}(lp:0<L)(rp:L<r)(n:ℕ)(Δ ν:ℝ):
    Complex.exp ((Δ:ℂ)*(Real.log (r/L):ℂ))*(qRadial L lp n Δ ν).R r=
      Complex.exp (qA n Δ ν*(Real.log (compact L r):ℂ))*(qP n Δ ν).eval (compact L r:ℂ):=by
  unfold qRadial liftMode qCompact factoredMode factored powerFactor qB
  simp only
  rw [←mul_assoc,←Complex.exp_add,complementary_log lp rp,
    Real.log_div (lp.trans rp).ne' lp.ne',Real.log_div lp.ne' (lp.trans rp).ne']
  push_cast
  congr 2
  ring
theorem compact_at_infinity(L:ℝ):Tendsto (compact L) atTop (𝓝 1):=by
  have T:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  have S:=(T.pow 2).const_mul (L^2)
  norm_num at S
  unfold compact
  simpa only [div_eq_mul_inv,inv_pow,sub_zero] using tendsto_const_nhds.sub S
theorem normalizable_UV {L:ℝ}(lp:0<L)(n:ℕ)(Δ ν:ℝ):
    Tendsto (fun r=>Complex.exp ((Δ:ℂ)*(Real.log (r/L):ℂ))*(qRadial L lp n Δ ν).R r)
      atTop (𝓝 ((qP n Δ ν).eval 1)):=by
  have C:ContinuousAt (fun x:ℝ=>Complex.exp (qA n Δ ν*(Real.log x:ℂ))*(qP n Δ ν).eval (x:ℂ)) 1:=by
    have J:=((Real.hasDerivAt_log one_ne_zero).ofReal_comp.const_mul (qA n Δ ν)).cexp.continuousAt
    exact J.mul (poly_eval_jet (qP n Δ ν) 1).continuousAt
  have A:=C.tendsto.comp (compact_at_infinity L)
  simp only [Real.log_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,Complex.ofReal_one] at A
  apply A.congr'
  filter_upwards [eventually_gt_atTop L] with r rp
  exact (exact_UV_profile lp rp n Δ ν).symm
theorem normalizable_nonzero {L:ℝ}(lp:0<L)(n:ℕ){Δ ν:ℝ}(D:2<Δ)(H:ν≠0):
    Tendsto (fun r=>Complex.exp ((Δ:ℂ)*(Real.log (r/L):ℂ))*(qRadial L lp n Δ ν).R r)
      atTop (𝓝 ((qP n Δ ν).eval 1)) ∧ (qP n Δ ν).eval 1≠0:=
  ⟨normalizable_UV lp n Δ ν,uv_coefficient_nonzero n D H⟩
theorem selected_actual_QNM {L:ℝ}(lp:0<L)(n:ℕ){Δ ν:ℝ}(D:2<Δ)(H:ν≠0):
    (∀q:Idx→ℝ,L<q 1 → originalEL L (qOmega n Δ ν/(L:ℂ)) ν (Δ*(Δ-4)/L^2) (qRadial L lp n Δ ν).R q=0) ∧
    (Tendsto (fun r=>Complex.exp (I*(qOmega n Δ ν/(L:ℂ))*(tortoise L r:ℂ))*(qRadial L lp n Δ ν).R r) (𝓝[>] L)
      (𝓝 (regularEF L n Δ ν L)) ∧ regularEF L n Δ ν L≠0) ∧
    (Tendsto (fun r=>Complex.exp ((Δ:ℂ)*(Real.log (r/L):ℂ))*(qRadial L lp n Δ ν).R r)
      atTop (𝓝 ((qP n Δ ν).eval 1)) ∧ (qP n Δ ν).eval 1≠0):=
  ⟨fun q hp=>original_qnm_solution lp n Δ H q hp,
    ⟨(genuine_ingoing lp n Δ ν).1,(genuine_ingoing lp n Δ ν).2.1⟩,normalizable_nonzero lp n D H⟩
#print axioms selected_actual_QNM
#print axioms normalizable_nonzero
end AdS5CFT4.Gauge.Rindler
