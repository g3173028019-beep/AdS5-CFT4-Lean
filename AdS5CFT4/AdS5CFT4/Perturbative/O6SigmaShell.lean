import AdS5CFT4.Perturbative.O6SigmaFourier

/-! One-loop bosonic Gaussian determinant on a literal finite
worldsheet momentum shell μ≤|p|≤Λ. For q=k²<μ² its five-mode
ratio is positive. The shell integral is a genuine real
radial integral, evaluated by a true elementary primitive;
the derivative at q=0 is not taken through a UV-divergent
integral. The factor 1/2 is the Gaussian log determinant,
2π/(2π)² the planar angular measure. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Sigma
open Real Set Filter MeasureTheory
open scoped Topology

def shellLog(μ Λ q:ℝ):ℝ:=
  (1/(4*π))*(∫p in μ..Λ,p*log ((fourierGram (p^2) q).det/(fourierGram (p^2) 0).det))

def shellPrimitive(q p:ℝ):ℝ:=
  ((p^2-q)*log (p^2-q)-p^2*log (p^2))/2

theorem primitive_p_jet(q p:ℝ)(P:0<p)(Q:q<p^2):
    HasDerivAt (shellPrimitive q) (p*log (1-q/p^2)) p:=by
  have A:0<p^2:=by positivity
  have B:0<p^2-q:=sub_pos.mpr Q
  have S:HasDerivAt (fun z:ℝ=>z^2) (2*p) p:=by
    convert (hasDerivAt_id p).pow 2 using 1 <;>first | rfl | (simp only [id];norm_num)
  have T:=S.sub_const q
  have H:=((T.mul (T.log B.ne')).sub (S.mul (S.log A.ne'))).div_const 2
  unfold shellPrimitive
  convert H using 1
  rw [show 1-q/p^2=(p^2-q)/(p^2) by field_simp [P.ne'] <;>ring,
    Real.log_div B.ne' A.ne']
  field_simp [P.ne',B.ne',A.ne']
  <;>ring

theorem shell_exact {μ Λ q:ℝ}(M:0<μ)(L:μ≤Λ)(Q:q<μ^2):
    shellLog μ Λ q=(shellPrimitive q Λ-shellPrimitive q μ)/π:=by
  unfold shellLog
  have E:(∫p in μ..Λ,p*log ((fourierGram (p^2) q).det/(fourierGram (p^2) 0).det))=
      ∫p in μ..Λ,4*(p*log (1-q/p^2)):=by
    apply intervalIntegral.integral_congr
    intro p P
    have B:p∈Icc μ Λ:=by simpa [uIcc_of_le L] using P
    have C:0<p:=M.trans_le B.1
    have D:q<p^2:=Q.trans_le (pow_le_pow_left₀ M.le B.1 2)
    dsimp only;rw [log_ratio (sq_pos_of_pos C) D];ring
  rw [E,intervalIntegral.integral_const_mul]
  have J:(∫p in μ..Λ,p*log (1-q/p^2))=shellPrimitive q Λ-shellPrimitive q μ:=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro p P
      have B:p∈Icc μ Λ:=by simpa [uIcc_of_le L] using P
      exact primitive_p_jet q p (M.trans_le B.1) (Q.trans_le (pow_le_pow_left₀ M.le B.1 2))
    · apply ContinuousOn.intervalIntegrable_of_Icc L
      have A:ContinuousOn (fun p:ℝ=>1-q/p^2) (Icc μ Λ):=by
        apply continuousOn_const.sub (continuousOn_const.div (continuous_id.pow 2).continuousOn _)
        intro p P;exact pow_ne_zero 2 (M.trans_le P.1).ne'
      apply continuous_id.continuousOn.mul
      apply Real.continuousOn_log.comp A
      intro p P
      have H:0<p:=M.trans_le P.1
      exact (sub_pos.mpr ((div_lt_one (sq_pos_of_pos H)).mpr
        (Q.trans_le (pow_le_pow_left₀ M.le P.1 2)))).ne'
  rw [J]
  ring

theorem primitive_q_jet {p:ℝ}(P:0<p):
    HasDerivAt (fun q=>shellPrimitive q p) (-(log (p^2)+1)/2) 0:=by
  have A:(p^2:ℝ)≠0:=by positivity
  have T:HasDerivAt (fun q:ℝ=>p^2-q) (-1) 0:=
    ((hasDerivAt_id 0).const_sub (p^2))
  have H:=((T.mul (T.log (by simpa using A))).sub_const (p^2*log (p^2))).div_const 2
  unfold shellPrimitive
  convert H using 1
  simp only [sub_zero]
  field_simp [A] <;>ring

theorem true_shell_derivative {μ Λ:ℝ}(M:0<μ)(L:μ≤Λ):
    HasDerivAt (shellLog μ Λ) (-log (Λ/μ)/π) 0:=by
  have P:0<Λ:=M.trans_le L
  have H:=((primitive_q_jet P).sub (primitive_q_jet M)).div_const π
  have C:HasDerivAt (fun q=>(shellPrimitive q Λ-shellPrimitive q μ)/π) (-log (Λ/μ)/π) 0:=by
    convert H using 1
    rw [Real.log_div P.ne' M.ne',Real.log_pow,Real.log_pow]
    push_cast
    ring
  apply C.congr_of_eventuallyEq
  have U:∀ᶠ q:ℝ in 𝓝 0,q<μ^2:=eventually_lt_nhds (sq_pos_of_pos M)
  filter_upwards [U] with q Q
  exact shell_exact M L Q

#print axioms shell_exact
#print axioms true_shell_derivative
end AdS5CFT4.Perturbative.O6Sigma
