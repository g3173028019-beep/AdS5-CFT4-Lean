import AdS5CFT4.Moduli.D3ProbeMixedDet
import AdS5CFT4.Moduli.D3ClusterGradientDictionary
/-! Actual positive local branch of the simultaneous gauge and
scalar D3 DBI. The complete mixed quartic is the result of
rationalizing the original determinant. Physical string
normalization and finite independently measured source charges
are the same as the pure-gradient test; no mixed SYM loop is
presumed from this classical equality. -/
noncomputable section
namespace AdS5CFT4.Moduli.ProbeGrad
open Real Matrix Filter Set Multi
open scoped Topology BigOperators
def mixedInvariant(B C:Mat):ℝ:=(mixedKinetic B C)^2-4*mixedDetQuartic B C
theorem expanded_mixed_invariant(B C:Mat):
    mixedInvariant B C=
      2*(B*B).trace-B.trace^2+B.trace*(C*C).trace-4*(C*C*B).trace+
        (C*C).trace^2/4-4*C.det:=by
  unfold mixedInvariant mixedKinetic mixedDetQuartic
  ring
theorem sqrt_mixed_quartic(B C:Mat){H:ℝ}(Hp:0<H):
    Tendsto (fun s:ℝ=>(1-sqrt (mixedPoly B C (sqrt H*s))+H*mixedKinetic B C*s^2/2)/s^4)
      (𝓝[≠]0) (𝓝 (H^2*mixedInvariant B C/8)):=by
  let A:=H*mixedKinetic B C
  let Q:=H^2*mixedDetQuartic B C
  let Z:=H^3*mixedDetSextic B C
  let D:=H^4*B.det
  let P(s:ℝ):ℝ:=1+A*s^2+Q*s^4+Z*s^6+D*s^8
  have pe(s:ℝ):mixedPoly B C (sqrt H*s)=P s:=by
    unfold mixedPoly P A Q Z D
    rw [mul_pow,mul_pow,mul_pow,mul_pow,
      show sqrt H^4=(sqrt H^2)^2 by ring,show sqrt H^6=(sqrt H^2)^3 by ring,show sqrt H^8=(sqrt H^2)^4 by ring,
      sq_sqrt Hp.le]
    ring
  let R(s:ℝ):ℝ:=1+A*s^2/2+sqrt (P s)
  have pc:Continuous P:=by dsimp [P];fun_prop
  have rc:Continuous R:=by dsimp only [R];fun_prop
  have r0:R 0=2:=by norm_num [R,P]
  let f(s:ℝ):ℝ:=(A^2/4-Q-Z*s^2-D*s^4)/R s
  have fc:ContinuousAt f 0:=
    (show Continuous (fun s:ℝ=>A^2/4-Q-Z*s^2-D*s^4) by fun_prop).continuousAt.div
      rc.continuousAt (by rw [r0];norm_num)
  have f0:f 0=H^2*mixedInvariant B C/8:=by
    unfold f
    rw [r0]
    norm_num
    unfold A Q mixedInvariant
    ring
  rw [←f0]
  have pp:∀ᶠ s in 𝓝 (0:ℝ),0<P s:=pc.continuousAt (Ioi_mem_nhds (by norm_num [P]:0<P 0))
  have rr:∀ᶠ s in 𝓝 (0:ℝ),0<R s:=rc.continuousAt (Ioi_mem_nhds (by rw [r0];norm_num:0<R 0))
  apply fc.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin,pp.filter_mono nhdsWithin_le_nhds,
    rr.filter_mono nhdsWithin_le_nhds] with s hs hp hr
  rw [pe]
  have sn:s≠0:=hs
  have k:(1-sqrt (P s)+A*s^2/2)*R s=(A^2/4-Q-Z*s^2-D*s^4)*s^4:=by
    unfold R
    calc
      _=(1+A*s^2/2)^2-(sqrt (P s))^2:=by ring
      _=_:=by rw [sq_sqrt hp.le];unfold P;ring
  change (A^2/4-Q-Z*s^2-D*s^4)/R s=(1-sqrt (P s)+A*s^2/2)/s^4
  field_simp [sn,hr.ne']
  linarith [k]
def mixedLagrangian(T H s:ℝ)(p:Grad)(F:Mat):ℝ:=T*(H⁻¹-sqrt (-(actualMixedMetric H s p F).det))
theorem actual_mixed_lag {H:ℝ}(Hp:0<H)(T s:ℝ)(p:Grad)(F:Mat)(hf:∀i j,F j i= -F i j):
    mixedLagrangian T H s p F=T/H*(1-sqrt (mixedPoly (gradMixed p) (fieldMixed F) (sqrt H*s))):=by
  rw [mixedLagrangian,actual_mixed_poly Hp s p F hf,Real.sqrt_div' _ (sq_nonneg H),sqrt_sq Hp.le]
  ring
theorem mixed_quartic_limit {H:ℝ}(Hp:0<H)(T:ℝ)(p:Grad)(F:Mat)(hf:∀i j,F j i= -F i j):
    Tendsto (fun s:ℝ=>(mixedLagrangian T H s p F+T*mixedKinetic (gradMixed p) (fieldMixed F)*s^2/2)/s^4)
      (𝓝[≠]0) (𝓝 (T*H*mixedInvariant (gradMixed p) (fieldMixed F)/8)):=by
  have t:=(sqrt_mixed_quartic (gradMixed p) (fieldMixed F) Hp).const_mul (T/H)
  convert t using 2
  · rw [actual_mixed_lag Hp _ _ _ _ hf]
    field_simp [Hp.ne'] <;>ring
  · field_simp [Hp.ne'] <;>ring
theorem flat_subtracted_mixed_quartic {H:ℝ}(Hp:0<H)(T:ℝ)(p:Grad)(F:Mat)(hf:∀i j,F j i= -F i j):
    Tendsto (fun s:ℝ=>(mixedLagrangian T H s p F-mixedLagrangian T 1 s p F)/s^4)
      (𝓝[≠]0) (𝓝 (T*(H-1)*mixedInvariant (gradMixed p) (fieldMixed F)/8)):=by
  have L:=(mixed_quartic_limit Hp T p F hf).sub (mixed_quartic_limit zero_lt_one T p F hf)
  convert L using 2 <;>ring
theorem mixed_invariant_scale(k:ℝ)(p:Grad)(F:Mat):
    mixedInvariant (gradMixed (k • p)) (fieldMixed (k • F))=
      k^4*mixedInvariant (gradMixed p) (fieldMixed F):=by
  rw [gradMixed_scale]
  have e:fieldMixed (k • F)=k • fieldMixed F:=by unfold fieldMixed;rw [Matrix.mul_smul]
  rw [e,expanded_mixed_invariant,expanded_mixed_invariant]
  simp [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.det_smul,Fintype.card_fin,smul_smul,smul_eq_mul]
  ring
theorem finite_stack_mixed_dictionary {K:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)
    (m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix)(reg:∀i,p≠v i)(D:Grad)(F:Mat)(hf:∀i j,F j i= -F i j):
    Tendsto (fun s:ℝ=>(mixedLagrangian (Probe4.tension3 gs α) (probeH gs α m v p) s (stringScale α • D) (stringScale α • F)-
       mixedLagrangian (Probe4.tension3 gs α) 1 s (stringScale α • D) (stringScale α • F))/s^4)
      (𝓝[≠]0) (𝓝 ((∑i:Fin K,(m i:ℝ)/(16*π^2*(rootM p (v i))^4)) *
        mixedInvariant (gradMixed D) (fieldMixed F))) := by
  have hfs:∀i j,(stringScale α • F) j i= -(stringScale α • F) i j:=by
    intro i j;simp [Matrix.smul_apply,hf i j]
  have L:=flat_subtracted_mixed_quartic (probeH_pos gp (α:=α) m v p)
    (Probe4.tension3 gs α) (stringScale α • D) (stringScale α • F) hfs
  convert L using 2
  rw [mixed_invariant_scale,←physical_probe_coeff gp ap m v p reg]
  ring
#print axioms mixed_quartic_limit
#print axioms finite_stack_mixed_dictionary
end AdS5CFT4.Moduli.ProbeGrad
