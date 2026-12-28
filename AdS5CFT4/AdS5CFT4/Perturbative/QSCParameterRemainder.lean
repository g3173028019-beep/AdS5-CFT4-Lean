import AdS5CFT4.Perturbative.QSCParameterCauchyDivision

/-! Uniformly interior continuation of the actual
divided remainder via Cauchy's formula. This controls
the full remainder near infinity, not only its central
Taylor coefficient. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Transfer
open Complex Set Metric

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem cauchy_divided_value (F G:ℂ → ℂ)(n:ℕ)(R:ℝ)(R0:0<R)
    (H:DifferentiableOn ℂ G (closedBall 0 R))(J:∀w,F w=w^n*G w)
    (z:ℂ)(Z:z∈ball 0 R):
    (∮ w in C(0,R),F w/w^n/(w-z))=(2*(Real.pi:ℂ)*I)*G z:=by
  have A:=H.circleIntegral_sub_inv_smul Z
  rw [smul_eq_mul] at A
  rw [←A]
  apply circleIntegral.integral_congr R0.le
  intro w W
  change F w/w^n/(w-z)=(w-z)⁻¹*G w
  have N:w≠0:=by
    intro N
    have T:0=R:=by simpa [N,mem_sphere] using W
    linarith
  rw [J,mul_div_cancel_left₀ _ (pow_ne_zero _ N),div_eq_mul_inv,mul_comm]

theorem cauchy_remainder_param (F G:E → ℂ → ℂ)(n:ℕ)(R r:ℝ)(R0:0<R)(rR:r<R)
    (HF:ContinuousOn (fun p:E × ℂ => F p.1 p.2) (Set.univ ×ˢ sphere 0 R))
    (HG:∀x,DifferentiableOn ℂ (G x) (closedBall 0 R))
    (J:∀x w,F x w=w^n*G x w):
    ContinuousOn (fun p:E × ℂ => G p.1 p.2) (Set.univ ×ˢ closedBall 0 r):=by
  let K:Set (E × ℂ):=Set.univ ×ˢ closedBall 0 r
  let D:Set ((E × ℂ) × ℂ):=K ×ˢ sphere 0 R
  have KC:IsCompact K:=isCompact_univ.prod (isCompact_closedBall 0 r)
  have FC:ContinuousOn (fun p:(E × ℂ) × ℂ => F p.1.1 p.2) D:=by
    apply HF.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
    intro p P
    exact ⟨Set.mem_univ _,P.2⟩
  have U:ContinuousOn (fun p:(E × ℂ) × ℂ => p.2^n) D:=(continuous_snd.pow n).continuousOn
  have U0:∀p∈D,p.2^n≠0:=by
    intro p P
    apply pow_ne_zero
    intro N
    have T:0=R:=by simpa [N,mem_sphere] using P.2
    linarith
  have V:ContinuousOn (fun p:(E × ℂ) × ℂ => p.2-p.1.2) D:=
    (continuous_snd.sub continuous_fst.snd).continuousOn
  have V0:∀p∈D,p.2-p.1.2≠0:=by
    intro p P H
    have T:p.2=p.1.2:=sub_eq_zero.mp H
    have A:‖p.1.2‖≤r:=by simpa [mem_closedBall,dist_eq_norm] using P.1.2
    have B:‖p.2‖=R:=by simpa [mem_sphere,dist_eq_norm] using P.2
    rw [T] at B
    linarith
  have Z:ContinuousOn (fun p:(E × ℂ) × ℂ => F p.1.1 p.2/p.2^n/(p.2-p.1.2)) D:=
    (FC.div U U0).div V V0
  have C:=compact_circle_param_on KC (fun q:(E × ℂ) => fun w => F q.1 w/w^n/(w-q.2)) R R0.le Z
  let a:ℂ:=2*(Real.pi:ℂ)*I
  have a0:a≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have L:ContinuousOn (fun q:E × ℂ => a⁻¹*(∮ w in C(0,R),F q.1 w/w^n/(w-q.2))) K:=continuous_const.continuousOn.mul C
  apply L.congr
  intro q Q
  have A:‖q.2‖≤r:=by simpa [mem_closedBall,dist_eq_norm] using Q.2
  have B:q.2∈ball (0:ℂ) R:=by rw [mem_ball,dist_eq_norm,sub_zero];exact A.trans_lt rR
  symm
  change a⁻¹*(∮ w in C(0,R),F q.1 w/w^n/(w-q.2))=G q.1 q.2
  rw [cauchy_divided_value _ _ _ _ R0 (HG q.1) (J q.1) _ B]
  change a⁻¹*(a*G q.1 q.2)=_
  rw [←mul_assoc,inv_mul_cancel₀ a0,one_mul]

#print axioms cauchy_remainder_param
end AdS5CFT4.Perturbative.QSC.Transfer
