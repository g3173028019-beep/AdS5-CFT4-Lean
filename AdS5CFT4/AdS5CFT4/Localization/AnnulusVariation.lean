import AdS5CFT4.Localization.AnnulusSaddle
import AdS5CFT4.Localization.BaryonStringVariation
/-! # Genuine fixed-turn-chart rotational variation of the annulus
Reuse only the common scalar convexity proof for the graph length
(no baryon source, tension, or color physics). In the monotone θ(u)
chart, the y-coordinate is cyclic, and the actual conserved
momentum obtained from the induced metric is its supporting
linear functional. Thus on every finite interval away from the
endpoint singularities, the actual half annulus minimizes the
area over every continuous transverse y slope with the same
endpoint displacement. This is not a statement about arbitrary
turn depths, disconnected topologies, or non-rotational modes.
-/
open Real Set MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.AnnulusVariation
open AnnulusGeometry AnnulusSaddle
theorem scaled_norm {a:ℝ}(A:0 < a)(b:ℝ):
    a*sqrt (1+(b/a)^2)=sqrt (b^2+a^2):=by
  apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  field_simp [A.ne'] <;>ring
theorem supporting {a c:ℝ}(A:0 < a)(C:0≤c)(p q:ℝ):
    c*sqrt (p^2+a^2)+c*p/sqrt (p^2+a^2)*(q-p)≤c*sqrt (q^2+a^2):=by
  have H:=mul_le_mul_of_nonneg_left (BaryonStringVariation.supporting (p/a) (q/a)) (mul_nonneg C A.le)
  have P:sqrt (1+(p/a)^2)≠0:=by positivity
  have Q:sqrt (p^2+a^2)≠0:=by positivity
  have E:(c*a)*(sqrt (1+(p/a)^2)+p/a/sqrt (1+(p/a)^2)*(q/a-p/a))=
      c*sqrt (p^2+a^2)+c*p/sqrt (p^2+a^2)*(q-p):=by
    have S:=scaled_norm A p
    rw [←S]
    field_simp [A.ne',P] <;>ring
  rw [E,show c*a*sqrt (1+(q/a)^2)=c*sqrt (q^2+a^2) by rw [mul_assoc,scaled_norm A q]] at H
  exact H
theorem calibrated {s u:ℝ}(S:s∈Ioo (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1)(w:ℝ):
    f (θ s u)*sqrt ((yvel s u)^2+(θvel s u)^2)+kappa s*(w-yvel s u)≤
      f (θ s u)*sqrt (w^2+(θvel s u)^2):=by
  have A:0 < θvel s u:=by unfold θvel;exact div_pos S.1 (sqrt_pos.2 (Apos S ⟨U.1.le,U.2.le⟩))
  have C:0≤f (θ s u):=by rw [f_exact S U];positivity
  have H:=supporting A C (yvel s u) w
  rw [first_integral S U] at H
  exact H
def trial(s:ℝ)(w:ℝ→ℝ)(u:ℝ):ℝ:=f (θ s u)*sqrt ((w u)^2+(θvel s u)^2)
theorem trial_cont {s a b:ℝ}(S:s∈Ioo (0:ℝ) 1)(A:0 < a)(B:b < 1)(w:ℝ→ℝ)
    (W:ContinuousOn w (Icc a b)):ContinuousOn (trial s w) (Icc a b):=by
  intro u U
  have T:u∈Ioo (0:ℝ) 1:=⟨A.trans_le U.1,U.2.trans_lt B⟩
  have P:=angles S T
  have E:=Apos S ⟨T.1.le,T.2.le⟩
  have D:ContinuousAt (θ s) u:=(theta_D S T).continuousAt
  have V:ContinuousAt (θvel s) u:=by unfold θvel AnnulusSaddle.A;fun_prop (disch:=exact (sqrt_pos.2 E).ne')
  have W0:=W u U
  unfold trial f
  have DC:ContinuousWithinAt (θ s) (Icc a b) u:=D.continuousWithinAt
  have VC:ContinuousWithinAt (θvel s) (Icc a b) u:=V.continuousWithinAt
  have SC:ContinuousWithinAt (fun u ↦sin (θ s u)) (Icc a b) u:=
    continuous_sin.continuousAt.comp_continuousWithinAt DC
  have CC:ContinuousWithinAt (fun u ↦cos (θ s u)) (Icc a b) u:=
    continuous_cos.continuousAt.comp_continuousWithinAt DC
  have L:ContinuousWithinAt (fun u ↦sqrt ((w u)^2+(θvel s u)^2)) (Icc a b) u:=
    continuous_sqrt.continuousAt.comp_continuousWithinAt ((W0.pow 2).add (VC.pow 2))
  exact (CC.div (SC.pow 2)
    (pow_ne_zero _ (sin_pos_of_pos_of_lt_pi P.1 (by linarith [pi_pos,P.2])).ne')).mul L
theorem finite_min {s a b:ℝ}(S:s∈Ioo (0:ℝ) 1)(A:0<a)(B:b<1)(E:a≤b)
    (w:ℝ→ℝ)(W:ContinuousOn w (Icc a b))(H:(∫u in a..b,w u)=∫u in a..b,yvel s u):
    (∫u in a..b,trial s (yvel s) u)≤∫u in a..b,trial s w u:=by
  have Y:ContinuousOn (yvel s) (Icc a b):=fun u U ↦(ycont S ⟨(A.trans_le U.1).le,U.2.trans_lt B⟩).continuousWithinAt
  have I:IntervalIntegrable (trial s (yvel s)) volume a b:=ContinuousOn.intervalIntegrable_of_Icc E (trial_cont S A B _ Y)
  have J:IntervalIntegrable (trial s w) volume a b:=ContinuousOn.intervalIntegrable_of_Icc E (trial_cont S A B _ W)
  have WY:IntervalIntegrable w volume a b:=ContinuousOn.intervalIntegrable_of_Icc E W
  have YY:IntervalIntegrable (yvel s) volume a b:=ContinuousOn.intervalIntegrable_of_Icc E Y
  have K:=intervalIntegral.integral_mono_on E (I.add ((WY.sub YY).const_mul (kappa s))) J
    (fun u U ↦calibrated S ⟨A.trans_le U.1,U.2.trans_lt B⟩ (w u))
  rw [intervalIntegral.integral_add I ((WY.sub YY).const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_sub WY YY,H,sub_self,mul_zero,add_zero] at K
  exact K
#print axioms calibrated
#print axioms finite_min
end AdS5CFT4.Localization.AnnulusVariation
