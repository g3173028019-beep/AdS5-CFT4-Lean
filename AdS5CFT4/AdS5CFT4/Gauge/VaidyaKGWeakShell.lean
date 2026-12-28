import AdS5CFT4.Gauge.VaidyaKGJump
/-! Independent weak jump coefficient of the characteristic EF
Euler equation. The time divergence of the original radial
momentum carries w[Φ_r]; the distributional Φ_v in radial momentum
carries w[Φ] times radial test derivative. Their genuine compact
radial pairing therefore equals the continuous residual
2w[Φ_r]+w'[Φ]. Actual finite-interval integration by parts and
polynomial interior test detection are proved; no formal product
of two singular distributions is used. -/
noncomputable section
namespace AdS5CFT4.Gauge.VaidyaKG
open Real Set MeasureTheory Filter Metric
open scoped Interval Topology
def jumpResidual (L:ℝ)(J DJ:ℝ→ℝ)(r:ℝ):ℝ:=2*weight L r*DJ r+weightD L r*J r
def jumpPair (L:ℝ)(J DJ χ Dχ:ℝ→ℝ)(a b:ℝ):ℝ:=
  ∫r in a..b,weight L r*DJ r*χ r-weight L r*J r*Dχ r
theorem weak_jump_identity {L a b:ℝ}{J DJ χ Dχ:ℝ→ℝ}(ab:a≤b)
    (JC:ContinuousOn J (Icc a b))(DC:ContinuousOn DJ (Icc a b))
    (TC:ContinuousOn χ (Icc a b))(TD:ContinuousOn Dχ (Icc a b))
    (JD:∀r∈Ioo a b,HasDerivAt J (DJ r) r)
    (TD':∀r∈Ioo a b,HasDerivAt χ (Dχ r) r)
    (zeroa:χ a=0)(zerob:χ b=0):
    jumpPair L J DJ χ Dχ a b=∫r in a..b,jumpResidual L J DJ r*χ r:=by
  let U:=fun r=>weight L r*DJ r*χ r
  let V:=fun r=>weightD L r*J r*χ r
  let W:=fun r=>weight L r*J r*Dχ r
  have C:ContinuousOn (weight L) (Icc a b):=by unfold weight;fun_prop
  have D:ContinuousOn (weightD L) (Icc a b):=by unfold weightD;fun_prop
  have CU:ContinuousOn U (Icc a b):=(C.mul DC).mul TC
  have CV:ContinuousOn V (Icc a b):=(D.mul JC).mul TC
  have CW:ContinuousOn W (Icc a b):=(C.mul JC).mul TD
  have I(f:ℝ→ℝ)(hc:ContinuousOn f (Icc a b)):IntervalIntegrable f volume a b:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ab]
    exact hc
  have K(r:ℝ)(hr:r∈Ioo a b):
      HasDerivAt (fun s=>weight L s*J s*χ s) (U r+V r+W r) r:=by
    apply (((weight_jet L r).fun_mul (JD r hr)).fun_mul (TD' r hr)).congr_deriv
    unfold U V W
    ring
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab ((C.mul JC).mul TC) K
    (((I U CU).add (I V CV)).add (I W CW))
  change (∫r in a..b,U r+V r+W r)=weight L b*J b*χ b-weight L a*J a*χ a at E
  simp only [zeroa,zerob,mul_zero,sub_zero] at E
  rw [
    intervalIntegral.integral_add ((I U CU).add (I V CV)) (I W CW),
    intervalIntegral.integral_add (I U CU) (I V CV)] at E
  have R:(∫r in a..b,jumpResidual L J DJ r*χ r)=
      (∫r in a..b,U r)+(∫r in a..b,U r)+(∫r in a..b,V r):=by
    calc _=∫r in a..b,U r+U r+V r:=by
           apply intervalIntegral.integral_congr
           intro r hr;unfold jumpResidual U V;ring
         _=_:=by rw [intervalIntegral.integral_add ((I U CU).add (I U CU)) (I V CV),
            intervalIntegral.integral_add (I U CU) (I U CU)]
  unfold jumpPair
  change (∫r in a..b,U r-W r)=_
  rw [intervalIntegral.integral_sub (I U CU) (I W CW),R]
  linarith
def compactTest (a b r:ℝ):ℝ:=(r-a)^2*(b-r)^2
def compactTestD (a b r:ℝ):ℝ:=2*(r-a)*(b-r)^2-2*(r-a)^2*(b-r)
theorem compact_test_jet (a b r:ℝ):HasDerivAt (compactTest a b) (compactTestD a b r) r:=by
  unfold compactTest compactTestD
  apply ((((hasDerivAt_id' r).sub_const a).pow 2).fun_mul (((hasDerivAt_id' r).const_sub b).pow 2)).congr_deriv
  simp only [Pi.pow_apply]
  ring
theorem positive_detect {H:ℝ}{R:ℝ→ℝ}(C:ContinuousOn R (Ioi H))
    (Z:∀a b:ℝ,H<a→a<b→(∫r in a..b,R r*compactTest a b r)=0)
    {r:ℝ}(hr:H<r):¬0<R r:=by
  intro Rpos
  have P:ContinuousAt R r:=C.continuousAt (Ioi_mem_nhds hr)
  obtain ⟨δ,δp,B⟩:=Metric.mem_nhds_iff.mp (P.tendsto (Ioi_mem_nhds Rpos))
  let e:=min (δ/2) ((r-H)/2)
  have ep:0<e:=lt_min (by linarith) (by linarith)
  let a:=r-e
  let b:=r+e
  have ha:H<a:=by unfold a e;have E:=min_le_right (δ/2) ((r-H)/2);linarith
  have ab:a<b:=by unfold a b;linarith
  have ar:a<r:=by unfold a;linarith
  have rb:r<b:=by unfold b;linarith
  have Q(x:ℝ)(hx:x∈Icc a b):0<R x:=by
    apply B
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have A:=hx.1
    have K:=hx.2
    have E:e≤δ/2:=min_le_left _ _
    change r-e≤x at A
    change x≤r+e at K
    constructor <;>linarith
  have C':ContinuousOn (fun x=>R x*compactTest a b x) (Icc a b):=
    (C.mono (show Icc a b⊆Ioi H from fun x hx=>ha.trans_le hx.1)).mul (show Continuous (compactTest a b) by unfold compactTest;fun_prop).continuousOn
  have I:0<∫x in a..b,R x*compactTest a b x:=by
    apply intervalIntegral.integral_pos ab C'
    · intro x hx
      exact mul_nonneg (Q x ⟨hx.1.le,hx.2⟩).le (by unfold compactTest;positivity)
    · refine ⟨r,⟨ar.le,rb.le⟩,mul_pos Rpos ?_⟩
      unfold compactTest
      exact mul_pos (sq_pos_of_pos (sub_pos.mpr ar)) (sq_pos_of_pos (sub_pos.mpr rb))
  exact (ne_of_gt I) (Z a b ha ab)
theorem weak_jump_zero {L H:ℝ}{J DJ:ℝ→ℝ}
    (JC:ContinuousOn J (Ioi H))(DC:ContinuousOn DJ (Ioi H))
    (JD:∀r>H,HasDerivAt J (DJ r) r)
    (weak:∀a b:ℝ,H<a→a<b→jumpPair L J DJ (compactTest a b) (compactTestD a b) a b=0):
    ∀r>H,jumpResidual L J DJ r=0:=by
  let R:=jumpResidual L J DJ
  have C:ContinuousOn R (Ioi H):=by unfold R jumpResidual weight weightD;fun_prop
  have E(a b:ℝ)(ha:H<a)(ab:a<b):(∫r in a..b,R r*compactTest a b r)=0:=by
    have M:Icc a b⊆Ioi H:=fun x hx=>ha.trans_le hx.1
    have I:=weak_jump_identity (L:=L) ab.le (JC.mono M) (DC.mono M)
      (show Continuous (compactTest a b) by unfold compactTest;fun_prop).continuousOn
      (show Continuous (compactTestD a b) by unfold compactTestD;fun_prop).continuousOn
      (fun r hr=>JD r (ha.trans hr.1)) (fun r _=>compact_test_jet a b r)
      (by simp [compactTest]) (by simp [compactTest])
    rw [weak a b ha ab] at I
    exact I.symm
  intro r hr
  have P:=positive_detect C E hr
  have N:=positive_detect C.neg (fun a b ha ab=>by
    change (∫x in a..b,(-R x)*compactTest a b x)=0
    simp_rw [neg_mul]
    rw [intervalIntegral.integral_neg,E a b ha ab,neg_zero]) hr
  change ¬0< -R r at N
  exact le_antisymm (le_of_not_gt P) (by linarith)
#print axioms weak_jump_identity
#print axioms weak_jump_zero
end AdS5CFT4.Gauge.VaidyaKG
