import AdS5CFT4.Moduli.RenyiRebuiltBFSafe
/-! The actual two-coordinate reduced quadratic form, not just a
separable packet. Extra Euclidean-time and angular derivatives are
positive and may be included as arbitrary nonnegative cost. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real Set Filter MeasureTheory AdS5CFT4.Localization.ReplicaBlackHole
open scoped Topology Interval
def profileForm(m:ℝ)(u:ℝ→ℝ→ℝ)(r s:ℝ):ℝ:=
  sinh s^2*(r^3*f m r*(deriv (fun x=>u x s) r)^2+r*(deriv (u r) s)^2-4*r^3*(u r s)^2)
def radialPart(m:ℝ)(u:ℝ→ℝ→ℝ)(r s:ℝ):ℝ:=
  sinh s^2*radialBare m (fun x=>u x s) r
def angularPart(u:ℝ→ℝ→ℝ)(r s:ℝ):ℝ:=
  r*(sinh s^2*(deriv (u r) s)^2-(sinh s*u r s)^2)
set_option maxHeartbeats 400000 in
theorem arbitrary_safe {q a b c d:ℝ}(qp:0<q)(qs:q≤sqrt 3)(lo:H q<a)(ab:a≤b)(cd:c≤d)
    (u:ℝ→ℝ→ℝ)(reg:∀s,Differentiable ℝ (fun r=>u r s))(ang:∀r,Differentiable ℝ (u r))
    (C:Continuous (fun p:ℝ×ℝ=>u p.1 p.2))
    (Dr:Continuous (fun p:ℝ×ℝ=>deriv (fun r=>u r p.2) p.1))
    (Ds:Continuous (fun p:ℝ×ℝ=>deriv (u p.1) p.2))
    (za:∀s,u a s=0)(zb:∀s,u b s=0)(zc:∀r,u r c=0)(zd:∀r,u r d=0):
    0≤∫r in a..b,∫s in c..d,profileForm (mass (H q)) u r s:=by
  let m:=mass (H q)
  let D:=Icc a b ×ˢ Icc c d
  let S:=fun p:ℝ×ℝ=>sinh p.2
  let U:=fun p:ℝ×ℝ=>u p.1 p.2
  have cs:Continuous S:=continuous_sinh.comp continuous_snd
  have ap:0<a:=(hpos qp).trans lo
  have fco:ContinuousOn (fun p:ℝ×ℝ=>f m p.1) D:=by
    unfold f
    apply (((continuous_fst.pow 2).sub continuous_const).continuousOn.sub (continuousOn_const.div (continuous_fst.pow 2).continuousOn ?_))
    intro p hp;exact pow_ne_zero _ (ap.trans_le hp.1.1).ne'
  have ra:ContinuousOn (fun p:ℝ×ℝ=>radialPart m u p.1 p.2) D:=by
    unfold radialPart radialBare
    exact (cs.pow 2).continuousOn.mul ((((continuous_fst.pow 3).continuousOn.mul fco).mul (Dr.pow 2).continuousOn).add (((continuous_fst.sub ((continuous_fst.pow 3).const_mul 4)).mul (C.pow 2)).continuousOn))
  have ga:Continuous (fun p:ℝ×ℝ=>angularPart u p.1 p.2):=by
    unfold angularPart;exact continuous_fst.mul (((cs.pow 2).mul (Ds.pow 2)).sub ((cs.mul C).pow 2))
  have split(r s:ℝ):profileForm m u r s=radialPart m u r s+angularPart u r s:=by unfold profileForm radialPart radialBare angularPart;ring
  have sub:(uIoc a b ×ˢ uIoc c d)⊆D:=by rw [uIoc_of_le ab,uIoc_of_le cd];exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have radF:IntegrableOn (Function.uncurry (radialPart m u)) (uIoc a b ×ˢ uIoc c d):=
    (ra.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set sub
  have angF:IntegrableOn (Function.uncurry (angularPart u)) (uIoc a b ×ˢ uIoc c d):=
    (ga.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set sub
  have radPos:0≤∫r in a..b,∫s in c..d,radialPart m u r s:=by
    rw [intervalIntegral_intervalIntegral_swap radF]
    apply intervalIntegral.integral_nonneg cd;intro s hs
    unfold radialPart
    rw [intervalIntegral.integral_const_mul]
    exact mul_nonneg (sq_nonneg _) (radial_safe qp qs lo ab (fun r=>u r s) (reg s)
      (Dr.comp (continuous_id.prodMk continuous_const)) (za s) (zb s))
  have angPos:0≤∫r in a..b,∫s in c..d,angularPart u r s:=by
    apply intervalIntegral.integral_nonneg ab;intro r hr
    unfold angularPart
    have I:IntervalIntegrable (fun s=>sinh s^2*deriv (u r) s^2) volume c d:=
      ((continuous_sinh.pow 2).mul (((Ds.comp (continuous_const.prodMk continuous_id))).pow 2)).intervalIntegrable _ _
    have J:IntervalIntegrable (fun s=>(sinh s*u r s)^2) volume c d:=
      ((continuous_sinh.mul (C.comp (continuous_const.prodMk continuous_id))).pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub I J]
    exact mul_nonneg (ap.trans_le hr.1).le (sub_nonneg.mpr (angular_hardy cd (u r) (ang r) (Ds.comp (continuous_const.prodMk continuous_id)) (zc r) (zd r)))
  let μ:=volume.restrict (Ioc a b)
  let ν:=volume.restrict (Ioc c d)
  have rr:Integrable (Function.uncurry (radialPart m u)) (μ.prod ν):=by
    rw [IntegrableOn,Measure.volume_eq_prod,uIoc_of_le ab,uIoc_of_le cd,←Measure.prod_restrict] at radF
    exact radF
  have gg:Integrable (Function.uncurry (angularPart u)) (μ.prod ν):=by
    rw [IntegrableOn,Measure.volume_eq_prod,uIoc_of_le ab,uIoc_of_le cd,←Measure.prod_restrict] at angF
    exact angF
  have j:(∫r in a..b,∫s in c..d,radialPart m u r s+angularPart u r s)=
      (∫r in a..b,∫s in c..d,radialPart m u r s)+(∫r in a..b,∫s in c..d,angularPart u r s):=by
    rw [intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le ab]
    simp_rw [intervalIntegral.integral_of_le cd]
    have h:=integral_integral_add rr gg
    change (∫r in Ioc a b,∫s in Ioc c d,radialPart m u r s+angularPart u r s)=
      (∫r in Ioc a b,∫s in Ioc c d,radialPart m u r s)+(∫r in Ioc a b,∫s in Ioc c d,angularPart u r s) at h
    exact h
  change 0≤∫r in a..b,∫s in c..d,profileForm m u r s
  simp_rw [split]
  rw [j];exact add_nonneg radPos angPos
#print axioms arbitrary_safe
end AdS5CFT4.Moduli.RenyiRebuilt
