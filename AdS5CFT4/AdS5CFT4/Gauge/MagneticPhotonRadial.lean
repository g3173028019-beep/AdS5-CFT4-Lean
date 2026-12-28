import AdS5CFT4.Gauge.MagneticPhotonResolvent
/-! Exact first-order flux representation of the genuine
two-parameter regular transverse black D3 solution. Differentiate
the original improper-but-local finite x>0 integrals, not an
asymptotic polynomial in the boundary momentum. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticPhoton
open Complex Filter Set MeasureTheory
open BulkSound (S extn ext_val ext_cont primitive_exact right_integral rightOp)
open ShearVolterra (Seg)
open scoped Topology

def A(z:Par)(x:ℝ):ℂ:=1-∫t in x..1,extn (slope z) t
def g(z:Par)(x:ℝ):ℂ:=(z.1*extn (slope z) x+z.2*A z x)/(x:ℂ)
def flux(z:Par)(x:ℝ):ℂ:=z.1+∫t in x..1,g z t
def h(x:ℝ):ℝ:=1-x^4

theorem A_profile(z:Par)(x:Seg):A z x=profile z x:=by
  unfold A profile
  change 1-(∫t in (x:ℝ)..1,extn (slope z) t)=1+BulkSound.primitive (slope z) x
  rw [primitive_exact];ring

theorem A_jet(z:Par)(x:ℝ):HasDerivAt (A z) (extn (slope z) x) x:=by
  have C:=ext_cont (slope z)
  have D:=intervalIntegral.integral_hasDerivAt_left (a:=x) (b:=1)
    (C.intervalIntegrable _ _) (C.stronglyMeasurableAtFilter ..) C.continuousAt
  unfold A
  exact ((hasDerivAt_const x (1:ℂ)).sub D).congr_deriv (by ring)

theorem g_integrable(z:Par){x:ℝ}(xp:0<x)(x1:x≤1):
    IntervalIntegrable (g z) volume x 1:=by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [uIcc_of_le x1] at ht
  have C:Continuous (A z):=continuous_iff_continuousAt.mpr (fun x=>(A_jet z x).continuousAt)
  exact (((ext_cont (slope z)).continuousAt.const_mul z.1).add
    (C.continuousAt.const_mul z.2)).div continuous_ofReal.continuousAt
      (ofReal_ne_zero.mpr (xp.trans_le ht.1).ne') |>.continuousWithinAt

theorem flux_jet(z:Par){x:ℝ}(xp:0<x)(x1:x≤1):
    HasDerivAt (flux z) (-g z x) x:=by
  have C:Continuous (A z):=continuous_iff_continuousAt.mpr (fun x=>(A_jet z x).continuousAt)
  have N:Continuous (fun t=>z.1*extn (slope z) t+z.2*A z t):=
    ((ext_cont (slope z)).const_mul _).add (C.const_mul _)
  have M:Measurable (g z):=N.measurable.div continuous_ofReal.measurable
  exact (intervalIntegral.integral_hasDerivAt_left (g_integrable z xp x1)
    M.stronglyMeasurable.stronglyMeasurableAtFilter
    (N.continuousAt.div continuous_ofReal.continuousAt (ofReal_ne_zero.mpr xp.ne'))).const_add _

set_option maxHeartbeats 500000 in
theorem radial_identity {z:Par}(G:good z)(x:Seg)(xp:0<(x:ℝ)):
    (h x:ℂ)*extn (slope z) x=z.1*A z x-(x:ℂ)*flux z x:=by
  have D:=congrArg (fun S:S=>S x) (fixed G)
  let X:ℂ:=(x:ℝ)
  let b:ℂ:=(1+X)*(1+X^2)
  let W:=slope z
  let R0:=rightOp 0 W x
  let R1:=RadialRatio.op 1 W x
  let RA:=RadialRatio.op 1 (profile z) x
  change W x=z.1*b⁻¹+z.1*(-(b⁻¹*(R0+R1)))+z.2*(-(b⁻¹*RA)) at D
  have bn:b≠0:=by
    dsimp only [b,X]
    exact_mod_cast mul_ne_zero (show 1+(x:ℝ)≠0 by linarith [x.property.1])
      (show 1+(x:ℝ)^2≠0 by positivity)
  have E:b*W x=z.1*(1-R0-R1)-z.2*RA:=by rw [D];field_simp [bn];ring
  have R:=right_integral 0 W x
  simp only [pow_zero,one_mul] at R
  have Rw:(1-X)*R1=X*∫t in (x:ℝ)..1,extn W t/(t:ℂ):=by
    simpa only [pow_one] using RadialRatio.genuine 1 W x xp
  have Rap0:(1-X)*RA=X*∫t in (x:ℝ)..1,extn (profile z) t/(t:ℂ):=by
    simpa only [pow_one] using RadialRatio.genuine 1 (profile z) x xp
  have RapInt:(∫t in (x:ℝ)..1,extn (profile z) t/(t:ℂ))=
      ∫t in (x:ℝ)..1,A z t/(t:ℂ):=by
    apply intervalIntegral.integral_congr
    intro t ht
    have tt:t∈Icc (0:ℝ) 1:=by
      rw [uIcc_of_le x.property.2] at ht
      exact ⟨x.property.1.trans ht.1,ht.2⟩
    let u:Seg:=⟨t,tt⟩
    change extn (profile z) (u:ℝ)/(t:ℂ)=A z (u:ℝ)/(t:ℂ)
    rw [A_profile,ext_val]
  have Rap:(1-X)*RA=X*∫t in (x:ℝ)..1,A z t/(t:ℂ):=RapInt ▸ Rap0
  have IA:IntervalIntegrable (fun t=>A z t/(t:ℂ)) volume (x:ℝ) 1:=by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le x.property.2] at ht
    exact ((A_jet z t).continuousAt.div continuous_ofReal.continuousAt
      (ofReal_ne_zero.mpr (xp.trans_le ht.1).ne')).continuousWithinAt
  have IW:IntervalIntegrable (fun t=>extn W t/(t:ℂ)) volume (x:ℝ) 1:=by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le x.property.2] at ht
    exact ((ext_cont W).continuousAt.div continuous_ofReal.continuousAt
      (ofReal_ne_zero.mpr (xp.trans_le ht.1).ne')).continuousWithinAt
  have I:(∫t in (x:ℝ)..1,g z t)=z.1*(∫t in (x:ℝ)..1,extn W t/(t:ℂ))+
      z.2*(∫t in (x:ℝ)..1,A z t/(t:ℂ)):=by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_add (IW.const_mul _) (IA.const_mul _)]
    apply intervalIntegral.integral_congr
    intro t ht
    unfold g;ring
  rw [ext_val,A,flux,I]
  unfold h
  push_cast
  change (1-X^4)*W x=z.1*(1-_)-X*(z.1+_)
  change (1-X)*R0=_ at R
  linear_combination (1-X)*E-z.1*R-z.1*Rw-z.2*Rap

theorem actual_UV_slope {z:Par}(G:good z):extn (slope z) 0=z.1*A z 0:=by
  let x:=VectorShear.zero
  let W:=slope z
  have D:=congrArg (fun X:S=>X x) (fixed G)
  have R (V:S):RadialRatio.op 1 V x=0:=by
    change (∫t in (0:ℝ)..1,RadialRatio.kernel 1 V x t)=0
    simp [RadialRatio.kernel,x,VectorShear.zero]
  have A0:=right_integral 0 W x
  simp only [pow_zero,one_mul] at A0
  change W x=z.1*invB x+z.1*(-(invB x*(rightOp 0 W x+RadialRatio.op 1 W x)))+
    z.2*(-(invB x*RadialRatio.op 1 (profile z) x)) at D
  change extn W (x:ℝ)=z.1*A z (x:ℝ)
  rw [ext_val,D,R,R]
  unfold A
  rw [←A0]
  simp [invB,x,VectorShear.zero] <;>ring

#print axioms A_jet
#print axioms flux_jet
#print axioms radial_identity
#print axioms actual_UV_slope
end AdS5CFT4.Gauge.MagneticPhoton
