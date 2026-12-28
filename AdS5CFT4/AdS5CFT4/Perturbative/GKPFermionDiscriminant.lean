import AdS5CFT4.Perturbative.GKPFermionFrequencyJet
import Mathlib.Analysis.Normed.Operator.Prod

/-! True periodic fermion channel at nonzero Euclidean frequency² h.
The explicit physical zero-frequency fundamental matrix F0 with
Wronskian one conjugates the actual perturbation [[0,0],[1,0]]
to A(x) below. The genuine ordered transport for h A, with initial
basis F0(0), therefore gives the original second-order scalar
equation. First derivative of its monodromy trace at h=0 is the
product of the two positive zero-mode integrals. No regulated
determinant or full quantum string energy is inferred. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set MeasureTheory Filter
open scoped Topology Interval
open AdS5CFT4.Perturbative.StringLax.Ordered
set_option backward.isDefEq.respectTransparency false

abbrev Pair:=ℝ×ℝ
def fstL:Pair→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ ℝ
def sndL:Pair→L[ℝ]ℝ:=ContinuousLinearMap.snd ℝ ℝ ℝ

def interaction(p:Modulus)(s x:ℝ):Op Pair:=
  ((-(secondWave p s x*zeroWave p s x)•fstL)+
    ((-((secondWave p s x)^2))•sndL)).prod
  (((zeroWave p s x)^2•fstL)+((zeroWave p s x*secondWave p s x)•sndL))

-- Keep the sign of the square coefficient explicit: -(v²), not (-v)².
theorem interaction_read(p:Modulus)(s x:ℝ)(z:Pair):
    interaction p s x z=
      ( -secondWave p s x*(zeroWave p s x*z.1+secondWave p s x*z.2),
         zeroWave p s x*(zeroWave p s x*z.1+secondWave p s x*z.2)):=by
  unfold interaction fstL sndL
  ext <;> simp [add_apply,smul_apply,smul_eq_mul] <;>ring

theorem interaction_cont(p:Modulus)(s:ℝ):Continuous (interaction p s):=by
  have U:Continuous (zeroWave p s):=continuous_iff_continuousAt.mpr (fun x=>(zero_wave_jet p s x).continuousAt)
  have V:Continuous (secondWave p s):=continuous_iff_continuousAt.mpr (fun x=>(second_wave_jet p s x).continuousAt)
  unfold interaction
  have L:Continuous (fun x:ℝ=> (-(secondWave p s x*zeroWave p s x)•fstL)+
    ((-((secondWave p s x)^2))•sndL)):=(((V.mul U).neg.smul continuous_const).add ((V.pow 2).neg.smul continuous_const))
  have R:Continuous (fun x:ℝ=> ((zeroWave p s x)^2•fstL)+((zeroWave p s x*secondWave p s x)•sndL)):=
    ((U.pow 2).smul continuous_const).add ((U.mul V).smul continuous_const)
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (L.prodMk R)

def transported(p:Modulus)(s h:ℝ)(e:Pair)(x:ℝ):Pair:=T (scaled (interaction p s) h) e x

def physicalPair(p:Modulus)(s x:ℝ)(z:Pair):Pair:=
  (zeroWave p s x*z.1+secondWave p s x*z.2,
   zeroVelocity p s x*z.1+secondVelocity p s x*z.2)

def physicalOrbit(p:Modulus)(s h:ℝ)(e:Pair)(x:ℝ):Pair:=
  physicalPair p s x (transported p s h e x)

theorem interaction_lower_conjugation(p:Modulus)(s x:ℝ)(z:Pair):
    physicalPair p s x (interaction p s x z)=(0,(physicalPair p s x z).1):=by
  rw [interaction_read]
  unfold physicalPair
  ext
  · simp
    ring
  · change zeroVelocity p s x*(-secondWave p s x*(zeroWave p s x*z.1+secondWave p s x*z.2))+
        secondVelocity p s x*(zeroWave p s x*(zeroWave p s x*z.1+secondWave p s x*z.2))=_
    rw [show zeroVelocity p s x*(-secondWave p s x*(zeroWave p s x*z.1+secondWave p s x*z.2))+
        secondVelocity p s x*(zeroWave p s x*(zeroWave p s x*z.1+secondWave p s x*z.2))=
        (zeroWave p s x*secondVelocity p s x-zeroVelocity p s x*secondWave p s x)*
        (zeroWave p s x*z.1+secondWave p s x*z.2) by ring,actual_wronskian,one_mul]

theorem transported_zero(p:Modulus)(s h:ℝ)(e:Pair):transported p s h e 0=e:=
  at_zero _ _

theorem transport_jet(p:Modulus)(s h:ℝ)(e:Pair){x:ℝ}(X:x∈Icc 0 (2*π)):
    HasDerivWithinAt (transported p s h e) (h•interaction p s x (transported p s h e x))
      (Icc 0 (2*π)) x:=by
  have C:Continuous (scaled (interaction p s) h):=by unfold scaled;exact (interaction_cont p s).const_smul h
  exact on_interval C (by positivity [pi_pos]) e X

theorem physical_orbit_jet(p:Modulus){s:ℝ}(S:s^2=1)(h:ℝ)(e:Pair){x:ℝ}(X:x∈Icc 0 (2*π)):
    HasDerivWithinAt (physicalOrbit p s h e)
      ((physicalOrbit p s h e x).2,(fermionV p s x+h)*(physicalOrbit p s h e x).1) (Icc 0 (2*π)) x:=by
  let z:=transported p s h e
  have J:=transport_jet p s h e X
  have F:HasDerivWithinAt (fun y=>(z y).1) ((h•interaction p s x (z x):Pair).1) (Icc 0 (2*π)) x:=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x J
  have D:HasDerivWithinAt (fun y=>(z y).2) ((h•interaction p s x (z x):Pair).2) (Icc 0 (2*π)) x:=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x J
  have A:=(((zero_wave_jet p s x).hasDerivWithinAt.mul F).add ((second_wave_jet p s x).hasDerivWithinAt.mul D))
  have B:=(((zero_wave_second p S x).hasDerivWithinAt.mul F).add ((second_wave_second p S x).hasDerivWithinAt.mul D))
  have Q:=A.prodMk B
  convert Q using 1
  · rfl
  · rw [interaction_read]
    unfold physicalOrbit physicalPair
    change (_,_) = (_,_)
    ext <;> simp [z,smul_eq_mul]
    · ring
    · have W:=actual_wronskian p s x
      nlinarith [congrArg (fun q:ℝ=> h*q*(zeroWave p s x*(transported p s h e x).1+
        secondWave p s x*(transported p s h e x).2)) W]

def traceRead(p:Modulus)(s h:ℝ):ℝ:=
  (transported p s h (1,0) (2*π)).1+
    primitive p s (2*π)*(transported p s h (1,0) (2*π)).2+
    (transported p s h (0,1) (2*π)).2

theorem readout_first(p:Modulus)(s:ℝ):
    HasDerivAt (traceRead p s) (primitive p s (2*π)*∫x in 0..2*π,zeroWave p s x^2) 0:=by
  have H1:=actual_scaled_response (interaction_cont p s) ((1,0):Pair) (x:=2*π) (by positivity [pi_pos])
  have H2:=actual_scaled_response (interaction_cont p s) ((0,1):Pair) (x:=2*π) (by positivity [pi_pos])
  have C1:Continuous (fun x=>interaction p s x (1,0)):= (interaction_cont p s).clm_apply continuous_const
  have C2:Continuous (fun x=>interaction p s x (0,1)):= (interaction_cont p s).clm_apply continuous_const
  have J1:HasDerivAt (fun h=>(transported p s h (1,0) (2*π)).1)
      (∫x in 0..2*π,(interaction p s x (1,0)).1) 0:=by
    have H:HasDerivAt (fun h=>(transported p s h (1,0) (2*π)).1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ) (∫x in 0..2*π,interaction p s x (1,0))) 0:=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 H1
    rwa [←(ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm (C1.intervalIntegrable _ _)] at H
  have J2:HasDerivAt (fun h=>(transported p s h (1,0) (2*π)).2)
      (∫x in 0..2*π,(interaction p s x (1,0)).2) 0:=by
    have H:HasDerivAt (fun h=>(transported p s h (1,0) (2*π)).2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ) (∫x in 0..2*π,interaction p s x (1,0))) 0:=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 H1
    rwa [←(ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm (C1.intervalIntegrable _ _)] at H
  have J3:HasDerivAt (fun h=>(transported p s h (0,1) (2*π)).2)
      (∫x in 0..2*π,(interaction p s x (0,1)).2) 0:=by
    have H:HasDerivAt (fun h=>(transported p s h (0,1) (2*π)).2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ) (∫x in 0..2*π,interaction p s x (0,1))) 0:=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 H2
    rwa [←(ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm (C2.intervalIntegrable _ _)] at H
  convert (J1.add (J2.const_mul (primitive p s (2*π)))).add J3 using 1
  · rfl
  · simp_rw [interaction_read]
    simp
    have U:Continuous (fun x=>zeroWave p s x*secondWave p s x):=
      (continuous_iff_continuousAt.mpr (fun x=>(zero_wave_jet p s x).continuousAt)).mul
        (continuous_iff_continuousAt.mpr (fun x=>(second_wave_jet p s x).continuousAt))
    rw [show (fun x=>secondWave p s x*zeroWave p s x)=fun x=>zeroWave p s x*secondWave p s x by funext x;ring]
    simp_rw [pow_two]
    ring
#print axioms physical_orbit_jet
#print axioms readout_first
end AdS5CFT4.Perturbative.GKP.Lame
