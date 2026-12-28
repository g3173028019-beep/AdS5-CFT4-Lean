import AdS5CFT4.Gauge.RNVectorResolvent

/-! # Recover the original charged vector radial equation from the fixed point
Y is the horizon-normalized screened field; Z is its auxiliary flux.
Their integral identity is pointwise on the whole punctured closed
exterior. The only singular integral is explicitly logarithmic at x=0. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVector.Hot
open Complex Set Filter MeasureTheory
open BulkSound (S extn ext_cont ext_val right_integral primitive_exact)
open ShearVolterra (Seg)
open scoped Topology
def Y (p:Params) (l:ℂ) (x:ℝ):=1-∫t in x..1,extn (slope p l) t
def wtS (p:Params) (l:ℂ):S:=uMap p^2*slope p l
def g (p:Params) (l:ℂ) (x:ℝ):=extn (wtS p l) x/(x:ℂ)
def Z (p:Params) (l:ℂ) (x:ℝ):=(U p 1:ℂ)^2+∫t in x..1,g p l t
def A (p:Params) (l:ℂ) (x:ℝ):=(U p x:ℂ)*Y p l x
def K (p:Params) (l:ℂ) (x:ℝ):=(-2*beta p*h p x:ℝ)*Y p l x-l*Z p l x/(U p x:ℂ)
theorem valueA (p:Params) (l:ℂ) (x:Seg):A p l x=profile p l x:=by
  change (U p x:ℂ)*(1-_)=(U p x:ℂ)*(1+BulkSound.primitive (slope p l) x)
  rw [primitive_exact];ring
theorem dY (p:Params) (l:ℂ) (x:ℝ):HasDerivAt (Y p l) (extn (slope p l) x) x:=by
  have c:=ext_cont (slope p l)
  have d:=intervalIntegral.integral_hasDerivAt_left (a:=x) (b:=1) (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter ..) c.continuousAt
  apply ((hasDerivAt_const x (1:ℂ)).sub d).congr_deriv;ring
theorem dZ (p:Params) (l:ℂ) {x:ℝ} (px:0<x) (p1:x≤1):
    HasDerivAt (Z p l) (-(g p l x)) x:=by
  have m:Measurable (g p l):=(ext_cont _).measurable.div continuous_ofReal.measurable
  have c (t:ℝ) (pt:0<t):ContinuousAt (g p l) t:=(ext_cont _).continuousAt.div continuous_ofReal.continuousAt (ofReal_ne_zero.mpr pt.ne')
  have it:IntervalIntegrable (g p l) volume x 1:=by
    apply ContinuousOn.intervalIntegrable;intro t ht;rw [uIcc_of_le p1] at ht;exact (c t (px.trans_le ht.1)).continuousWithinAt
  exact (intervalIntegral.integral_hasDerivAt_left it m.stronglyMeasurable.stronglyMeasurableAtFilter (c x px)).const_add _
theorem init (p:Params) (l:ℂ):Y p l 1=1 ∧ Z p l 1=(U p 1:ℂ)^2:=by simp [Y,Z]
theorem g_val (p:Params) (l:ℂ) (x:Seg):g p l x=(U p x:ℂ)^2*extn (slope p l) x/(x:ℂ):=by
  unfold g;rw [ext_val,ext_val];rfl

theorem radial (p:Params) {l:ℂ} (hg:good p l) (x:Seg) (px:0<(x:ℝ)):
    (h p x:ℂ)*(U p x:ℂ)^2*extn (slope p l) x=
      l*((U p x:ℂ)^2*Y p l x-(x:ℂ)*Z p l x):=by
  have f:=congrArg (fun X:S=>X x) (fixed p hg)
  let b:ℂ:=B p x;let u:ℂ:=U p x;let t:ℂ:=(x:ℝ)
  let W:=slope p l
  let r0:=BulkSound.rightOp 0 W x
  let r1:=RadialRatio.op 1 (wtS p l) x
  change W x=l*(b⁻¹*u⁻¹^2*(numerator p x:ℂ))+l*(-(b⁻¹*(r0+u⁻¹^2*r1))) at f
  have b0:b≠0:=ofReal_ne_zero.mpr (exterior p x.property).2.1.ne'
  have u0:u≠0:=ofReal_ne_zero.mpr (exterior p x.property).1.ne'
  have m:b*u^2*W x=l*((numerator p x:ℂ)-u^2*r0-r1):=by rw [f];field_simp [b0,u0];ring
  have a0:(1-t)*r0=∫z in (x:ℝ)..1,extn W z:=by simpa [t,r0] using right_integral 0 W x
  have a1:(1-t)*r1=t*∫z in (x:ℝ)..1,g p l z:=by simpa [t,r1,g] using RadialRatio.genuine 1 (wtS p l) x px
  have factc:u^2-t*(U p 1:ℂ)^2=(1-t)*(numerator p x:ℂ):=by dsimp only [u,t];exact_mod_cast fact p (x:ℝ)
  have hc:(h p x:ℂ)=(1-t)*b:=by dsimp only [t,b];exact_mod_cast (exterior p x.property).2.2
  rw [ext_val,hc];change (1-t)*b*u^2*W x=l*(u^2*(1-_)-t*((U p 1:ℂ)^2+_))
  linear_combination (1-t)*m-l*factc-l*u^2*a0-l*a1
#print axioms radial
end AdS5CFT4.Gauge.RNVector.Hot
