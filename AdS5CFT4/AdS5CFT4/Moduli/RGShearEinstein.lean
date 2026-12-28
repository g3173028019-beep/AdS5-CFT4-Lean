import AdS5CFT4.Moduli.RGShearGeometry
/-! A genuine tracefree tensor polarization is diagonalized by a
fixed rotation of the two transverse spatial axes. The metric
spatial factors exp(2A±2εf) are actual; the normalized Ricci
difference is exactly linear in ε even before Taylor expansion.
Isotropic radial scalar matter cancels from trace reversal. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Shear
open Real Filter Ix
open scoped Topology
def q:Fin 3→ℝ:=![1,-1,0]
def frame(A F e:ℝ)(i:Fin 3):ℝ:=A+e*q i*F
def temporal(F e:ℝ)(i:Fin 3):ℝ:=e*q i*F
theorem fiber_difference(A dA ddA F FU FT FUU FTT e:ℝ):
    fiberR A dA (frame A F e) (frame dA FU e) (temporal FT e)
      (frame ddA FUU e) (temporal FTT e) 0/exp (2*frame A F e 0)-
    fiberR A dA (frame A F e) (frame dA FU e) (temporal FT e)
      (frame ddA FUU e) (temporal FTT e) 1/exp (2*frame A F e 1)=
      -2*e*(FUU+4*dA*FU-exp (-2*A)*FTT):=by
  simp [fiberR,frame,temporal,q,Fin.sum_univ_three,exp_ne_zero,mul_div_cancel_left₀] <;>ring
def shearB(A:ℝ→ℝ)(F:ℝ→ℝ→ℝ)(e:ℝ):BField:=fun i u v=>frame (A u) (F u v) e i
def shearBT(FT:ℝ→ℝ→ℝ)(e:ℝ):BField:=fun i u v=>temporal (FT u v) e i
structure ShearJets(A DA:ℝ→ℝ)(F FU FT:ℝ→ℝ→ℝ)(u v:ℝ):Prop where
  a:HasDerivAt A (DA u) u
  fu:HasDerivAt (fun x=>F x v) (FU u v) u
  ft:HasDerivAt (F u) (FT u v) v
theorem shear_first {A DA:ℝ→ℝ}{F FU FT:ℝ→ℝ→ℝ}{u v:ℝ}
    (H:ShearJets A DA F FU FT u v)(e:ℝ):
    FirstJets A DA (shearB A F e) (shearB DA FU e) (shearBT FT e) u v:=by
  constructor
  · exact H.a
  · intro i;exact H.a.add (H.fu.const_mul (e*q i))
  · intro i;exact (H.ft.const_mul (e*q i)).const_add (A u)
def realDifference(A:ℝ→ℝ)(F:ℝ→ℝ→ℝ)(u v e:ℝ):ℝ:=
    curvatureFiber A (shearB A F e) u v 0/exp (2*shearB A F e 0 u v)-
      curvatureFiber A (shearB A F e) u v 1/exp (2*shearB A F e 1 u v)
theorem real_response {A DA:ℝ→ℝ}{F FU FT:ℝ→ℝ→ℝ}{u v DDA FUU FTT:ℝ}
    (H:ShearJets A DA F FU FT u v)
    (nearU:∀ᶠ x in 𝓝 u,ShearJets A DA F FU FT x v)
    (nearT:∀ᶠ y in 𝓝 v,ShearJets A DA F FU FT u y)
    (dda:HasDerivAt DA DDA u)
    (fu:HasDerivAt (fun x=>FU x v) FUU u)(ft:HasDerivAt (FT u) FTT v)(e:ℝ):
    realDifference A F u v e= -2*e*(FUU+4*DA u*FU u v-exp (-2*A u)*FTT):=by
  have hu:∀i,HasDerivAt (fun x=>shearB DA FU e i x v) (frame DDA FUU e i) u:=fun i=>dda.add (fu.const_mul (e*q i))
  have ht:∀i,HasDerivAt (shearBT FT e i u) (temporal FTT e i) v:=fun i=>ft.const_mul (e*q i)
  have first:=shear_first H e
  have U:=nearU.mono (fun x hx=>shear_first hx e)
  have T:=nearT.mono (fun y hy=>shear_first hy e)
  unfold realDifference
  rw [actual_ricci_fiber first U T hu ht,actual_ricci_fiber first U T hu ht]
  exact fiber_difference _ _ _ _ _ _ _ _ _
theorem measured_linear_response {A DA:ℝ→ℝ}{F FU FT:ℝ→ℝ→ℝ}{u v DDA FUU FTT:ℝ}
    (H:ShearJets A DA F FU FT u v)
    (nearU:∀ᶠ x in 𝓝 u,ShearJets A DA F FU FT x v)
    (nearT:∀ᶠ y in 𝓝 v,ShearJets A DA F FU FT u y)
    (dda:HasDerivAt DA DDA u)
    (fu:HasDerivAt (fun x=>FU x v) FUU u)(ft:HasDerivAt (FT u) FTT v):
    HasDerivAt (realDifference A F u v) (-2*(FUU+4*DA u*FU u v-exp (-2*A u)*FTT)) 0:=by
  rw [show realDifference A F u v=fun e=> -2*e*(FUU+4*DA u*FU u v-exp (-2*A u)*FTT) from funext (real_response H nearU nearT dda fu ft)]
  apply (((hasDerivAt_id (0:ℝ)).const_mul (-2)).mul_const _).congr_deriv
  ring
theorem TT_equation {A DA:ℝ→ℝ}{F FU FT:ℝ→ℝ→ℝ}{u v DDA FUU FTT:ℝ}
    (H:ShearJets A DA F FU FT u v)
    (nearU:∀ᶠ x in 𝓝 u,ShearJets A DA F FU FT x v)
    (nearT:∀ᶠ y in 𝓝 v,ShearJets A DA F FU FT u y)
    (dda:HasDerivAt DA DDA u)(fu:HasDerivAt (fun x=>FU x v) FUU u)(ft:HasDerivAt (FT u) FTT v):
    deriv (realDifference A F u v) 0=0 ↔ FUU+4*DA u*FU u v-exp (-2*A u)*FTT=0:=by
  rw [(measured_linear_response H nearU nearT dda fu ft).deriv,mul_eq_zero]
  norm_num
#print axioms real_response
#print axioms measured_linear_response
#print axioms TT_equation
end AdS5CFT4.Moduli.RGWall.Shear
