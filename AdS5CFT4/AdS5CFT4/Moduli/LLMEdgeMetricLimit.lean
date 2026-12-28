import AdS5CFT4.Moduli.LLMEdgeScale
/-! True metric blowup at a deterministic differentiable black/white
edge with horizontal tangent. Pull back physical coordinates by
the same scale and divide the metric by that scale. This is a
local limit at positive scaled height, not at the degenerate
unscaled boundary and not an assertion about quantum edge states. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.HalfPlane
open Real Filter Set AdS5CFT4.Perturbative.Penrose AdS5CFT4.Perturbative
open scoped Topology

def zoomPair(E:Edge)(ε r s:ℝ)(v w:Vel):ℝ:=
  metricPair (height r s) (zfield (zoom E ε) (point r s) (height r s))
    (fieldX (zoom E ε) (point r s) (height r s)) (fieldY (zoom E ε) (point r s) (height r s))
    v.p (-v.q) (dX r s v.dr v.dy) (dHeight r s v.dr v.dy)
    w.p (-w.q) (dX r s w.dr w.dy) (dHeight r s w.dr w.dy)
    v.dn v.dk w.dn w.dk

def physicalZoomPair(E:Edge)(ε r s:ℝ)(v w:Vel):ℝ:=
  metricPair (ε*height r s) (zfield E.region ((ε:ℂ)*point r s) (ε*height r s))
    (fieldX E.region ((ε:ℂ)*point r s) (ε*height r s))
    (fieldY E.region ((ε:ℂ)*point r s) (ε*height r s))
    v.p (-ε*v.q) (ε*dX r s v.dr v.dy) (ε*dHeight r s v.dr v.dy)
    w.p (-ε*w.q) (ε*dX r s w.dr w.dy) (ε*dHeight r s w.dr w.dy)
    v.dn v.dk w.dn w.dk / ε

theorem physical_pair_scaling(E:Edge){ε r s:ℝ}(ep:0<ε)(rp:0<r)(sp:0<s)(v w:Vel):
    physicalZoomPair E ε r s v w=zoomPair E ε r s v w:=by
  have yp:0<height r s:=mul_pos rp sp
  let y:=height r s
  let p:=point r s
  let z:=zfield (zoom E ε) p y
  let X:=fieldX (zoom E ε) p y
  let Y:=fieldY (zoom E ε) p y
  have A:=actual_zoom_z E p ep yp
  have B:fieldX E.region ((ε:ℂ)*p) (ε*y)=X/ε:=(eq_div_iff ep.ne').2 (by
    simpa [mul_comm] using actual_zoom_X E p ep yp)
  have C:fieldY E.region ((ε:ℂ)*p) (ε*y)=Y/ε:=(eq_div_iff ep.ne').2 (by
    simpa [mul_comm] using actual_zoom_Y E p ep yp)
  change metricPair (ε*y) (zfield E.region ((ε:ℂ)*p) (ε*y))
      (fieldX E.region ((ε:ℂ)*p) (ε*y)) (fieldY E.region ((ε:ℂ)*p) (ε*y))
      v.p (-ε*v.q) (ε*dX r s v.dr v.dy) (ε*dHeight r s v.dr v.dy)
      w.p (-ε*w.q) (ε*dX r s w.dr w.dy) (ε*dHeight r s w.dr w.dy)
      v.dn v.dk w.dn w.dk/ε=
    metricPair y z X Y v.p (-v.q) (dX r s v.dr v.dy) (dHeight r s v.dr v.dy)
      w.p (-w.q) (dX r s w.dr w.dy) (dHeight r s w.dr w.dy) v.dn v.dk w.dn w.dk
  rw [A,B,C]
  change metricPair (ε*y) z (X/ε) (Y/ε) _ _ _ _ _ _ _ _ _ _ _ _ /ε=_
  have h:hInv (ε*y) z=ε*hInv y z:=by unfold hInv;ring
  have l:spherePlus (ε*y) z=ε*spherePlus y z:=by unfold spherePlus;ring
  have m:sphereMinus (ε*y) z=ε*sphereMinus y z:=by unfold sphereMinus;ring
  unfold metricPair
  rw [h,l,m]
  by_cases N:hInv y z=0
  · rw [N]
    simp
    field_simp [ep.ne'] <;>ring
  · field_simp [ep.ne',N] <;>ring

theorem zoom_metric_limit(E:Edge){r s:ℝ}(rp:0<r)(sp:0<s)(v w:Vel):
    Tendsto (fun ε:ℝ=>zoomPair E ε r s v w) (𝓝[>]0) (𝓝 (actualHalfPair r s v w)):=by
  let y:=height r s
  let p:=point r s
  let Z:ℝ→ℝ:=fun a=>zfield (zoom E a) p y
  let X:ℝ→ℝ:=fun a=>fieldX (zoom E a) p y
  let Y:ℝ→ℝ:=fun a=>fieldY (zoom E a) p y
  let z:=zfield black p y
  let x:=fieldX black p y
  let zY:=fieldY black p y
  have yp:0<y:=mul_pos rp sp
  have Zlim:Tendsto Z (𝓝[>]0) (𝓝 z):=z_zoom E p yp
  have Xlim:Tendsto X (𝓝[>]0) (𝓝 x):=X_zoom E p yp
  have Ylim:Tendsto Y (𝓝[>]0) (𝓝 zY):=Y_zoom E p yp
  have Zr:z=(r^2-s^2)/(2*warpSum r s):=(fields_in_chart rp sp).1
  have D:0<warpSum r s:=by unfold warpSum;positivity
  have plusEq:1+2*z=2*r^2/warpSum r s:=by
    rw [Zr]
    unfold warpSum;field_simp;ring
  have minusEq:1-2*z=2*s^2/warpSum r s:=by
    rw [Zr]
    unfold warpSum;field_simp;ring
  have P:0<1+2*z:=by rw [plusEq];positivity
  have M:0<1-2*z:=by rw [minusEq];positivity
  have Q:0<1-4*z^2:=by nlinarith [mul_pos P M]
  have Hlim:Tendsto (fun a=>hInv y (Z a)) (𝓝[>]0) (𝓝 (hInv y z)):=by
    unfold hInv
    have N:Tendsto (fun _:ℝ=>2*y) (𝓝[>]0) (𝓝 (2*y)):=tendsto_const_nhds
    exact N.div (((Zlim.pow 2).const_mul 4).const_sub 1).sqrt (sqrt_pos.mpr Q).ne'
  have Pnum:Tendsto (fun a=>1+2*Z a) (𝓝[>]0) (𝓝 (1+2*z)):=(Zlim.const_mul 2).const_add 1
  have Mnum:Tendsto (fun a=>1-2*Z a) (𝓝[>]0) (𝓝 (1-2*z)):=(Zlim.const_mul 2).const_sub 1
  have Plim:Tendsto (fun a=>spherePlus y (Z a)) (𝓝[>]0) (𝓝 (spherePlus y z)):=
    ((Pnum.div Mnum M.ne').sqrt).const_mul y
  have Mlim:Tendsto (fun a=>sphereMinus y (Z a)) (𝓝[>]0) (𝓝 (sphereMinus y z)):=
    ((Mnum.div Pnum P.ne').sqrt).const_mul y
  have Hp:0<hInv y z:=div_pos (mul_pos zero_lt_two yp) (sqrt_pos.mpr Q)
  have Xv:=((Xlim.mul_const (-v.q)).const_add v.p).add (Ylim.mul_const (dX r s v.dr v.dy))
  have Xw:=((Xlim.mul_const (-w.q)).const_add w.p).add (Ylim.mul_const (dX r s w.dr w.dy))
  have Cst:Tendsto (fun _:ℝ=>(-v.q)*(-w.q)+dX r s v.dr v.dy*dX r s w.dr w.dy+
       dHeight r s v.dr v.dy*dHeight r s w.dr w.dy) (𝓝[>]0)
       (𝓝 ((-v.q)*(-w.q)+dX r s v.dr v.dy*dX r s w.dr w.dy+
       dHeight r s v.dr v.dy*dHeight r s w.dr w.dy)):=tendsto_const_nhds
  have C:=(((Hlim.neg.mul Xv).mul Xw).add (Cst.div Hlim Hp.ne')).add (Plim.mul_const (d4 v.dn w.dn))
    |>.add (Mlim.mul_const (d4 v.dk w.dk))
  exact C

theorem actual_edge_brinkmann(E:Edge){r s:ℝ}(rp:0<r)(sp:0<s)(n k:Four)(v w:Vel)
    (hn:d4 n n=1)(hk:d4 k k=1)(hvn:d4 n v.dn=0)(hwn:d4 n w.dn=0)
    (hvk:d4 k v.dk=0)(hwk:d4 k w.dk=0):
    Tendsto (fun ε:ℝ=>physicalZoomPair E ε r s v w) (𝓝[>]0)
      (𝓝 (PPWave.metric (transverse r s n k) (tangent r s n k v) (tangent r s n k w))):=by
  have J:=zoom_metric_limit E rp sp v w
  rw [actual_brinkmann rp sp n k v w hn hk hvn hwn hvk hwk] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with ε ep
  exact (physical_pair_scaling E ep rp sp v w).symm

#print axioms physical_pair_scaling
#print axioms zoom_metric_limit
#print axioms actual_edge_brinkmann
end AdS5CFT4.Moduli.LLM.HalfPlane
