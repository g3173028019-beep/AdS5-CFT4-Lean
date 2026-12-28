import AdS5CFT4.Moduli.D3EllipsoidBianchi
/-! All magnetic components from the actual confocal flux form,
and the electric potential from the same H, are measured in the
same ten-dimensional vielbein. Thus the exterior Einstein and
Bianchi verifications use the same self-dual RR five-form. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Multi IIB.RR
theorem actual_magnetic_frame (L:ℝ)(a:R6)(y:C6)(i:Fin 6):
    exp (-5*warpA L a (WithLp.toLp 2 y))*
      magForm (Vc L a) y (i.removeNth basis6)=
      (IIB.RR.Multi.eps i:ℝ)*Multi.frameComponent (warpA L a (WithLp.toLp 2 y))
        (dA a (WithLp.toLp 2 y)) i:=by
  let Y:D3Transverse:=WithLp.toLp 2 y
  let W:=warpA L a Y
  have h:exp (4*W)=Hcart L a Y:=by unfold W warpA Hcart;congr 1;ring
  have e:exp (-5*W)*Hcart L a Y=exp (-W):=by
    rw [←h,←exp_add];congr 1;ring
  unfold magForm
  rw [ContinuousAlternatingMap.neg_apply,insert_eval]
  change exp (-5*W)*(-((-1:ℝ)^i.val*(Hcart L a Y*G a Y i)))=
    (IIB.RR.Multi.eps i:ℝ)*Multi.frameComponent W (dA a Y) i
  simp only [IIB.RR.Multi.eps,Int.cast_neg,Int.cast_pow,Int.cast_ofNat,Int.cast_one]
  unfold Multi.frameComponent dA
  rw [show exp (-5*W)*(-((-1:ℝ)^i.val*(Hcart L a Y*G a Y i)))=
      -(exp (-5*W)*Hcart L a Y)*(-1:ℝ)^i.val*G a Y i by ring,e]
  ring
theorem measured_selfdual {L:ℝ}{a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y):
    let v:Fin 6→ℝ:=fun i=>exp (3*warpA L a y)*cartesianPartial (fun z=> -(Hcart L a z)⁻¹) i y
    HodgePair (IIB.RR.Multi.fullFlux v) (IIB.RR.Multi.fullFlux v):=
  IIB.RR.Multi.multicenter_selfdual _
theorem measured_stress {L:ℝ}{a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(i j:Warp.Ix):
    let v:Fin 6→ℝ:=fun i=>exp (3*warpA L a y)*cartesianPartial (fun z=> -(Hcart L a z)⁻¹) i y
    Warp.cartRicci (warpA L a) y i j=
      Multi.eScale (warpA L a y) i*Multi.eScale (warpA L a y) j*
      IIB.RR.Multi.stress v (Multi.toTen i) (Multi.toTen j):=by
  dsimp only
  have eq:(fun i=>exp (3*warpA L a y)*cartesianPartial (fun z=> -(Hcart L a z)⁻¹) i y)=
      Multi.frameComponent (warpA L a y) (dA a y):=funext (electric_potential an hy)
  rw [eq]
  exact exact_ten_dimensional_Einstein an hy i j
#print axioms actual_magnetic_frame
#print axioms measured_selfdual
#print axioms measured_stress
end AdS5CFT4.Moduli.Ellipsoid
