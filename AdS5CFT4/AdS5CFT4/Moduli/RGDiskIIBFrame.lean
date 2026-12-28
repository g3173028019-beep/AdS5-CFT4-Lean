import AdS5CFT4.Moduli.RGDiskIIBBianchi
/-! The actual continuous source magnetic and electric coefficients are
measured in the SAME metric orthonormal frame. The six complementary
pairs satisfy the full 10d Hodge duality contraction. We work outside
the charged plane, with constant dilaton and all other fluxes set zero;
the localized source equation itself is separate. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk.Harmonic
open Real AdS5CFT4.Moduli AdS5CFT4.Moduli.Multi
open AdS5CFT4.Moduli.IIB.RR
theorem magnetic_frame {L a:ℝ}{y:C6}(lp:0<L)(ap:0<a)(tp:0<Tc y)(i:Fin 6):
    exp (-5*Awarp L a (WithLp.toLp 2 y))*
      magForm (Vc L a) y (i.removeNth basis6)=
      (IIB.RR.Multi.eps i:ℝ)*Multi.frameComponent (Awarp L a (WithLp.toLp 2 y))
        (dA a (WithLp.toLp 2 y)) i:=by
  let Y:D3Transverse:=WithLp.toLp 2 y
  let W:=Awarp L a Y
  have p:0<physH L a Y:=physH_pos lp ap tp
  have h:exp (4*W)=physH L a Y:=by
    unfold W Awarp
    rw [show 4*(log (physH L a Y)/4)=log (physH L a Y) by ring,exp_log p]
  have e:exp (-5*W)*physH L a Y=exp (-W):=by
    rw [←h,←exp_add];congr 1;ring
  unfold magForm
  rw [ContinuousAlternatingMap.neg_apply,insert_eval]
  change exp (-5*W)*(-((-1:ℝ)^i.val* (L^4*Hgrad (a^2) Y i))) =
    (IIB.RR.Multi.eps i:ℝ)*Multi.frameComponent W (dA a Y) i
  simp only [IIB.RR.Multi.eps,Int.cast_neg,Int.cast_pow,Int.cast_ofNat,Int.cast_one]
  unfold Multi.frameComponent dA
  have q:Hcart (a^2) Y≠0:=(Hcart_pos ap tp).ne'
  unfold physH at e
  field_simp [q]
  rw [show -(5*W)= -5*W by ring]
  linear_combination -Hgrad (a^2) Y i*e
theorem measured_selfdual {L a:ℝ}{y:D3Transverse}(lp:0<L)(ap:0<a)(tp:0<T4 y):
    let v:Fin 6→ℝ:=fun i=>exp (3*Awarp L a y)*cartesianPartial (fun z=> -(physH L a z)⁻¹) i y
    HodgePair (IIB.RR.Multi.fullFlux v) (IIB.RR.Multi.fullFlux v):=
  IIB.RR.Multi.multicenter_selfdual _
theorem measured_stress {L a:ℝ}{y:D3Transverse}(lp:0<L)(ap:0<a)(tp:0<T4 y)(i j:Warp.Ix):
    let v:Fin 6→ℝ:=fun i=>exp (3*Awarp L a y)*cartesianPartial (fun z=> -(physH L a z)⁻¹) i y
    Warp.cartRicci (Awarp L a) y i j=
      Multi.eScale (Awarp L a y) i*Multi.eScale (Awarp L a y) j*
      IIB.RR.Multi.stress v (Multi.toTen i) (Multi.toTen j):=by
  dsimp only
  have eq:(fun i=>exp (3*Awarp L a y)*cartesianPartial (fun z=> -(physH L a z)⁻¹) i y)=
      Multi.frameComponent (Awarp L a y) (dA a y):=funext (true_electric_potential lp ap tp)
  rw [eq]
  exact true_disk_Einstein lp ap tp i j
#print axioms magnetic_frame
#print axioms measured_selfdual
#print axioms measured_stress
end AdS5CFT4.Moduli.RGWall.Disk.Harmonic
