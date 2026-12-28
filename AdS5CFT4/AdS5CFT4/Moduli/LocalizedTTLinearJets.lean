import AdS5CFT4.Moduli.LocalizedTTWarpRicci
/-! Actual logarithmic warps associated with g_tt=f exp(ε A),
g_rr=f⁻¹ exp(ε B) and g_S³=r² exp(ε C). Derive their radial first and
second jets from actual scalar derivatives at every exterior radius. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized.GL
open Real

def timeWarp(F A:ℝ→ℝ)(e u:ℝ):ℝ:=log (F u)/2+e*A u/2
def radialWarp(F B:ℝ→ℝ)(e u:ℝ):ℝ:= -log (F u)/2+e*B u/2
def sphereWarp(C:ℝ→ℝ)(e u:ℝ):ℝ:=log u+e*C u/2
def baseSlope(f fp:ℝ):ℝ:=fp/(2*f)
def baseSlopeD(f fp fpp:ℝ):ℝ:=fpp/(2*f)-fp^2/(2*f^2)
def timeWarpD(F Fp Ap:ℝ→ℝ)(e u:ℝ):ℝ:=baseSlope (F u) (Fp u)+e*Ap u/2
def radialWarpD(F Fp Bp:ℝ→ℝ)(e u:ℝ):ℝ:= -baseSlope (F u) (Fp u)+e*Bp u/2
def sphereWarpD(Cp:ℝ→ℝ)(e u:ℝ):ℝ:=1/u+e*Cp u/2

theorem timeWarp_jet {F A:ℝ→ℝ}{u df da:ℝ}(fp:0<F u)
    (dF:HasDerivAt F df u)(dA:HasDerivAt A da u)(e:ℝ):
    HasDerivAt (timeWarp F A e) (baseSlope (F u) df+e*da/2) u:=by
  have d:=(((dF.log fp.ne').div_const 2).add ((dA.const_mul e).div_const 2))
  apply d.congr_deriv
  unfold baseSlope;ring
theorem radialWarp_jet {F B:ℝ→ℝ}{u df db:ℝ}(fp:0<F u)
    (dF:HasDerivAt F df u)(dB:HasDerivAt B db u)(e:ℝ):
    HasDerivAt (radialWarp F B e) (-baseSlope (F u) df+e*db/2) u:=by
  have d:=(((dF.log fp.ne').neg.div_const 2).add ((dB.const_mul e).div_const 2))
  apply d.congr_deriv
  unfold baseSlope;ring
theorem sphereWarp_jet {C:ℝ→ℝ}{u dc:ℝ}(up:0<u)(dC:HasDerivAt C dc u)(e:ℝ):
    HasDerivAt (sphereWarp C e) (1/u+e*dc/2) u:=by
  apply ((hasDerivAt_log up.ne').add ((dC.const_mul e).div_const 2)).congr_deriv
  ring

theorem baseSlope_jet {F Fp:ℝ→ℝ}{u dfp:ℝ}(fp:0<F u)
    (dF:HasDerivAt F (Fp u) u)(dFp:HasDerivAt Fp dfp u):
    HasDerivAt (fun t=>baseSlope (F t) (Fp t)) (baseSlopeD (F u) (Fp u) dfp) u:=by
  apply (dFp.div (dF.const_mul 2) (by positivity)).congr_deriv
  unfold baseSlopeD
  field_simp [fp.ne']

theorem timeWarpD_jet {F Fp Ap:ℝ→ℝ}{u dfp dda:ℝ}(fp:0<F u)
    (dF:HasDerivAt F (Fp u) u)(dFp:HasDerivAt Fp dfp u)(ddaJ:HasDerivAt Ap dda u)(e:ℝ):
    HasDerivAt (timeWarpD F Fp Ap e) (baseSlopeD (F u) (Fp u) dfp+e*dda/2) u:=
  (baseSlope_jet fp dF dFp).add ((ddaJ.const_mul e).div_const 2)
theorem radialWarpD_jet {F Fp Bp:ℝ→ℝ}{u dfp ddb:ℝ}(fp:0<F u)
    (dF:HasDerivAt F (Fp u) u)(dFp:HasDerivAt Fp dfp u)(ddbJ:HasDerivAt Bp ddb u)(e:ℝ):
    HasDerivAt (radialWarpD F Fp Bp e) (-baseSlopeD (F u) (Fp u) dfp+e*ddb/2) u:=
  (baseSlope_jet fp dF dFp).neg.add ((ddbJ.const_mul e).div_const 2)
theorem sphereWarpD_jet {Cp:ℝ→ℝ}{u ddc:ℝ}(up:0<u)(ddcJ:HasDerivAt Cp ddc u)(e:ℝ):
    HasDerivAt (sphereWarpD Cp e) (-1/u^2+e*ddc/2) u:=by
  apply ((((hasDerivAt_const u (1:ℝ)).div (hasDerivAt_id u) up.ne').add
    ((ddcJ.const_mul e).div_const 2))).congr_deriv
  simp [id_eq]

/-- Literal original covariant radial Ricci of the smooth exponential
deformation, at the internal north (Y=1), keeping the 5D part only. -/
theorem deformed_external_Ricci {H u:ℝ}(hp:0<H)(hu:H<u)
    {F Fp A B C Ap Bp Cp:ℝ→ℝ}{fpp App Bpp Cpp:ℝ}
    (positive:∀t>H,0<F t)(dF:∀t>H,HasDerivAt F (Fp t) t)
    (jA:∀t>H,HasDerivAt A (Ap t) t)(jB:∀t>H,HasDerivAt B (Bp t) t)
    (jC:∀t>H,HasDerivAt C (Cp t) t)
    (ddF:HasDerivAt Fp fpp u)(ddA:HasDerivAt Ap App u)(ddB:HasDerivAt Bp Bpp u)
    (ddC:HasDerivAt Cp Cpp u)(e:ℝ):
    warpRicciMixedRR (timeWarp F A e) (radialWarp F B e) (sphereWarp C e) u=
      warpRadialExpression (radialWarp F B e u) (timeWarpD F Fp Ap e u)
        (radialWarpD F Fp Bp e u) (sphereWarpD Cp e u)
        (baseSlopeD (F u) (Fp u) fpp+e*App/2) (-1/u^2+e*Cpp/2):=
  warp_true_radial_Ricci hu
    (fun t ht=>timeWarp_jet (positive t ht) (dF t ht) (jA t ht) e)
    (fun t ht=>radialWarp_jet (positive t ht) (dF t ht) (jB t ht) e)
    (fun t ht=>sphereWarp_jet (hp.trans ht) (jC t ht) e)
    (timeWarpD_jet (positive u hu) (dF u hu) ddF ddA e)
    (radialWarpD_jet (positive u hu) (dF u hu) ddF ddB e)
    (sphereWarpD_jet (hp.trans hu) ddC e)
#print axioms deformed_external_Ricci
end AdS5CFT4.Moduli.Localized.GL
