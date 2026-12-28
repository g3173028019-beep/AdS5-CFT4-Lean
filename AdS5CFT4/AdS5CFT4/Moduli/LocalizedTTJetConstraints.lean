import AdS5CFT4.Moduli.LocalizedTTVariation
/-! Actual differentiated TT constraints for smooth static profiles;
the derivative side conditions in the independent variation identity
are consequences of the genuine neighborhood TT equations. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized.GL
open Localized Localized.Ix Filter
open scoped Topology

def sampledBackground(F Fp:ℝ→ℝ)(u fpp:ℝ):BackgroundJet:=⟨u,F u,Fp u,fpp⟩
def sampledPerturbation(A B C Ap Bp Cp:ℝ→ℝ)(u App Bpp Cpp:ℝ):PerturbationJet:=
  ⟨A u,B u,C u,Ap u,Bp u,Cp u,App,Bpp,Cpp⟩

theorem trace_first_jet {A B C:ℝ→ℝ}{u ap bp cp:ℝ}
    (dA:HasDerivAt A ap u)(dB:HasDerivAt B bp u)(dC:HasDerivAt C cp u)
    (zeroTrace:(fun t=>A t+B t+3*C t)=ᶠ[𝓝 u](fun _=>0)):
    ap+bp+3*cp=0:=by
  have h:HasDerivAt (fun t=>A t+B t+3*C t) (ap+bp+3*cp) u:=
    (dA.add dB).add (dC.const_mul 3)
  rw [←h.deriv,zeroTrace.deriv_eq,deriv_const]

theorem div_actual_jet {F Fp A B C Bp:ℝ→ℝ}{u fpp ap bp cp bpp:ℝ}
    (up:0<u)(fp:0<F u)(dF:HasDerivAt F (Fp u) u)
    (ddF:HasDerivAt Fp fpp u)
    (dA:HasDerivAt A ap u)(dB:HasDerivAt B bp u)(dC:HasDerivAt C cp u)
    (dBp:HasDerivAt Bp bpp u):
    HasDerivAt (fun t=>Bp t+baseSlope (F t) (Fp t)*(B t-A t)+3/t*(B t-C t))
      (bpp+baseSlopeD (F u) (Fp u) fpp*(B u-A u)+baseSlope (F u) (Fp u)*(bp-ap)+
        3*(-1/u^2)*(B u-C u)+3/u*(bp-cp)) u:=by
  have d:HasDerivAt (fun t:ℝ=>3/t) (-3/u^2) u:=by
    apply ((hasDerivAt_const u (3:ℝ)).div (hasDerivAt_id u) up.ne').congr_deriv
    simp
  have j:=(dBp.add ((baseSlope_jet fp dF ddF).mul (dB.sub dA))).add (d.mul (dB.sub dC))
  apply j.congr_deriv
  simp [Pi.sub_apply];ring

theorem actual_TT_jets {H u:ℝ}(hp:0<H)(hu:H<u)
    {F Fp A B C Ap Bp Cp:ℝ→ℝ}{fpp App Bpp Cpp:ℝ}
    (positive:∀t>H,0<F t)(dF:∀t>H,HasDerivAt F (Fp t) t)
    (jA:∀t>H,HasDerivAt A (Ap t) t)(jB:∀t>H,HasDerivAt B (Bp t) t)
    (jC:∀t>H,HasDerivAt C (Cp t) t)
    (ddF:HasDerivAt Fp fpp u)(ddA:HasDerivAt Ap App u)(ddB:HasDerivAt Bp Bpp u)
    (ddC:HasDerivAt Cp Cpp u)
    (TT:∀t>H,mixedTrace (A t) (B t) (C t)=0∧∀j,mixedDiv F A B C t j=0):
    let g:=sampledBackground F Fp u fpp
    let h:=sampledPerturbation A B C Ap Bp Cp u App Bpp Cpp
    traceD h=0∧traceDD h=0∧divValue g h=0∧divD g h=0:=by
  have e(t:ℝ)(ht:H<t):A t+B t+3*C t=0∧radialTT (F t) (Fp t) t (A t) (B t) (C t) (Bp t)=0:=
    (exact_TT (hp.trans ht) (positive t ht) (dF t ht) (jA t ht) (jB t ht) (jC t ht)).mp (TT t ht)
  have tj(t:ℝ)(ht:H<t):Ap t+Bp t+3*Cp t=0:=by
    apply trace_first_jet (jA t ht) (jB t ht) (jC t ht)
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (e s hs).1
  have t2:App+Bpp+3*Cpp=0:=by
    apply trace_first_jet ddA ddB ddC
    filter_upwards [lt_mem_nhds hu] with s hs
    exact tj s hs
  have v0:= (e u hu).2
  have ve:(fun t=>Bp t+baseSlope (F t) (Fp t)*(B t-A t)+3/t*(B t-C t))=ᶠ[𝓝 u](fun _=>0):=by
    filter_upwards [lt_mem_nhds hu] with t ht
    exact (e t ht).2
  have jd:=div_actual_jet (hp.trans hu) (positive u hu) (dF u hu) ddF (jA u hu) (jB u hu) (jC u hu) ddB
  have v1:=jd.deriv.symm.trans (ve.deriv_eq.trans (deriv_const u (0:ℝ)))
  dsimp only
  refine ⟨tj u hu,t2,?_,?_⟩
  · simpa [divValue,a0,c0,sampledBackground,sampledPerturbation,radialTT,baseSlope,div_eq_mul_inv,mul_assoc] using v0
  · unfold divD a0 a1 c0 c1 sampledBackground sampledPerturbation
    simpa [div_eq_mul_inv,mul_assoc] using v1
#print axioms actual_TT_jets
end AdS5CFT4.Moduli.Localized.GL
