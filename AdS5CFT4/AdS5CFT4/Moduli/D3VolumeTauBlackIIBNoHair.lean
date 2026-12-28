import AdS5CFT4.Moduli.D3VolumeTauBlackInner
import AdS5CFT4.Moduli.D3VolumeTauHorizon
/-! Original ten-dimensional selected neutral static IIB no-hair.
The actual internal Einstein row and both ten-dimensional radial
axio-dilaton divergence equations alone imply the checked current
identities. No full arbitrary-field consistent truncation is invoked.
The other original external Einstein components are not needed
for this necessary result in the stated metric/flux ansatz. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp.BlackDiag
open Real Filter Set Localized Ix
open scoped Topology
def tauMixedStatic10(S:ℝ→V)(φ χ:ℝ→ℝ)(r:ℝ)(i j:Ix):ℝ:=
    sum10 (fun k=>invDg (S r) i k*tauCov φ χ r k j)
theorem actual_internal_tau_zero (S:ℝ→V)(φ χ:ℝ→ℝ)(t:ℝ)(i:Fin 5):
    tauMixedStatic10 S φ χ t (s i) (s i)=0:=by
  unfold tauMixedStatic10 tauCov
  simp [part,sum10]
def actualIIBInternalStatic (L:ℝ)(A U f φ χ:ℝ→ℝ)(t:ℝ):Prop:=
    internalMixedRicci (staticWarp L A U f) (innerWarp L U) t (0:Fin 5)=
      frameSource L (U t) (s (0:Fin 5))+
      tauMixedStatic10 (staticWarp L A U f) φ χ t (s 0) (s 0)
theorem actualIIB_static_no_hair {L h:ℝ}(lp:0<L)
    {A U f Ap Up Fp Upp φ χ P Q:ℝ→ℝ}
    (regular:RegularScalarHorizon A f U Up φ P Q h)
    (fp:∀r>h,0<f r)
    (dA:∀r>h,HasDerivAt A (Ap r) r)(dU:∀r>h,HasDerivAt U (Up r) r)
    (df:∀r>h,HasDerivAt f (Fp r) r)(ddU:∀r>h,HasDerivAt Up (Upp r) r)
    (dφ:∀r>h,HasDerivAt φ (P r) r)(dχ:∀r>h,HasDerivAt χ (Q r) r)
    (Ein:∀r>h,actualIIBInternalStatic L A U f φ χ r)
    (tau:∀r>h,staticTau10Eq L A f U φ P Q r)
    (UV:Tendsto (volumeBoundary A f U Up) atTop (𝓝 0))
    {φUV χUV:ℝ}(φb:Tendsto φ atTop (𝓝 φUV))(χb:Tendsto χ atTop (𝓝 χUV)):
    ∀r>h,U r=0∧φ r=φUV∧χ r=χUV:=by
  have C:=actual_horizon_currents regular
  have F(r:ℝ)(hr:h<r):HasDerivAt (Jvolume A f Up) (exp (4*A r)*scalarForce L (U r)) r:=by
    have E:=Ein r hr
    unfold actualIIBInternalStatic at E
    rw [actual_internal_tau_zero,add_zero] at E
    exact (actual_static_breathing_iff lp hr fp dA dU df (ddU r hr) (0:Fin 5)).mp E
  have G(r:ℝ)(hr:h<r):HasDerivAt (Jdilaton A f P) (staticWeight (A r) (f r)*exp (2*φ r)*(Q r)^2) r∧
      HasDerivAt (Jaxion A f φ Q) 0 r:=(actual_static_tau10_iff lp hr fp).mp (tau r hr)
  have U0:=volume_no_hair lp fp dU F C.1 UV
  have Z:=tau_no_hair fp (fun r hr=>(G r hr).2) (fun r hr=>(G r hr).1) C.2.1 C.2.2
  obtain ⟨φ0,Hφ⟩:=derivative_zero_constant (fun r hr=>by simpa [(Z r hr).1] using dφ r hr)
  obtain ⟨χ0,Hχ⟩:=derivative_zero_constant (fun r hr=>by simpa [(Z r hr).2] using dχ r hr)
  have EF:φ=ᶠ[atTop] (fun _=>φ0):=(eventually_gt_atTop h).mono (fun r hr=>Hφ r hr)
  have EC:χ=ᶠ[atTop] (fun _=>χ0):=(eventually_gt_atTop h).mono (fun r hr=>Hχ r hr)
  have a:φUV=φ0:=tendsto_nhds_unique (φb.congr' EF) tendsto_const_nhds
  have b:χUV=χ0:=tendsto_nhds_unique (χb.congr' EC) tendsto_const_nhds
  intro r hr
  exact ⟨U0 r hr,(Hφ r hr).trans a.symm,(Hχ r hr).trans b.symm⟩
#print axioms actual_internal_tau_zero
#print axioms actualIIB_static_no_hair
end AdS5CFT4.Moduli.VolumeWarp.BlackDiag
