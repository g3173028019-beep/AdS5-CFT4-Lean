import AdS5CFT4.Moduli.D3VolumeTauNoHair
/-! Regularity at a neutral static radial horizon supplies the
boundary current conditions for the actual nonlinear scalar
no-hair theorem. Only finite continuous fields and radial first
jets with f(h)=0 are required. UV boundary flux is independently
specified, as are the asymptotic axion/dilaton values. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp
open Real Filter Set
open scoped Topology
structure RegularScalarHorizon(A f U Up φ P Q:ℝ→ℝ)(h:ℝ):Prop where
  warp : ContinuousAt A h
  black : ContinuousAt f h
  fzero : f h=0
  volume : ContinuousAt U h
  volumeDerivative : ContinuousAt Up h
  dilaton : ContinuousAt φ h
  dilatonDerivative : ContinuousAt P h
  axionDerivative : ContinuousAt Q h
theorem actual_horizon_currents {A f U Up φ P Q:ℝ→ℝ}{h:ℝ}
    (H:RegularScalarHorizon A f U Up φ P Q h):
    Tendsto (volumeBoundary A f U Up) (𝓝[>]h) (𝓝 0)∧
    Tendsto (Jaxion A f φ Q) (𝓝[>]h) (𝓝 0)∧
    Tendsto (Jdilaton A f P) (𝓝[>]h) (𝓝 0):=by
  have hA:ContinuousAt (fun z:ℝ=>4*A z) h:=
    (show ContinuousAt (fun _:ℝ=>(4:ℝ)) h from continuousAt_const).mul H.warp
  have w:ContinuousAt (fun z=>staticWeight (A z) (f z)) h:=
    (continuous_exp.continuousAt.comp hA).mul H.black
  have u:ContinuousAt (volumeBoundary A f U Up) h:=
    H.volume.mul (w.mul H.volumeDerivative)
  have hφ:ContinuousAt (fun z:ℝ=>2*φ z) h:=
    (show ContinuousAt (fun _:ℝ=>(2:ℝ)) h from continuousAt_const).mul H.dilaton
  have c:ContinuousAt (Jaxion A f φ Q) h:=
    (w.mul (continuous_exp.continuousAt.comp hφ)).mul H.axionDerivative
  have p:ContinuousAt (Jdilaton A f P) h:=w.mul H.dilatonDerivative
  have hu:Tendsto (volumeBoundary A f U Up) (𝓝[>]h) (𝓝 (volumeBoundary A f U Up h)):=
    u.tendsto.mono_left nhdsWithin_le_nhds
  have hc:Tendsto (Jaxion A f φ Q) (𝓝[>]h) (𝓝 (Jaxion A f φ Q h)):=
    c.tendsto.mono_left nhdsWithin_le_nhds
  have hp:Tendsto (Jdilaton A f P) (𝓝[>]h) (𝓝 (Jdilaton A f P h)):=
    p.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨by simpa [volumeBoundary,Jvolume,staticWeight,H.fzero] using hu,
    by simpa [Jaxion,staticWeight,H.fzero] using hc,
    by simpa [Jdilaton,staticWeight,H.fzero] using hp⟩
theorem no_hair_from_regular_horizon {L h:ℝ}(lp:0<L)
    {A f U Up φ χ P Q:ℝ→ℝ}
    (regular:RegularScalarHorizon A f U Up φ P Q h)
    (fp:∀r>h,0<f r)
    (dU:∀r>h,HasDerivAt U (Up r) r)(dφ:∀r>h,HasDerivAt φ (P r) r)
    (dχ:∀r>h,HasDerivAt χ (Q r) r)
    (eq:∀r>h,staticELRows L A f U Up φ P Q r)
    (UV:Tendsto (volumeBoundary A f U Up) atTop (𝓝 0))
    {φUV χUV:ℝ}(φb:Tendsto φ atTop (𝓝 φUV))(χb:Tendsto χ atTop (𝓝 χUV)):
    ∀r>h,U r=0∧φ r=φUV∧χ r=χUV:=by
  have C:=actual_horizon_currents regular
  obtain ⟨U0,⟨φ0,Hφ⟩,⟨χ0,Hχ⟩⟩:=
    static_regular_horizon_no_hair lp fp dU dφ dχ eq C.1 UV C.2.1 C.2.2
  have EF:φ=ᶠ[atTop] (fun _=>φ0):=(eventually_gt_atTop h).mono (fun r hr=>Hφ r hr)
  have EC:χ=ᶠ[atTop] (fun _=>χ0):=(eventually_gt_atTop h).mono (fun r hr=>Hχ r hr)
  have a:φUV=φ0:=tendsto_nhds_unique (φb.congr' EF) tendsto_const_nhds
  have b:χUV=χ0:=tendsto_nhds_unique (χb.congr' EC) tendsto_const_nhds
  intro r hr
  exact ⟨U0 r hr,(Hφ r hr).trans a.symm,(Hχ r hr).trans b.symm⟩
/-- Sufficient quantitative AdS UV data for the only remaining
volume-flux boundary condition. A∼r/L, normalizable breathing
mode U=O(e^(−8r/L)), U' similarly, and bounded blackening factor
imply the actual density-weighted boundary term vanishes. -/
theorem normalizable_volume_flux {L:ℝ}(lp:0<L)
    {A f U Up:ℝ→ℝ}{CA CF CU CP:ℝ}
    (ca:0≤CA)(cf:0≤CF)(cu:0≤CU)(cp:0≤CP)
    (a:∀ᶠ r in atTop,exp (4*A r)≤CA*exp (4*r/L))
    (b:∀ᶠ r in atTop,|f r|≤CF)
    (c:∀ᶠ r in atTop,|U r|≤CU*exp (-8*r/L))
    (d:∀ᶠ r in atTop,|Up r|≤CP*exp (-8*r/L)):
    Tendsto (volumeBoundary A f U Up) atTop (𝓝 0):=by
  have E:Tendsto (fun r:ℝ=> -12*r/L) atTop atBot:=by
    have e:0<12/L:=div_pos (by norm_num) lp
    have T:Tendsto (fun r:ℝ=>(12/L)*r) atTop atTop:=(tendsto_const_mul_atTop_of_pos e).mpr tendsto_id
    have HH:Tendsto (fun r:ℝ=> -(12/L*r)) atTop atBot:=tendsto_neg_atTop_atBot.comp T
    convert HH using 1
    funext r;ring
  have H:Tendsto (fun r:ℝ=>CA*CF*CU*CP*exp (-12*r/L)) atTop (𝓝 (0:ℝ)):=by
    simpa using (tendsto_exp_atBot.comp E).const_mul (CA*CF*CU*CP)
  have B:∀ᶠ r in atTop,|volumeBoundary A f U Up r|≤CA*CF*CU*CP*exp (-12*r/L):=by
    filter_upwards [a,b,c,d] with r ar br cr dr
    unfold volumeBoundary Jvolume staticWeight
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
    calc _≤CU*exp (-8*r/L)*(CA*exp (4*r/L)*CF*(CP*exp (-8*r/L))):=by
          apply mul_le_mul cr
          · apply mul_le_mul
            · exact mul_le_mul ar br (abs_nonneg _) (by positivity)
            · exact dr
            · exact abs_nonneg _
            · positivity
          · positivity
          · positivity
      _=_:=by
        have E:exp (4*r/L)*exp (-8*r/L)*exp (-8*r/L)=exp (-12*r/L):=by rw [←exp_add,←exp_add];congr 1;ring
        linear_combination (CA*CF*CU*CP)*E
  exact squeeze_zero_norm' (B.mono (fun r hr=>by simpa [Real.norm_eq_abs] using hr)) H
#print axioms actual_horizon_currents
#print axioms no_hair_from_regular_horizon
#print axioms normalizable_volume_flux
end AdS5CFT4.Moduli.VolumeWarp
