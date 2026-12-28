import AdS5CFT4.Gauge.StripTomographyRegular
/-! The inverse is genuinely Volterra: only widths from shallower
turning points are required. Unknown continuation beyond the
accessible depth cannot influence the reconstructed spatial
metric inside. The absolute boundary entropy slope removes the
otherwise ambiguous assignment of widths to turning coordinates.
No static equal-time observable of this kind fixes lapse(t). -/
noncomputable section
namespace AdS5CFT4.Gauge.StripTomography
open Real Filter Set MeasureTheory
open scoped Topology ENNReal

theorem support_readback {H K:ℝ→ℝ}{Z s:ℝ}(Zp:0<Z)(sp:0<s)(ss:s<Z^6)
    (same:∀z∈Ioo 0 Z,length H z=length K z):
    readback H s=readback K s:=by
  unfold readback transform
  congr 1
  apply lintegral_congr
  intro t
  by_cases T:t∈Ioo (0:ℝ) s
  · have R0:(Z^6)^(1/6:ℝ)=Z:=by rw [←Real.rpow_natCast_mul Zp.le];norm_num
    have R1:t^(1/6:ℝ)<Z:=by
      rw [←R0]
      exact rpow_lt_rpow T.1.le (T.2.trans ss) (by norm_num)
    have E:data H t=data K t:=by
      unfold data
      rw [if_pos T.1,if_pos T.1,same _ ⟨rpow_pos_of_pos T.1 _,R1⟩]
    rw [E]
  · rw [kernel,if_neg T,zero_mul,zero_mul]

theorem actual_local_unique_geometry {H K:ℝ→ℝ}{Z:ℝ}(Zp:0<Z)
    (HC:Continuous H)(HP:∀z,0≤H z)(KC:Continuous K)(KP:∀z,0≤K z)
    (same:∀z∈Ioo 0 Z,length H z=length K z):
    ∀z∈Ioo 0 Z,H z=K z:=by
  intro z hz
  have H0:0<z^6:=pow_pos hz.1 _
  have H1:z^6<Z^6:=pow_lt_pow_left₀ hz.2 hz.1.le (by norm_num)
  have A:readback H=ᶠ[𝓝 (z^6)] readback K:=by
    filter_upwards [Ioo_mem_nhds H0 H1] with s hs
    exact support_readback Zp hs.1 hs.2 same
  rw [actual_metric_inverse H HC HP hz.1,actual_metric_inverse K KC KP hz.1,A.deriv_eq]

theorem same_entropy_identifies_geometry {H K:ℝ→ℝ}{L G Z:ℝ}(lp:0<L)(gp:0<G)(Zp:0<Z)
    (HC:Continuous H)(HP:∀z,0≤H z)(KC:Continuous K)(KP:∀z,0≤K z)
    (S:ℝ→ℝ)
    (branch:∀z∈Ioo 0 Z,∃ell r:ℝ,0<r∧length H z=ell∧length K r=ell∧
      HasDerivAt S (L^3/(4*G*z^3)) ell∧HasDerivAt S (L^3/(4*G*r^3)) ell):
    ∀z∈Ioo 0 Z,H z=K z:=by
  apply actual_local_unique_geometry Zp HC HP KC KP
  intro z hz
  obtain ⟨ell,r,rp,WH,WK,SH,SK⟩:=branch z hz
  have E:z=r:=slope_identifies_radius lp gp hz.1 rp (SH.unique SK)
  rw [WH,E,WK]

#print axioms support_readback
#print axioms actual_local_unique_geometry
#print axioms same_entropy_identifies_geometry
end AdS5CFT4.Gauge.StripTomography
