import AdS5CFT4.Gauge.DilatinoExteriorBoundary
/-! True positive probability dissipation excludes all growing
normalizable modes in the selected original helicity sectors.
At purely imaginary s, a zero flux relation and vanishing q
horizon datum remain; the degenerate endpoint is handled separately. -/
noncomputable section
namespace AdS5CFT4.Gauge.DilatinoExterior
open Real Complex Set Filter
open AdS5CFT4.Moduli.Black (lapse lapseD)
open scoped Topology
theorem antitone_flux{L H m k e:ℝ}{s:ℂ}(E:e^2=1)(M:Mode L H m k e s)(hh:0<H)(hs:0≤s.re):
    AntitoneOn (flux M) (Set.Ioi H):=by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _) (fun r hr=>(flux_jet E M hh hr).continuousAt.continuousWithinAt)
  · intro r hr;rw [isOpen_Ioi.interior_eq] at hr
    exact (flux_jet E M hh hr).differentiableAt.differentiableWithinAt
  · intro r hr;rw [isOpen_Ioi.interior_eq] at hr
    rw [(flux_jet E M hh hr).deriv]
    nlinarith [mul_nonneg hs (sq_nonneg (M.p r))]
theorem zero_flux{L H m k e:ℝ}{s:ℂ}(E:e^2=1)(M:Mode L H m k e s)
    (hl:0<L)(hh:0<H)(hs:0≤s.re)(U:UVData M)(D:HorizonData M):
    D.qH=0∧∀r>H,flux M r=0:=by
  have J:=antitone_flux E M hh hs
  have Up(r:ℝ)(hr:H<r):0≤flux M r:=by
    apply le_of_tendsto (UV_flux U hl hh)
    filter_upwards [eventually_ge_atTop r] with x hx
    exact J hr (hr.trans_le hx) hx
  have Down(r:ℝ)(hr:H<r):flux M r≤ -sq D.qH:=by
    apply ge_of_tendsto (IR_flux D hl hh)
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hr)] with x hx hxr
    exact J hx hr hxr.le
  have Z:sq D.qH=0:=by linarith [Down (H+1) (by linarith),Up (H+1) (by linarith),sq_nonneg D.qH]
  exact ⟨sq_zero Z,fun r hr=>by linarith [Up r hr,Down r hr]⟩
theorem no_growth{L H m k e:ℝ}{s:ℂ}(E:e^2=1)(M:Mode L H m k e s)
    (hl:0<L)(hh:0<H)(hs:0<s.re)(U:UVData M)(D:HorizonData M):
    ∀r>H,M.p r=0∧M.q r=0:=by
  have Z:∀r>H,flux M r=0:=(zero_flux E M hl hh hs.le U D).2
  intro r hr
  have D0:HasDerivAt (flux M) 0 r:=by
    apply (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact Z t ht
  have J: -4*s.re*sq (M.p r)=0:=(flux_jet E M hh hr).unique D0
  have P:sq (M.p r)=0:=(mul_eq_zero.mp J).resolve_left (by nlinarith)
  have Q:=Z r hr
  unfold flux at Q
  rw [P,mul_zero,zero_sub,neg_eq_zero] at Q
  exact ⟨sq_zero P,sq_zero Q⟩
#print axioms zero_flux
#print axioms no_growth
end AdS5CFT4.Gauge.DilatinoExterior
