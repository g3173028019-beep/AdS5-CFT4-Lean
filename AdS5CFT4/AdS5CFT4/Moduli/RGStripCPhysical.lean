import AdS5CFT4.Moduli.RGStripCIntegral
/-! Actual physical domain wall strip c-readout through the independently
verified radial null Ricci contraction. A smooth regular inverse warp
chart is an explicit input. The full entropy derivative equals the
turning momentum/(4G5) for an existing smooth extremal family with
fixed UV regulator; we verify the original area and cyclic momentum
but do not assert all-family existence or global minimization. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.StripC
open Real Set Filter MeasureTheory
open scoped Topology

theorem inverse_factor_continuous {A D DD R P:ℝ→ℝ}
    (ha:∀u,HasDerivAt A (D u) u)(hd:∀u,HasDerivAt D (DD u) u)
    (hr:∀a,HasDerivAt R (P a) a)(hInv:∀a,A (R a)=a)(dp:∀u,0<D u):
    Continuous P:=by
  rw [show P=fun a=>(D (R a))⁻¹ by funext a;exact inverse_factor ha hr hInv dp a]
  have dc:Continuous D:=continuous_iff_continuousAt.mpr fun u=>(hd u).continuousAt
  have rc:Continuous R:=continuous_iff_continuousAt.mpr fun a=>(hr a).continuousAt
  exact (dc.comp rc).inv₀ fun a=>(dp (R a)).ne'

theorem physical_NEC_strip {A D DD R P:ℝ→ℝ}{L:ℝ}(lp:0<L)
    (ha:∀u,HasDerivAt A (D u) u)(hd:∀u,HasDerivAt D (DD u) u)
    (hr:∀a,HasDerivAt R (P a) a)(hInv:∀a,A (R a)=a)
    (dp:∀u,0<D u)
    (nec:∀u v,form (metric (A u)) v=0→0≤form (ricci A u) v)
    (lim:Tendsto D atTop (𝓝 L⁻¹)):
    Monotone (fun s=>fullWidth P s^3*exp (3*s)) ∧
    ∀s,fullWidth P s^3*exp (3*s)≤(2*L*(∫t in Ioi (0:ℝ),K t))^3:=by
  have C:=inverse_factor_continuous ha hd hr hInv dp
  have J:=inverse_metric_NEC ha hd hr hInv dp nec
  have pn(a:ℝ):0≤P a:=(J.2 a).le
  have pm:=C.measurable
  have pb:=inverse_metric_UV_bound lp ha hd hr hInv dp nec lim
  simp_rw [actual_dimensionless]
  exact ⟨strip_monotone pm pn pb J.1,UV_bound pm pn pb⟩

/-- The UV denominator is nonzero and corresponds to the genuine AdS
constant-lapse selected strip, not an arbitrary multiplicative fit. -/
theorem exact_AdS_readout(L s:ℝ):
    fullWidth (fun _=>L) s^3*exp (3*s)=(2*L*(∫t in Ioi (0:ℝ),K t))^3:=by
  rw [actual_dimensionless,stripMeasure,scaledHalf]
  simp_rw [mul_comm (K _) L,integral_const_mul]
  congr 1
  ring

theorem selected_branch_order {P:ℝ→ℝ}(h:Monotone (stripMeasure P)){R:ℝ→ℝ}{S:Set ℝ}
    (branch:AntitoneOn R S)(actualWidth:∀ℓ∈S,fullWidth P (R ℓ)=ℓ):
    AntitoneOn (fun ℓ=>ℓ^3*exp (3*R ℓ)) S:=by
  intro a ha b hb ab
  have J:=h (branch ha hb ab)
  rw [←actual_dimensionless,←actual_dimensionless,actualWidth a ha,actualWidth b hb] at J
  exact J

#print axioms physical_NEC_strip
#print axioms exact_AdS_readout
#print axioms selected_branch_order
end AdS5CFT4.Moduli.RGWall.StripC
