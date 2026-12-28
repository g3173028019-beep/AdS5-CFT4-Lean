import AdS5CFT4.Gauge.IIBShearAction
import AdS5CFT4.Gauge.IIBShearCanonical
/-! # The ten-dimensional density and its actual radial momenta
The scheme difference is an equation-of-motion square. Its Hessian
need not vanish; its *first variation on the Einstein solution* does.
This is applied at every exterior radius before the radial derivative
and not just pointwise at the horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open AdS5CFT4.Localization BlackStringWeyl AdS5CFT4.Moduli.Black Set Filter
open scoped Topology
def fullDensity (L H r v d:ℝ):=(r/L)^3*(metricPolynomial L H r v d).coeff 2
theorem density_formula {L H r:ℝ} (hL:L≠0) (hr:r≠0) (v d:ℝ):
    fullDensity L H r v d=kinetic H r v d/L^11+((r/L)^3*(5/8)*(X L H r)^2)*(row (lapse L H r) (lapseD L H r) r v d)^2:=by
  unfold fullDensity;rw [metric_quadratic];rw [einstein_square,mul_add,from_curvature hL hr];ring
theorem first_full {L H r v d:ℝ} (hL:L≠0) (hr:r≠0) (shell:row (lapse L H r) (lapseD L H r) r v d=0) (z w:ℝ):
    HasDerivAt (fun t:ℝ=>fullDensity L H r (v+t*z) (d+t*w)) ((Pv H r v d*z+Pd H r v d*w)/L^11) 0:=by
  let a:=(r/L)^3*(5/8)*(X L H r)^2
  let b:=row (lapse L H r) (lapseD L H r) r z w
  have E (t:ℝ):row (lapse L H r) (lapseD L H r) r (v+t*z) (d+t*w)=t*b:=by dsimp [b,row] at *;linear_combination shell
  have f (t:ℝ):fullDensity L H r (v+t*z) (d+t*w)=kinetic H r (v+t*z) (d+t*w)/L^11+a*(t*b)^2:=by rw [density_formula hL hr,E]
  simp_rw [f]
  have q:=((((hasDerivAt_id' (0:ℝ)).mul_const b).pow 2).const_mul a)
  simpa using! ((first_action H r v d z w).div_const (L^11)).add q
def actualPi (K:ℝ→ℝ→ℝ→ℝ) (V D:ℝ→ℝ) (r:ℝ):=
  (deriv (fun t=>K r (V r+t) (D r)) 0)-deriv (fun s=>deriv (fun t=>K s (V s) (D s+t)) 0) r
def pureV (L H E r:ℝ):=L^2*E*v0 H r
def pureD (L H E r:ℝ):=L^2*E*v1 H r
theorem scalar_row {L H r:ℝ} (hL:L≠0) (hH:0<H) (hr:H<r) (E:ℝ):
    row (lapse L H r) (lapseD L H r) r (pureV L H E r) (pureD L H E r)=0:=by
  have s:=(static_mode hL hH hr).2
  dsimp [row,pureV,pureD] at *;linear_combination E*s
theorem first_momenta {L H r:ℝ} (hL:L≠0) (hH:0<H) (hr:H<r) (E:ℝ):
    actualPi (fullDensity L H) (pureV L H E) (pureD L H E) r = E*reducedFlux H r/L^9 ∧
    deriv (fun t=>fullDensity L H r (pureV L H E r) (pureD L H E r+t)) 0= -24*E*H^11/(L^9*r^7):=by
  let V:=pureV L H E;let D:=pureD L H E
  have P0:=first_full hL (hH.trans hr).ne' (scalar_row hL hH hr E) 1 0
  have ep:deriv (fun t=>fullDensity L H r (V r+t) (D r)) 0=Pv H r (V r) (D r)/L^11:=by simpa [V,D] using P0.deriv
  have es (s:ℝ) (hs:H<s):deriv (fun t=>fullDensity L H s (V s) (D s+t)) 0=Pd H s (V s) (D s)/L^11:=by
    simpa [V,D] using (first_full hL (hH.trans hs).ne' (scalar_row hL hH hs E) 0 1).deriv
  have ev:(fun s=>deriv (fun t=>fullDensity L H s (V s) (D s+t)) 0)=ᶠ[𝓝 r] (fun s=>Pd H s (V s) (D s)/L^11):=
    (lt_mem_nhds hr).mono fun s hs=>es s hs
  have VD:=((velocity_jets hH hr).1.const_mul (L^2*E))
  have DD:=((velocity_jets hH hr).2.const_mul (L^2*E))
  have j:=ostrogradsky (H:=H) (hH.trans hr) VD DD rfl rfl
  constructor
  · change deriv (fun t=>fullDensity L H r (V r+t) (D r)) 0-deriv (fun s=>deriv (fun t=>fullDensity L H s (V s) (D s+t)) 0) r=_
    rw [ep,ev.deriv_eq,deriv_div_const,←sub_div]
    change (Pv H r (L^2*E*v0 H r) (L^2*E*v1 H r)-deriv (fun s=>Pd H s (L^2*E*v0 H s) (L^2*E*v1 H s)) r)/L^11=_
    rw [j,←evaluated hH hr];unfold momentum;field_simp [hL] <;>ring
  · rw [es r hr];dsimp [V,D,pureV,pureD,Pd,B2,C2,v0,v1]
    field_simp [hL,(hH.trans hr).ne',(lapse_gap hH hr).ne'] <;>ring
#print axioms first_momenta
end AdS5CFT4.Gauge.IIBShear
