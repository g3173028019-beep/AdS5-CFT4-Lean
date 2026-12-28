import AdS5CFT4.Gauge.AxionScreenGeometry
/-! Static canonical scalar KG on the original neutral D3 metric, 
with m²L²=16 a(a−1) and coordinate x=(H/r)^4. Physical high-T
linear response about the undeformed black D3, before the scalar's
quadratic stress backreacts. This is the actual covariant radial
divergence, not an assumed hypergeometric ODE. -/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real Set Filter AdS5CFT4.Moduli.Black AdS5CFT4.Gauge.HotShear
open scoped Topology
def X(H r:ℝ):ℝ:=(H/r)^4
def compactWave(a x f f' f'':ℝ):ℝ:=
  x^2*(1-x)*f''-x^2*f'-a*(a-1)*f
def radialFlux(L H:ℝ)(V:ℝ→ℝ)(r:ℝ):ℝ:=area L r*lapse L H r*V (X H r)*(-4*X H r/r)
theorem X_jet {H r:ℝ}(hr:0<r):
    HasDerivAt (X H) (-4*X H r/r) r:=by
  unfold X
  apply (((hasDerivAt_const r H).div (hasDerivAt_id' r) hr.ne').pow 4).congr_deriv
  simp only [Pi.div_apply,id_eq]
  rw [div_pow]
  field_simp [hr.ne'] <;>ring
theorem original_profile_jet {H r:ℝ}(hr:0<r)(V Vp:ℝ→ℝ)
    (h:HasDerivAt V (Vp (X H r)) (X H r)):
    HasDerivAt (fun z=>V (X H z)) (Vp (X H r)*(-4*X H r/r)) r:=
  h.comp r (X_jet hr)
theorem original_flux {L H r:ℝ}(hL:0<L)(hr:0<r)(V:ℝ→ℝ):
    radialFlux L H V r= -4*H^4/L^5*((1-X H r)*V (X H r)):=by
  unfold radialFlux area lapse X
  field_simp [hL.ne',hr.ne'] <;>ring
theorem original_flux_jet {L H r:ℝ}(hL:0<L)(hr:0<r)(V:ℝ→ℝ){d:ℝ}
    (j:HasDerivAt (fun x=>(1-x)*V x) d (X H r)):
    HasDerivAt (radialFlux L H V) (16*H^4/L^5*X H r/r*d) r:=by
  have h:HasDerivAt (fun r=> -4*H^4/L^5*((1-X H r)*V (X H r)))
    _ r:=(j.comp r (X_jet hr)).const_mul (-4*H^4/L^5)
  apply (h.congr_deriv (by ring)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact original_flux hL ht V
/-- Source mass is canonical m²=16a(a−1)/L² and raw equation
∂r(√|g| g^rr φ′)−√|g|m²φ=0. -/
theorem actual_mass_KG {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r)
    (a:ℝ)(F V:ℝ→ℝ)(W:ℝ)
    (dF:HasDerivAt F (V (X H r)) (X H r))
    (dV:HasDerivAt V W (X H r)):
    deriv (radialFlux L H V) r-area L r*(16*a*(a-1)/L^2)*F (X H r)=0 ↔
    compactWave a (X H r) (F (X H r)) (V (X H r)) W=0:=by
  have rp:0<r:=hh.trans hr
  have J:=((hasDerivAt_id' (X H r)).const_sub 1).mul dV
  rw [(original_flux_jet hl rp V J).deriv]
  have E:16*H^4/L^5*X H r/r*(-1*V (X H r)+(1-X H r)*W)-
      area L r*(16*a*(a-1)/L^2)*F (X H r)=
      (16*r^3/L^5)*compactWave a (X H r) (F (X H r)) (V (X H r)) W:=by
    unfold compactWave area X
    field_simp [hl.ne',rp.ne'];ring
  rw [E]
  have hp:16*r^3/L^5≠0:=by positivity
  exact (mul_eq_zero_iff_left hp)

def eulerOp(a t w w' w'':ℝ):ℝ:=t*(1-t)*w''+(1-(2*a+1)*t)*w'-a^2*w
theorem actual_factored_KG {a x:ℝ}{W W' W'':ℝ}(hx:0<x):
    compactWave a x (x^a*W)
      (a*x^(a-1)*W-x^a*W')
      (a*(a-1)*x^(a-2)*W-2*a*x^(a-1)*W'+x^a*W'')=
      x^(a+1)*eulerOp a (1-x) W W' W'':=by
  unfold compactWave eulerOp
  rw [show x^(a-1)=x^a/x by rw [rpow_sub hx,rpow_one],
      show x^(a-2)=x^a/x^2 by rw [rpow_sub hx,rpow_two],
      show x^(a+1)=x^a*x by rw [rpow_add hx,rpow_one]]
  field_simp [hx.ne'];ring
#print axioms actual_mass_KG
#print axioms actual_factored_KG
end AdS5CFT4.Gauge.MassThermal
