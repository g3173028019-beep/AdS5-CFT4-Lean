import AdS5CFT4.Gauge.ShearSpectralVacuum
/-! # Independent first tidal correction in geometric (not optical) radial gauge
For f=1−ε y⁴ the derivative of ((f/y³)Φ′)′−Φ/(fy³)
at ε=0 gives a sourced Bessel equation with a decaying fixed-source
solution. This is a check on the exact variational limit, not a
replacement of the uniform error estimate by a formal expansion. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral
open Real Filter Set
open scoped Topology
def born (x:ℝ):=x^5*V x/5-3*x^4*U x/10
def bornP (x:ℝ):=13/10*x^4*V x+(x^5/5-6/5*x^3)*U x
def source (x:ℝ):=4*x^3*V x+2*x^4*U x
theorem born_wave {x:ℝ} (h:0<x):HasDerivAt born (bornP x) x ∧
    HasDerivAt bornP (3/x*bornP x+born x+source x) x:=by
  obtain ⟨u,v⟩:=vacuum_wave h
  have d3:=hasDerivAt_pow 3 x;have d4:=hasDerivAt_pow 4 x;have d5:=hasDerivAt_pow 5 x
  constructor
  · apply (((d5.mul v).div_const 5).sub (((d4.const_mul 3).mul u).div_const 10)).congr_deriv
    dsimp [bornP];field_simp [h.ne'];ring
  · apply (((d4.const_mul (13/10)).mul v).add (((d5.div_const 5).sub (d3.const_mul (6/5))).mul u)).congr_deriv
    dsimp [bornP,born,source];field_simp [h.ne'];ring
theorem tidal_trace : Tendsto (fun x=>born x/x^4) (𝓝[>] 0) (𝓝 (-3/10)) ∧
    Tendsto (fun x=>bornP x/x^3) (𝓝[>] 0) (𝓝 (-6/5)):=by
  have t:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨u,v⟩:=UV_vacuum
  constructor
  · rw [show (-3/10:ℝ)= -(3/10:ℝ) by ring]
    have a:=((t.mul v).div_const 5).sub (u.const_mul (3/10));norm_num at a;apply a.congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx:0<x);unfold born;field_simp [hx.ne'] <;>ring
  · rw [show (-6/5:ℝ)= -(6/5:ℝ) by ring]
    have a:=((t.mul v).const_mul (13/10)).add ((((t.pow 2).div_const 5).sub_const (6/5)).mul u);norm_num at a;apply a.congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx:0<x);unfold bornP;field_simp [hx.ne'] <;>ring
theorem regular_born : Tendsto born atTop (𝓝 0):=by
  have a:=(((IR_K 7 1).div_const 10).neg).sub ((IR_K 6 2).const_mul (3/20));norm_num at a
  apply a.congr;intro x;unfold born U V;ring
#print axioms born_wave
#print axioms tidal_trace
end AdS5CFT4.Gauge.ShearSpectral
