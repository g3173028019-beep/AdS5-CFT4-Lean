import AdS5CFT4.Gauge.NCD3Temperature
/-! Absolute classical thermodynamic density in fixed open-string
coordinates, using the original MR quantized D3 charge R⁴=4πg_sN
and IIB G10 in the gs_IR-normalized Einstein metric. The charge/flux
assignment through TsT is the original classical string duality input,
not a proof of RR quantization from the local NS Buscher computation. -/
noncomputable section
namespace AdS5CFT4.Gauge.NCD3
open Real
theorem physical_thermal {α R gs G H:ℝ}(ap:0<α)(rp:0<R)(gp:0<gs)(Gp:0<G)(hp:0<H)
    (N:ℕ)(flux:R^4=4*π*gs*N)(newton:16*π*G=(2*π)^7*gs^2*α^4)(β:ℝ):
    entropy (α*R^2) β H G=π^2*(N:ℝ)^2*(temperature H)^3/2 ∧
    Eexcess (α*R^2) H G=3*π^2*(N:ℝ)^2*(temperature H)^4/8 ∧
    Fexcess (α*R^2) H G= -π^2*(N:ℝ)^2*(temperature H)^4/8:=by
  have J:G=8*π^6*gs^2*α^4:=by
    apply (mul_left_cancel₀ (show 16*π≠0 by positivity))
    rw [newton]
    ring
  have S:(α*R^2)^4/G=2*(N:ℝ)^2/π^4:=by
    rw [J,mul_pow,←pow_mul,show (2*4:ℕ)=4*2 by decide,pow_mul,flux]
    field_simp [gp.ne',ap.ne',pi_ne_zero] <;>ring
  have K:0<α*R^2:=by positivity
  rw [entropy,actual_horizon_area K hp]
  unfold Eexcess Fexcess temperature
  constructor
  · calc
      _=(π^3*H^3/4)*((α*R^2)^4/G):=by ring
      _=_:=by rw [S];field_simp [pi_ne_zero];ring
  · constructor
    · calc
        _=(3*π^2*H^4/16)*((α*R^2)^4/G):=by ring
        _=_:=by rw [S];field_simp [pi_ne_zero];ring
    · calc
        _=(-π^2*H^4/16)*((α*R^2)^4/G):=by ring
        _=_:=by rw [S];field_simp [pi_ne_zero];ring
#print axioms physical_thermal
end AdS5CFT4.Gauge.NCD3
