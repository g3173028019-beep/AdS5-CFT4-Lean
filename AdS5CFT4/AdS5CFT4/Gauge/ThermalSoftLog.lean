import AdS5CFT4.Gauge.ThermalSoftSunset
import AdS5CFT4.Gauge.ThermalRingPhysical
/-! Selected leading soft logarithm in the dimensionally reduced N=4
thermal free energy. The diagram weights d_A N g_E² m_E² and
6 d_A N g_E² m_S² are the separate EFT input from Andersen--Du--Strickland--
Tantary arXiv:2111.12160 Eq.(52) (log terms only, not their evaluation),
with leading N g_E²=λT. The reference Λ is the coordinate-space subtraction
scale. Pole/matching constants, hard contribution and finite soft pieces are
not declared proved here. The actual regulated relative sunset and its
logarithm were computed independently in ThermalSoftSunset. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalSoft
open Real Filter Set AdS5CFT4.Gauge.ThermalRing
open scoped Topology

def softLog(T ℓ Λ:ℝ)(N:ℕ):ℝ:=T*(adjDim N*ℓ*T)*
    ((mE T ℓ)^2*softSunset (mE T ℓ) Λ+6*(mS T ℓ)^2*softSunset (mS T ℓ) Λ)

theorem mass_log {T ℓ Λ:ℝ}(Tp:0<T)(Lp:0<ℓ)(Rp:0<Λ):
    log (Λ/(2*(T*sqrt ℓ)))= log (Λ/(2*T))-log ℓ/2:=by
  have S:sqrt ℓ≠0:= (sqrt_pos.2 Lp).ne'
  have A:Λ/(2*(T*sqrt ℓ))=Λ/(2*T)/sqrt ℓ:=by ring
  rw [A,Real.log_div (by positivity :Λ/(2*T)≠0) S,Real.log_sqrt Lp.le]

theorem mass_logs {T ℓ Λ:ℝ}(Tp:0<T)(Lp:0<ℓ)(Rp:0<Λ):
    log (Λ/(2*mS T ℓ))=log (Λ/(2*T))-log ℓ/2 ∧
    log (Λ/(2*mE T ℓ))=log (Λ/(2*T))-log ℓ/2-log 2/2:=by
  constructor
  · exact mass_log Tp Lp Rp
  · unfold mE
    rw [mass_log Tp (by positivity :0<2*ℓ) Rp,Real.log_mul (by norm_num : (2:ℝ)≠0) Lp.ne'];ring

theorem actual_soft_log {T ℓ Λ:ℝ}(Tp:0<T)(Lp:0<ℓ)(Rp:0<Λ)(N:ℕ):
    softLog T ℓ Λ N=adjDim N*ℓ^2*T^4/(16*π^2)*(8*log (Λ/(2*T))-log 2-4*log ℓ):=by
  obtain ⟨S,E⟩:=mass_logs Tp Lp Rp
  have H:mE T ℓ>0:=by unfold mE;positivity
  have K:mS T ℓ>0:=by unfold mS;positivity
  have A:(mE T ℓ)^2=2*ℓ*T^2:=by unfold mE;rw [mul_pow,Real.sq_sqrt (by positivity)];ring
  have B:(mS T ℓ)^2=ℓ*T^2:=by unfold mS;rw [mul_pow,Real.sq_sqrt Lp.le];ring
  unfold softLog
  rw [soft_sunset H Rp,soft_sunset K Rp,E,S,A,B];ring

theorem exact_scale_response {T ℓ Λ Λ2:ℝ}(Tp:0<T)(Lp:0<ℓ)(Rp:0<Λ)(Sp:0<Λ2)(N:ℕ):
    softLog T ℓ Λ2 N-softLog T ℓ Λ N=adjDim N*ℓ^2*T^4/(2*π^2)*log (Λ2/Λ):=by
  rw [actual_soft_log Tp Lp Sp N,actual_soft_log Tp Lp Rp N]
  rw [Real.log_div Sp.ne' (by positivity :2*T≠0),Real.log_div Rp.ne' (by positivity :2*T≠0),Real.log_div Sp.ne' Rp.ne']
  ring

theorem true_log_coefficient {T Λ:ℝ}(Tp:0<T)(Rp:0<Λ)(N:ℕ):
    Tendsto (fun ℓ=>softLog T ℓ Λ N/(ℓ^2*log ℓ)) (𝓝[>] (0:ℝ)) (𝓝 (-(adjDim N*T^4)/(4*π^2))):=by
  let C:=adjDim N*T^4/(16*π^2)
  let D:=8*log (Λ/(2*T))-log 2
  have A: Tendsto (fun ℓ=>D/log ℓ) (𝓝[>] (0:ℝ)) (𝓝 0):=Real.tendsto_log_nhdsGT_zero.const_div_atBot D
  have B: Tendsto (fun ℓ=>C*(D/log ℓ-4)) (𝓝[>] (0:ℝ)) (𝓝 (-(adjDim N*T^4)/(4*π^2))):=by
    convert ((A.sub_const 4).const_mul C) using 1
    congr 1;unfold C;ring
  apply B.congr'
  have H:∀ᶠ ℓ:ℝ in 𝓝[>] 0,ℓ<1:=nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [self_mem_nhdsWithin,H] with ℓ (h:0<ℓ) h1
  rw [actual_soft_log Tp h Rp N]
  unfold C D
  field_simp [h.ne',(log_neg h h1).ne,Real.pi_ne_zero]
#print axioms actual_soft_log
#print axioms exact_scale_response
#print axioms true_log_coefficient
end AdS5CFT4.Gauge.ThermalSoft
