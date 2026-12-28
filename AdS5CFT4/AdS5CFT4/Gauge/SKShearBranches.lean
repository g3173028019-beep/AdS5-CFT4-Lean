import AdS5CFT4.Gauge.SKShearKruskal
import AdS5CFT4.Gauge.HTLRetarded
/-! Actual logarithmic branch continuation in the Kruskal half-plane.
Reuse only the already checked mathematical complex-log boundary limits.
The Unruh/Hartle--Hawking positive-frequency rule (analytic lower half U,V,
negative upper) is the separate physical prescription of Herzog--Son
hep-th/0212072 Eqs.(20)--(23), not a proof of global state preparation. -/
noncomputable section
namespace AdS5CFT4.Gauge.SKShear
open Real Filter Set AdS5CFT4.Gauge.HTL AdS5CFT4.Moduli.Black
open scoped Topology

def below(s ε:ℝ):ℂ:=(s:ℂ)-Complex.I*(ε:ℂ)
def thermalQ(α:ℝ):ℝ:=exp (-π*α)

theorem power_holomorphic (c:ℂ):DifferentiableOn ℂ (logPower c) {z:ℂ|z.im≠0}:=by
  intro z h
  have H:z∈Complex.slitPlane:=Or.inr h
  exact ((Complex.hasDerivAt_log H).const_mul c).cexp.differentiableAt.differentiableWithinAt

theorem below_limit(s:ℝ):Tendsto (below s) (𝓝[>] (0:ℝ)) (𝓝 (s:ℂ)):=by
  have C:Continuous (below s):=by unfold below;fun_prop
  have T:Tendsto (below s) (𝓝[>] (0:ℝ)) (𝓝 (below s 0)):=C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa [below] using T

theorem negative_below_log {s:ℝ}(p:s<0):
    Tendsto (fun ε=>Complex.log (below s ε)) (𝓝[>] (0:ℝ)) (𝓝 ((Real.log (-s):ℂ)-π*Complex.I)):=by
  have F:Tendsto (below s) (𝓝[>] (0:ℝ)) (𝓝[{z:ℂ|z.im<0}] (s:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr;refine ⟨below_limit s,?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε (h:0<ε)
    change (below s ε).im<0
    simp [below,h]
  have A:=Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z:=(s:ℂ)) (by simpa using p) (by simp)
  simpa [Complex.norm_real,abs_of_neg p,Function.comp_def] using A.comp F

theorem positive_below_log {s:ℝ}(p:0<s):
    Tendsto (fun ε=>Complex.log (below s ε)) (𝓝[>] (0:ℝ)) (𝓝 (Real.log s:ℂ)):=by
  have H:(s:ℂ)∈Complex.slitPlane:=Or.inl (by simpa using p)
  have A:=(Complex.hasDerivAt_log H).continuousAt.tendsto.comp (below_limit s)
  simpa [Function.comp_def,Complex.ofReal_log p.le] using A

theorem upper_power {r:ℝ}(h:0<r)(σ:ℝ):
    Tendsto (fun ε=>logPower (Complex.I*(σ:ℂ)) (freq (-r) ε)) (𝓝[>] (0:ℝ))
      (𝓝 ((exp (-π*σ):ℂ)*logPower (Complex.I*(σ:ℂ)) r)):=by
  have L:=log_negative_limit (show -r<0 by linarith)
  have T:=(Complex.continuous_exp.continuousAt.tendsto.comp (L.const_mul (Complex.I*(σ:ℂ))))
  unfold logPower
  convert T using 1
  · rfl
  · congr 1;rw [←Complex.ofReal_log h.le,Complex.ofReal_exp,←Complex.exp_add]
    congr 1;push_cast;simp only [neg_neg];ring_nf;simp [Complex.I_sq] <;> ring

theorem lower_power {r:ℝ}(h:0<r)(σ:ℝ):
    Tendsto (fun ε=>logPower (Complex.I*(σ:ℂ)) (below (-r) ε)) (𝓝[>] (0:ℝ))
      (𝓝 ((exp (π*σ):ℂ)*logPower (Complex.I*(σ:ℂ)) r)):=by
  have L:=negative_below_log (show -r<0 by linarith)
  have T:=(Complex.continuous_exp.continuousAt.tendsto.comp (L.const_mul (Complex.I*(σ:ℂ))))
  unfold logPower
  convert T using 1
  · rfl
  · congr 1;rw [←Complex.ofReal_log h.le,Complex.ofReal_exp,←Complex.exp_add]
    congr 1;push_cast;simp only [neg_neg];ring_nf;simp [Complex.I_sq] <;> ring

/-- The two selected analytic sheet weights: incoming-positive mode V^{-iα}
continued through the lower V half plane and outgoing-negative mode
(-U)^{iα} continued through upper U (lower −U) half plane. -/
theorem incoming_positive_weight {r:ℝ}(h:0<r)(α:ℝ):
    Tendsto (fun ε=>incoming α (below (-r) ε)) (𝓝[>] (0:ℝ))
      (𝓝 ((thermalQ α:ℂ)*incoming α r)):=by
  convert lower_power h (-α) using 1 <;>simp [incoming,thermalQ] <;>ring

theorem outgoing_negative_weight {r:ℝ}(h:0<r)(α:ℝ):
    Tendsto (fun ε=>outgoing α (below (-r) ε)) (𝓝[>] (0:ℝ))
      (𝓝 (((thermalQ α)⁻¹:ℂ)*outgoing α r)):=by
  simpa [outgoing,thermalQ,←Real.exp_neg,Complex.exp_neg] using lower_power h α

theorem physical_q {L H:ℝ}(Lp:0<L)(Hp:0<H)(ω:ℝ):
    thermalQ (ω/κ L H)=exp (-ω/(2*hawkingT L H)):=by
  unfold thermalQ
  rw [κ_temperature Lp Hp]
  congr 1;field_simp [Real.pi_ne_zero,show hawkingT L H≠0 by unfold hawkingT;positivity] <;> ring
#print axioms upper_power
#print axioms lower_power
#print axioms incoming_positive_weight
#print axioms outgoing_negative_weight
end AdS5CFT4.Gauge.SKShear
