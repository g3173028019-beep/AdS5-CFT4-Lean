import AdS5CFT4.Gauge.SKShearMomentum
/-! A genuine selected real-time shear fluctuation--dissipation bridge.
The symmetric-contour mixed coefficient was derived by differentiating the
actual bulk radial modes. Conversion to Wightman contour uses the physical
σ=β/2 → σ=0 shift (Herzog--Son hep-th/0212072), not arbitrary extra thermal
factors. All contact terms in GR and GA that are real and equal drop out. -/
noncomputable section
namespace AdS5CFT4.Gauge.SKShear
open Complex
open scoped ComplexConjugate
open AdS5CFT4.Gauge.HotShear AdS5CFT4.Gauge.ShearVolterra
open AdS5CFT4.Moduli.Black

def spectral(GR:ℂ):ℝ:= -2*GR.im
def less(q:ℝ)(GR:ℂ):ℂ:= -I*(q:ℂ)*M12 q GR (conj GR)
def greater(q:ℝ)(GR:ℂ):ℂ:= -I*(q:ℂ)⁻¹*M12 q GR (conj GR)
def noise(q:ℝ)(GR:ℂ):ℝ:=(greater q GR+less q GR).re/2

theorem spectral_difference(GR:ℂ):conj GR-GR=I*(spectral GR:ℂ):=by
  apply Complex.ext <;> simp [spectral,Complex.mul_re,Complex.mul_im] <;>ring

theorem wightman_actual {q:ℝ}(q0:0<q)(q1:q<1)(GR:ℂ):
    less q GR=(n q*spectral GR:ℝ) ∧
    greater q GR=((1+n q)*spectral GR:ℝ):=by
  obtain ⟨hn,H,J,K⟩:=n_relations q0 q1
  have E:(q:ℂ)*(c q:ℂ)=(n q:ℂ):=by exact_mod_cast H
  have F:(q:ℂ)⁻¹*(c q:ℂ)=((1+n q:ℝ):ℂ):=by
    rw [←Complex.ofReal_inv,←Complex.ofReal_mul,←div_eq_inv_mul,J]
  unfold less greater M12
  rw [spectral_difference]
  push_cast
  constructor
  · calc
      -I*(q:ℂ)*((c q:ℂ)*(I*(spectral GR:ℂ)))=
          (-I*I)*((q:ℂ)*(c q:ℂ))*(spectral GR:ℂ):=by ring
      _=_:=by rw [E];simp
  · calc
      -I*(q:ℂ)⁻¹*((c q:ℂ)*(I*(spectral GR:ℂ)))=
          (-I*I)*((q:ℂ)⁻¹*(c q:ℂ))*(spectral GR:ℂ):=by ring
      _=_:=by rw [F];simp

theorem KMS_and_FDT {q:ℝ}(q0:0<q)(q1:q<1)(GR:ℂ):
    less q GR=(q:ℂ)^2*greater q GR ∧
    greater q GR-less q GR=(spectral GR:ℂ) ∧
    noise q GR= -(1+2*n q)*GR.im:=by
  obtain ⟨A,B⟩:=wightman_actual q0 q1 GR
  rw [A,B]
  have D:1-q^2≠0:=by exact_mod_cast qden q0 q1
  have R:n q=q^2*(1+n q):=by unfold n;field_simp [D] <;> ring
  refine ⟨?_,?_,?_⟩
  · push_cast
    have Rz:(n q:ℂ)=(q:ℂ)^2*(1+(n q:ℂ)):=by exact_mod_cast R
    linear_combination (spectral GR:ℂ)*Rz
  · push_cast;ring
  · unfold noise;rw [A,B,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re];unfold spectral;ring

theorem actual_KMS_imaginary {L H G ω x:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(ωp:0<ω)(hx:0<x)(h1:x<1)
    (small:‖freq L H ω‖<1/4):
    let q:=thermalQ (ω/κ L H)
    let GR:=responseAt L H G ω x
    less q GR=(Real.exp (-ω/hawkingT L H):ℂ)*greater q GR ∧
    noise q GR= -(1+2*n q)*GR.im ∧
    0≤noise q GR:=by
  dsimp
  have ap:0<ω/κ L H:=div_pos ωp (κ_pos Lp Hp)
  obtain ⟨q0,q1⟩:=q_range ap
  have F:=KMS_and_FDT q0 q1 (responseAt L H G ω x)
  have qsq:thermalQ (ω/κ L H)^2=Real.exp (-ω/hawkingT L H):=by
    rw [physical_q Lp Hp,pow_two,←Real.exp_add]
    congr 1;ring
  refine ⟨?_,F.2.2,?_⟩
  · rw [F.1,←Complex.ofReal_pow,qsq]
  · rw [F.2.2]
    have absorb:=cutoff_absorption Lp Hp Gp ωp.ne' hx h1.le small
    have P:0≤-(responseAt L H G ω x).im/ω:=by
      rw [absorb]
      apply div_nonneg _ (Complex.normSq_nonneg _)
      unfold area;positivity
    have J:0≤-(responseAt L H G ω x).im:=by
      have K:=mul_nonneg P ωp.le
      simpa [div_mul_cancel₀ _ ωp.ne'] using K
    have N:0≤n (thermalQ (ω/κ L H)):=(n_relations q0 q1).1
    rw [neg_mul,←mul_neg]
    exact mul_nonneg (show 0≤1+2*n (thermalQ (ω/κ L H)) by positivity) J

#print axioms wightman_actual
#print axioms KMS_and_FDT
#print axioms actual_KMS_imaginary
end AdS5CFT4.Gauge.SKShear
