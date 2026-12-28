import AdS5CFT4.Localization.BPSTTwentyCurrent
import AdS5CFT4.Protected.ContactMellinAmplitude
/-! # An unsuppressed polynomial in the selected one-instanton 20′ Mellin channel
The measured wedge factor x₁₂⁴x₃₄⁴ reduces the external *physical* weight
back to two and shifts the positive s transform of the true D₄₄₄₄ by two.
It would be incorrect to report just the constant bare D₄₄₄₄ amplitude. -/
open Real MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.BPSTTwentyMellin
open AdS5CFT4.Protected.Witten.Contact AdS5CFT4.Protected.Witten.Contact.Four
open AdS5CFT4.Protected.Witten.Contact.Four.Mellin BPSTTwentyCurrent
def reduced (u v:ℝ) := u^2*contactProfile 4 u v
theorem position {x:x4} (hs:separated (x 0) (x 1) (x 2) (x 3)) :
    original x=(((dist (x 0) (x 2)*dist (x 1) (x 3))^4)⁻¹*
      reduced (U (x 0) (x 1) (x 2) (x 3)) (V (x 0) (x 1) (x 2) (x 3)):ℝ) := by
  rw [four,physical_contact (by norm_num : (1:ℝ)<4) hs]
  rw [←Complex.ofReal_mul];apply congrArg (fun a:ℝ ↦(a:ℂ))
  unfold reduced pre U;norm_num [Real.rpow_ofNat];ring
def strip (s t:ℝ) (hs:0<s) (ht:0<t) (hst:s+t<2) : Strip := ⟨4,s+2,t,by linarith,ht,by linarith⟩
theorem coefficient : amplitude 4=5*π^2/108 := by
  have h₄ : Gamma 4=6 := by norm_num [Nat.factorial]
  have h₆ : Gamma 6=120 := by norm_num [Nat.factorial]
  norm_num [amplitude,h₄,h₆];ring
theorem moment {s t:ℝ} (hs:0<s) (ht:0<t) (hst:s+t<2) :
    (∫ uv:Pair,uv.1^(s-1)*uv.2^(t-1)*reduced uv.1 uv.2 ∂pairs) =
      ((5*π^2/108)*s^2*(s+1)^2)*(Gamma s^2*Gamma t^2*Gamma (2-s-t)^2) := by
  let b:=strip s t hs ht hst
  have hUV:∀ᵐ p:Pair ∂pairs,0<p.1 := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
  have E:=constant_contact b
  have K:b.k=2-s-t:=by unfold Strip.k;dsimp [b,strip];ring
  have T : (fun uv:Pair ↦uv.1^(s-1)*uv.2^(t-1)*reduced uv.1 uv.2) =ᵐ[pairs]
      (fun uv:Pair ↦uv.1^(b.s-1)*uv.2^(b.t-1)*contactProfile b.d uv.1 uv.2) := by
    filter_upwards [hUV] with p hp
    have H:p.1^(s-1)*p.1^2=p.1^(s+2-1) := by rw [←Real.rpow_two,←Real.rpow_add hp];congr 1;ring
    unfold reduced;change _=p.1^(s+2-1)*p.2^(t-1)*contactProfile 4 p.1 p.2
    rw [←H];ring
  rw [integral_congr_ae T,E,K];change amplitude 4*(Gamma (s+2)^2*Gamma t^2*Gamma (2-s-t)^2)=_
  rw [coefficient,show s+2=s+1+1 by ring,Gamma_add_one (by linarith : s+1≠0),Gamma_add_one hs.ne'];ring
theorem stripped {s t:ℝ} (hs:0<s) (ht:0<t) (hst:s+t<2) :
    (∫ uv:Pair,uv.1^(s-1)*uv.2^(t-1)*reduced uv.1 uv.2 ∂pairs)/
      (Gamma s^2*Gamma t^2*Gamma (2-s-t)^2)=(5*π^2/108)*s^2*(s+1)^2 := by
  rw [moment hs ht hst];exact mul_div_cancel_right₀ _ (by have A:=Gamma_pos_of_pos hs;have B:=Gamma_pos_of_pos ht;have C:=Gamma_pos_of_pos (by linarith : 0<2-s-t);positivity)
#print axioms position
#print axioms stripped
end AdS5CFT4.Localization.BPSTTwentyMellin

