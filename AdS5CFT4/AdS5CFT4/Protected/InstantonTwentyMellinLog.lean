import AdS5CFT4.Protected.InstantonTwentyOPEChannels
import AdS5CFT4.Protected.HiddenTen3333Barnes
import AdS5CFT4.Perturbative.SphereGammaPole
/-! The actual positive Mellin measures of the two standard
OPE profiles, followed by the true local complex double pole
and independent crossed Barnes coefficient. Its sign is
fixed independently by the real contact short-distance limit. -/
noncomputable section
namespace AdS5CFT4.Protected.InstantonTwentyOPE
open MeasureTheory Filter Set
open AdS5CFT4.Protected.Witten.Contact.Four.Mellin
open AdS5CFT4.Protected.Witten.Contact AdS5CFT4.Protected.Witten.Contact.Four
open AdS5CFT4.SUSY.BetaContour
open AdS5CFT4.SUSY.Hahn AdS5CFT4.Protected.HiddenTen.ThreeRow
open scoped Topology
def powerProfile(k:ℕ)(u v:ℝ):ℝ:=u^k*contactProfile 4 u v

theorem measured_transform(k:ℕ){s t:ℝ}(hs:0<s+k)(ht:0<t)(hst:s+k+t<4):
 (∫ uv:Pair, uv.1^(s-1)*uv.2^(t-1)*powerProfile k uv.1 uv.2 ∂pairs)=
 amplitude 4*(Real.Gamma (s+k)^2*Real.Gamma t^2*Real.Gamma (4-(s+k+t))^2):=by
 let b:Strip:=⟨4,s+k,t,hs,ht,hst⟩
 have hUV:∀ᵐ p:Pair ∂pairs,0<p.1:=Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
 have E:=constant_contact b
 have K:b.k=4-(s+k+t):=by dsimp [b,Strip.k];ring
 have T:(fun uv:Pair=>uv.1^(s-1)*uv.2^(t-1)*powerProfile k uv.1 uv.2)=ᵐ[pairs]
    (fun uv:Pair=>uv.1^(b.s-1)*uv.2^(b.t-1)*contactProfile b.d uv.1 uv.2):=by
  filter_upwards [hUV] with p hp
  have H:p.1^(s-1)*p.1^k=p.1^(s+k-1):=by
    rw [←Real.rpow_natCast,←Real.rpow_add hp]
    congr 1
    ring
  unfold powerProfile;change _=p.1^(s+k-1)*p.2^(t-1)*contactProfile 4 p.1 p.2
  rw [←H]
  ring
 rw [integral_congr_ae T,E,K]

theorem neutral_Mellin {s t:ℝ}(hs:0<s+2)(ht:0<t)(hst:s+2+t<4):
 (∫ uv:Pair, uv.1^(s-1)*uv.2^(t-1)*neutral uv.1 uv.2 ∂pairs)=
 amplitude 4*(Real.Gamma (s+2)^2*Real.Gamma t^2*Real.Gamma (4-(s+2+t))^2):=by
 exact measured_transform 2 hs ht hst

theorem charged_Mellin {s t:ℝ}(hs:0<s+4)(ht:0<t)(hst:s+4+t<4):
 (∫ uv:Pair, uv.1^(s-1)*uv.2^(t-1)*charged uv.1 uv.2 ∂pairs)=
 amplitude 4*(Real.Gamma (s+4)^2*Real.Gamma t^2*Real.Gamma (4-(s+4+t))^2):=by
 exact measured_transform 4 hs ht hst

def analyticGamma(k:ℕ)(s t:ℂ):ℂ:=
 Complex.Gamma (s+k)^2*Complex.Gamma t^2*Complex.Gamma (4-(s+k+t))^2

lemma actual_crossed(y:ℝ):
 Complex.Gamma (2+freq y)^2*Complex.Gamma (2-freq y)^2=(pair 2 2 y)^2:=by
 unfold pair
 norm_num;ring

theorem measured_Barnes:
 (∫y,Complex.Gamma (2+freq y)^2*Complex.Gamma (2-freq y)^2)=9/35:=by
 simp_rw [actual_crossed,pow_two]
 rw [barnes (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
 unfold four
 norm_num [show Real.Gamma (4:ℝ)=6 by rw [show (4:ℝ)=((3:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial],
  show Real.Gamma (8:ℝ)=5040 by rw [show (8:ℝ)=((7:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial]]

theorem Barnes_coefficient:
 (amplitude 4:ℂ)*(∫y,Complex.Gamma (2+freq y)^2*Complex.Gamma (2-freq y)^2)=
 ((Real.pi^2/84):ℂ):=by
 rw [measured_Barnes,AdS5CFT4.Localization.BPSTTwentyMellin.coefficient]
 push_cast
 ring

theorem outer_pole:
 Tendsto (fun w:ℂ=>w^2*Complex.Gamma w^2) (𝓝[≠] 0) (𝓝 1):=by
 have T:=AdS5CFT4.Perturbative.Sphere.gamma_pole 0
 norm_num [AdS5CFT4.Perturbative.Sphere.puncturedGamma] at T
 have H:=T.pow 2
 norm_num at H
 exact H.congr' (Eventually.of_forall (fun w=>by simp [AdS5CFT4.Perturbative.Sphere.puncturedGamma] <;>ring))

#print axioms neutral_Mellin
#print axioms charged_Mellin
#print axioms measured_Barnes
#print axioms Barnes_coefficient
#print axioms outer_pole
end AdS5CFT4.Protected.InstantonTwentyOPE
