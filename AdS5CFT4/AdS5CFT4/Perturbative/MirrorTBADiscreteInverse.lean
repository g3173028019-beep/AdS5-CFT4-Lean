import AdS5CFT4.Perturbative.MirrorTBACauchy
import AdS5CFT4.Perturbative.MirrorTBASechFourier

/-! Actual deconvolution on the mirror bound-state charge lattice:
K_Q=s⋆(K_{Q−1}+K_{Q+1}) in the interior and K_1=s+s⋆K_2
at the lower boundary. These are identities of genuine continuous
integrable kernels; the δ boundary is not a regular K_0. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MirrorTBA
open Real Complex MeasureTheory
open scoped FourierTransform
open XXX.HalfFilled (rootDensity decay decay_L1 cauchy_fourier phase_L1)
open AdS4CFT3.MellinContactDoubleFourier (formula phase)
set_option backward.isDefEq.respectTransparency false

def kScale(G ξ:ℝ):ℝ:=2*π*|ξ|/G

theorem sech_multiplier {G:ℝ}(H:0<G)(ξ:ℝ):
    rootDensity (ξ/(G/2))=(((Real.exp (kScale G ξ)+Real.exp (-kScale G ξ))⁻¹:ℝ):ℂ):=by
  have P:π*(ξ/(G/2))=(2*π*ξ/G):=by field_simp [H.ne'] <;>ring
  have E:|2*π*ξ/G|=kScale G ξ:=by
    unfold kScale
    rw [abs_div,abs_of_pos H,abs_mul,abs_of_pos (by positivity:0<2*π)]
  unfold rootDensity
  rw [P,←Real.cosh_abs,E,Real.cosh_eq]
  congr 1
  ring

theorem decay_multiplier {G:ℝ}(H:0<G)(Q ξ:ℝ):
    decay (Q/G) ξ=(Real.exp (-Q*kScale G ξ):ℂ):=by
  unfold decay kScale
  congr 2
  field_simp [H.ne'] <;>ring

theorem multiplier_interior {G:ℝ}(H:0<G)(Q ξ:ℝ):
    rootDensity (ξ/(G/2))*(decay ((Q-1)/G) ξ+decay ((Q+1)/G) ξ)=decay (Q/G) ξ:=by
  rw [sech_multiplier H,decay_multiplier H,decay_multiplier H,decay_multiplier H]
  let t:=kScale G ξ
  have D:Real.exp t+Real.exp (-t)≠0:=by positivity
  change (((Real.exp t+Real.exp (-t))⁻¹:ℝ):ℂ)*
    ((Real.exp (-(Q-1)*t):ℂ)+(Real.exp (-(Q+1)*t):ℂ))=(Real.exp (-Q*t):ℂ)
  rw [show -(Q-1)*t= -Q*t+t by ring,show -(Q+1)*t= -Q*t+(-t) by ring,
    Real.exp_add,Real.exp_add]
  simp only [Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr D,show (Real.exp t:ℂ)+(Real.exp (-t):ℂ)≠0 by exact_mod_cast D]
  <;>ring_nf
  rw [←add_mul,mul_inv_cancel₀ (show (Real.exp t:ℂ)+(Real.exp (-t):ℂ)≠0 by exact_mod_cast D)]

theorem multiplier_boundary {G:ℝ}(H:0<G)(ξ:ℝ):
    rootDensity (ξ/(G/2))*(1+decay (2/G) ξ)=decay (1/G) ξ:=by
  have T:=multiplier_interior H 1 ξ
  simpa only [sub_self,zero_div,decay,zero_mul,mul_zero,neg_zero,Real.exp_zero,Complex.ofReal_one,one_add_one_eq_two] using T

theorem KQ_transform {G Q:ℝ}(H:0<G)(J:0<Q)(ξ:ℝ):
    𝓕 (KQ G Q) ξ=decay (Q/G) ξ:=by
  rw [KQ_cauchy H J,cauchy_fourier (div_pos J H)]

theorem physical_fourier_add {f g:ℝ→ℂ}(F:Integrable f)(G:Integrable g)(ξ:ℝ):
    𝓕 (f+g) ξ=𝓕 f ξ+𝓕 g ξ:=by
  rw [formula,formula,formula]
  simp only [Pi.add_apply,mul_add]
  exact integral_add (phase_L1 F _) (phase_L1 G _)

theorem restoreKQ {G Q:ℝ}(H:0<G)(J:0<Q){f:ℝ→ℂ}
    (F:Integrable f)(C:Continuous f)(E:∀ξ,𝓕 f ξ=decay (Q/G) ξ):
    f=KQ G Q:=by
  have A:𝓕 f=decay (Q/G):=funext E
  have B:𝓕 (KQ G Q)=decay (Q/G):=funext (KQ_transform H J)
  have T:=C.fourierInv_fourier_eq F (A.symm ▸ decay_L1 (div_pos J H))
  have U:=(KQ_cont H J).fourierInv_fourier_eq (KQ_L1 H J) (B.symm ▸ decay_L1 (div_pos J H))
  rw [A] at T
  rw [B] at U
  exact T.symm.trans U

theorem actual_charge_interior {G Q:ℝ}(H:0<G)(J:1<Q):
    sConv G (KQ G (Q-1)+KQ G (Q+1))=KQ G Q:=by
  have A:0<Q-1:=by linarith
  have B:0<Q+1:=by linarith
  have F:Integrable (KQ G (Q-1)+KQ G (Q+1)):=(KQ_L1 H A).add (KQ_L1 H B)
  apply restoreKQ H (by linarith) (sConv_L1 H F) (sConv_cont H F)
  intro ξ
  rw [sConv_transform H F,physical_fourier_add (KQ_L1 H A) (KQ_L1 H B),
    KQ_transform H A,KQ_transform H B,multiplier_interior H]

theorem actual_charge_boundary {G:ℝ}(H:0<G):
    sReal G+sConv G (KQ G 2)=KQ G 1:=by
  have F:Integrable (KQ G 2):=KQ_L1 H (by norm_num)
  apply restoreKQ H (by norm_num) ((sReal_L1 H).add (sConv_L1 H F)) ((sReal_cont G).add (sConv_cont H F))
  intro ξ
  rw [physical_fourier_add (sReal_L1 H) (sConv_L1 H F),sReal_transform H,sConv_transform H F,
    KQ_transform H (by norm_num),show rootDensity (ξ/(G/2))+rootDensity (ξ/(G/2))*decay (2/G) ξ=
      rootDensity (ξ/(G/2))*(1+decay (2/G) ξ) by ring]
  exact multiplier_boundary H ξ

#print axioms actual_charge_interior
#print axioms actual_charge_boundary
end AdS5CFT4.Perturbative.MirrorTBA
