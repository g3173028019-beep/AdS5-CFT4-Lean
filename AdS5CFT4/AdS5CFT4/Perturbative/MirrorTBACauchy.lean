import AdS5CFT4.Perturbative.XXXHalfFilledLieb
import AdS5CFT4.Perturbative.MirrorTBAUniversalKernel

/-! The actual rational mirror bound-state kernel K_Q of Eq.(3.5)
in arXiv:0907.2647, read from the original physical scattering ratio
by its true logarithmic derivative. Reuse the independently integrated
Cauchy/Fourier kernel to prove the exact convolution semigroup. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MirrorTBA
open Real Complex MeasureTheory
open scoped FourierTransform Convolution
open XXX.HalfFilled (decay cauchy_L1 cauchy_cont cauchy_fourier decay_L1
  conv conv_read conv_transform conv_L1 conv_cont cauchy_mass)
set_option backward.isDefEq.respectTransparency false

def rationalS(G Q:ℝ)(z:ℂ):ℂ:=(z-I*(Q/G:ℝ))/(z+I*(Q/G:ℝ))

def KQ(G Q u:ℝ):ℂ:=((G*Q/(π*(Q^2+G^2*u^2)):ℝ):ℂ)

theorem KQ_cauchy {G Q:ℝ}(H:0<G)(J:0<Q):KQ G Q=XXX.HalfFilled.cauchy (Q/G):=by
  funext u
  have E:G*Q/(π*(Q^2+G^2*u^2))=(Q/G)/(π*((Q/G)^2+u^2)):=by
    field_simp [H.ne',pi_ne_zero,show Q^2+G^2*u^2≠0 by positivity,
      show (Q/G)^2+u^2≠0 by positivity] <;>ring
  exact congrArg (fun t:ℝ=>(t:ℂ)) E

theorem physical_logderivative {G Q:ℝ}(H:0<G)(J:0<Q)(u:ℝ):
    deriv (rationalS G Q) (u:ℂ)/(rationalS G Q (u:ℂ))/(2*π*I)=KQ G Q u:=by
  let w:ℝ:=Q/G
  have W:0<w:=div_pos J H
  have A:(u:ℂ)+I*(w:ℂ)≠0:=by
    intro E
    have F:=congrArg Complex.im E
    simp at F
    exact W.ne' F
  have B:(u:ℂ)-I*(w:ℂ)≠0:=by
    intro E
    have F:=congrArg Complex.im E
    simp at F
    exact W.ne' F
  have D:HasDerivAt (rationalS G Q) ((1*((u:ℂ)+I*(w:ℂ))-((u:ℂ)-I*(w:ℂ))*1)/
      (((u:ℂ)+I*(w:ℂ))^2)) (u:ℂ):=
    ((hasDerivAt_id (u:ℂ)).sub_const (I*(w:ℂ))).div
      ((hasDerivAt_id (u:ℂ)).add_const (I*(w:ℂ))) A
  rw [D.deriv,KQ_cauchy H J]
  change ((1*((u:ℂ)+I*(w:ℂ))-((u:ℂ)-I*(w:ℂ))*1)/(((u:ℂ)+I*(w:ℂ))^2))/
    (((u:ℂ)-I*(w:ℂ))/((u:ℂ)+I*(w:ℂ)))/(2*π*I)=
    ((w/(π*(w^2+u^2)):ℝ):ℂ)
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_pow]
  have P:(w:ℂ)^2+(u:ℂ)^2≠0:=by exact_mod_cast (show w^2+u^2≠0 by positivity)
  field_simp [A,B,Complex.I_ne_zero,Complex.ofReal_ne_zero.mpr pi_ne_zero,P]
  <;>ring_nf <;>simp [Complex.I_sq] <;>ring

theorem KQ_L1 {G Q:ℝ}(H:0<G)(J:0<Q):Integrable (KQ G Q):=by
  rw [KQ_cauchy H J]
  exact cauchy_L1 (div_pos J H)

theorem KQ_cont {G Q:ℝ}(H:0<G)(J:0<Q):Continuous (KQ G Q):=by
  rw [KQ_cauchy H J]
  exact cauchy_cont (div_pos J H)

theorem KQ_mass {G Q:ℝ}(H:0<G)(J:0<Q):∫u:ℝ,KQ G Q u=1:=by
  rw [KQ_cauchy H J]
  exact cauchy_mass (div_pos J H)

theorem decay_add(w v ξ:ℝ):decay w ξ*decay v ξ=decay (w+v) ξ:=by
  unfold decay
  rw [←Complex.ofReal_mul,←Real.exp_add]
  rw [show -2*π*w*|ξ| + -2*π*v*|ξ| = -2*π*(w+v)*|ξ| by ring]

theorem KQ_semigroup {G Q R:ℝ}(H:0<G)(J:0<Q)(K:0<R):
    (KQ G Q ⋆[ContinuousLinearMap.mul ℂ ℂ] KQ G R)=KQ G (Q+R):=by
  have W:0<Q/G:=div_pos J H
  have V:0<R/G:=div_pos K H
  rw [KQ_cauchy H J,KQ_cauchy H K,KQ_cauchy H (add_pos J K),add_div]
  change conv (Q/G) (XXX.HalfFilled.cauchy (R/G))=XXX.HalfFilled.cauchy (Q/G+R/G)
  have E:𝓕 (conv (Q/G) (XXX.HalfFilled.cauchy (R/G)))=decay (Q/G+R/G):=by
    funext ξ
    rw [conv_transform W (cauchy_L1 V),cauchy_fourier V,decay_add]
  have F:𝓕 (XXX.HalfFilled.cauchy (Q/G+R/G))=decay (Q/G+R/G):=funext (cauchy_fourier (add_pos W V))
  have M:𝓕⁻ (𝓕 (conv (Q/G) (XXX.HalfFilled.cauchy (R/G))))=conv (Q/G) (XXX.HalfFilled.cauchy (R/G)):=
    (conv_cont W (cauchy_L1 V)).fourierInv_fourier_eq (conv_L1 W (cauchy_L1 V))
      (E.symm ▸ decay_L1 (add_pos W V))
  have N:𝓕⁻ (𝓕 (XXX.HalfFilled.cauchy (Q/G+R/G)))=XXX.HalfFilled.cauchy (Q/G+R/G):=
    (cauchy_cont (add_pos W V)).fourierInv_fourier_eq (cauchy_L1 (add_pos W V))
      (F.symm ▸ decay_L1 (add_pos W V))
  rw [E] at M
  rw [F] at N
  exact M.symm.trans N

#print axioms physical_logderivative
#print axioms KQ_semigroup
end AdS5CFT4.Perturbative.MirrorTBA
