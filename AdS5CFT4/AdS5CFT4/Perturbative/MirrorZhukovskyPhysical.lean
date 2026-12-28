import AdS5CFT4.Perturbative.MirrorKinematics
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Literal spectral Zhukovsky variables of arXiv:0907.2647 Eq.3.1–3.3.
G=2g in our short-module convention. This builds the actual two mirror
roots with negative imaginary part from the independently continued
positive mirror shell, rather than assuming the energy or momentum
readout from the spectral ratio. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MirrorZhukovsky
open Real Complex
open MagnonRep.Mirror (massRadius radius_square radius_pos mirrorEnergy)
set_option backward.isDefEq.respectTransparency false

def h(G:ℝ)(Q:ℕ)(v:ℝ):ℝ:=Real.arsinh (massRadius Q v/(2*G))

def uSpec(G:ℝ)(Q:ℕ)(v:ℝ):ℝ:=2*Real.cosh (h G Q v)*v/massRadius Q v

def direction(Q:ℕ)(v:ℝ):ℂ:=((v:ℂ)-I*(Q:ℂ))/(massRadius Q v:ℂ)
def conjugateDirection(Q:ℕ)(v:ℝ):ℂ:=((v:ℂ)+I*(Q:ℂ))/(massRadius Q v:ℂ)

def xMinus(G:ℝ)(Q:ℕ)(v:ℝ):ℂ:=(Real.exp (h G Q v):ℂ)*direction Q v

def xPlus(G:ℝ)(Q:ℕ)(v:ℝ):ℂ:=(Real.exp (-h G Q v):ℂ)*direction Q v

theorem h_pos {G:ℝ}(H:0<G){Q:ℕ}(J:0<Q)(v:ℝ):0<h G Q v:=by
  unfold h
  exact Real.arsinh_pos_iff.mpr (div_pos (radius_pos J v) (by positivity))

theorem h_sinh(G:ℝ)(Q:ℕ)(v:ℝ):Real.sinh (h G Q v)=massRadius Q v/(2*G):=by
  unfold h
  rw [Real.sinh_arsinh]

theorem directions_mul {Q:ℕ}(J:0<Q)(v:ℝ):direction Q v*conjugateDirection Q v=1:=by
  have R:((massRadius Q v:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (radius_pos J v).ne'
  have E:=congrArg (fun x:ℝ=>(x:ℂ)) (radius_square Q v)
  simp only [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_natCast] at E
  unfold direction conjugateDirection
  field_simp [R]
  ring_nf
  simp only [Complex.I_sq,neg_mul,one_mul]
  linear_combination -E

theorem direction_nonzero {Q:ℕ}(J:0<Q)(v:ℝ):direction Q v≠0:=by
  intro E
  have A:=directions_mul J v
  rw [E,zero_mul] at A
  exact zero_ne_one A

theorem xMinus_nonzero(G:ℝ){Q:ℕ}(J:0<Q)(v:ℝ):xMinus G Q v≠0:=by
  unfold xMinus
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (direction_nonzero J v)

theorem xPlus_nonzero(G:ℝ){Q:ℕ}(J:0<Q)(v:ℝ):xPlus G Q v≠0:=by
  unfold xPlus
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (direction_nonzero J v)

theorem xMinus_inverse(G:ℝ){Q:ℕ}(J:0<Q)(v:ℝ):
    (xMinus G Q v)⁻¹=(Real.exp (-h G Q v):ℂ)*conjugateDirection Q v:=by
  apply inv_eq_of_mul_eq_one_right
  unfold xMinus
  rw [show (Real.exp (h G Q v):ℂ)*direction Q v*((Real.exp (-h G Q v):ℂ)*conjugateDirection Q v)=
    ((Real.exp (h G Q v):ℂ)*(Real.exp (-h G Q v):ℂ))*(direction Q v*conjugateDirection Q v) by ring,
    directions_mul J,←Complex.ofReal_mul,←Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one,mul_one]

theorem xPlus_inverse(G:ℝ){Q:ℕ}(J:0<Q)(v:ℝ):
    (xPlus G Q v)⁻¹=(Real.exp (h G Q v):ℂ)*conjugateDirection Q v:=by
  apply inv_eq_of_mul_eq_one_right
  unfold xPlus
  rw [show (Real.exp (-h G Q v):ℂ)*direction Q v*((Real.exp (h G Q v):ℂ)*conjugateDirection Q v)=
    ((Real.exp (-h G Q v):ℂ)*(Real.exp (h G Q v):ℂ))*(direction Q v*conjugateDirection Q v) by ring,
    directions_mul J,←Complex.ofReal_mul,←Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one,mul_one]

theorem xMinus_shell {G:ℝ}(H:0<G){Q:ℕ}(J:0<Q)(v:ℝ):
    xMinus G Q v+(xMinus G Q v)⁻¹=(uSpec G Q v:ℂ)-I*((Q:ℝ)/G:ℝ):=by
  have R:((massRadius Q v:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (radius_pos J v).ne'
  have A:=congrArg (fun t:ℝ=>(t:ℂ)) (h_sinh G Q v)
  rw [Real.sinh_eq] at A
  simp only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat] at A
  rw [xMinus_inverse G J v]
  unfold xMinus direction conjugateDirection uSpec
  rw [Real.cosh_eq]
  simp only [Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp [R,Complex.ofReal_ne_zero.mpr H.ne']
  field_simp [Complex.ofReal_ne_zero.mpr H.ne'] at A
  linear_combination -I*(Q:ℂ)*A

theorem xPlus_shell {G:ℝ}(H:0<G){Q:ℕ}(J:0<Q)(v:ℝ):
    xPlus G Q v+(xPlus G Q v)⁻¹=(uSpec G Q v:ℂ)+I*((Q:ℝ)/G:ℝ):=by
  have R:((massRadius Q v:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (radius_pos J v).ne'
  have A:=congrArg (fun t:ℝ=>(t:ℂ)) (h_sinh G Q v)
  rw [Real.sinh_eq] at A
  simp only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat] at A
  rw [xPlus_inverse G J v]
  unfold xPlus direction conjugateDirection uSpec
  rw [Real.cosh_eq]
  simp only [Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp [R,Complex.ofReal_ne_zero.mpr H.ne']
  field_simp [Complex.ofReal_ne_zero.mpr H.ne'] at A
  linear_combination I*(Q:ℂ)*A

theorem xMinus_im(G:ℝ){Q:ℕ}(J:0<Q)(v:ℝ):(xMinus G Q v).im<0:=by
  have Q0:0<(Q:ℝ):=by exact_mod_cast J
  have R:=radius_pos J v
  unfold xMinus direction
  rw [div_eq_mul_inv,←Complex.ofReal_inv]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,
    Complex.sub_im,Complex.I_re,Complex.I_im,Complex.natCast_re,Complex.natCast_im,
    zero_mul,mul_zero,zero_sub,one_mul,sub_zero,add_zero,zero_add]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (mul_neg_of_neg_of_pos (neg_neg_of_pos Q0) (inv_pos.mpr R))

theorem xPlus_im(G:ℝ){Q:ℕ}(J:0<Q)(v:ℝ):(xPlus G Q v).im<0:=by
  have Q0:0<(Q:ℝ):=by exact_mod_cast J
  have R:=radius_pos J v
  unfold xPlus direction
  rw [div_eq_mul_inv,←Complex.ofReal_inv]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,
    Complex.sub_im,Complex.I_re,Complex.I_im,Complex.natCast_re,Complex.natCast_im,
    zero_mul,mul_zero,zero_sub,one_mul,sub_zero,add_zero,zero_add]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (mul_neg_of_neg_of_pos (neg_neg_of_pos Q0) (inv_pos.mpr R))

#print axioms xMinus_shell
#print axioms xPlus_shell
end AdS5CFT4.Perturbative.MirrorZhukovsky
