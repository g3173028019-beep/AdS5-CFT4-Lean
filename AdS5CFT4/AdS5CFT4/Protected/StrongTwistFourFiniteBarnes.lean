import AdS5CFT4.Protected.HiddenTen3333Barnes
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Actual crossed Mellin family and finite regularized pole derivative at U², V=1.
The physical inverse Mellin and analytic continuation remain external inputs.
The finite term is not yet the long primary until the free twist-2 blocks are subtracted. -/
noncomputable section
namespace AdS5CFT4.Protected.StrongTwistFourFinite
open MeasureTheory Filter
open scoped Topology
open AdS5CFT4.SUSY.BetaContour AdS5CFT4.SUSY.Hahn
open AdS5CFT4.Protected.HiddenTen.ThreeRow

def kernel (w y:ℝ):ℂ:=
 let s:ℂ:=4-2*(w:ℂ)
 let t:ℂ:=2*freq y
 Complex.Gamma ((4-t)/2)^2*Complex.Gamma ((s+t)/2)^2/
 ((s-2)*(t-2)*(2-s-t))
def value (w:ℝ):ℝ:=Real.Gamma (4-w)*Real.Gamma (3-w)^2*Real.Gamma (2-w)/
 (8*(1-w)*Real.Gamma (6-2*w))

theorem actual_cancel {w:ℝ}(W:w<1)(y:ℝ):
 kernel w y=pair (2-w) 2 y*pair (1-w) 1 y/(8*((1-w:ℝ):ℂ)):=by
 have E:kernel w y=pair (2-w) 2 y^2/
  (8*((1-w:ℝ):ℂ)*(((1-w:ℝ):ℂ)+freq y)*((1:ℂ)-freq y)):=by
  unfold kernel pair
  push_cast
  rw [show (4-2*freq y)/2=2-freq y by ring,
   show (4-2*(w:ℂ)+2*freq y)/2=2-(w:ℂ)+freq y by ring]
  ring
 rw [E,pow_two]
 have H:=shift_pair (a:=1-w) (b:=1) (by linarith) (by norm_num) y
 rw [show 1-w+1=2-w by ring,show (1:ℝ)+1=2 by norm_num] at H
 nth_rw 2 [H]
 have A:=plus_ne (1-w) (by linarith) y
 have B:=minus_ne 1 (by norm_num) y
 have C:((1-w:ℝ):ℂ)≠0:=by exact_mod_cast (show 1-w≠0 by linarith)
 norm_num only [Complex.ofReal_one] at H B ⊢
 field_simp [A,B,C] <;> ring

theorem actual_family {w:ℝ}(W:w<1):
 (∫y,kernel w y)=(value w:ℂ):=by
 simp_rw [actual_cancel W]
 rw [integral_div,barnes (by linarith:0<2-w) (by norm_num:0<(2:ℝ)) (by linarith:0<1-w) (by norm_num:0<(1:ℝ))]
 unfold four value
 rw [show 2-w+2=4-w by ring,show 1-w+1=2-w by ring,
  show 1-w+2=3-w by ring,show 1+(2-w)=3-w by ring,
  show 3-w+(3-w)=6-2*w by ring]
 push_cast
 have C:((1-w:ℝ):ℂ)≠0:=by exact_mod_cast (show 1-w≠0 by linarith)
 have G:((Real.Gamma (6-2*w)):ℂ)≠0:=by exact_mod_cast (Real.Gamma_pos_of_pos (show 0<6-2*w by linarith)).ne'
 field_simp [C,G] <;> ring

def rat (w:ℝ):ℝ:=(3-w)*(2-w)^3*(1-w)^3/
 (8*((5-2*w)*(4-2*w)*(3-2*w)*(2-2*w)*(1-2*w)))
def gammaReg (w:ℝ):ℝ:=Real.Gamma (1-w)^4*Real.Gamma (1+w)^2/Real.Gamma (1-2*w)
def poleReg (w:ℝ):ℝ:=Real.Gamma (1+w)^2*value w

theorem actual_gamma_shift {w:ℝ}(W:|w|<1/4):poleReg w=rat w*gammaReg w:=by
 have W₀ : -(1/4:ℝ)<w := (abs_lt.mp W).1
 have W₁:w<1/4:=(abs_lt.mp W).2
 have A (k:ℝ)(h:0<k-w):Real.Gamma (k+1-w)=(k-w)*Real.Gamma (k-w):=by
  rw [show k+1-w=(k-w)+1 by ring,Real.Gamma_add_one h.ne']
 have B (k:ℝ)(h:0<k-2*w):Real.Gamma (k+1-2*w)=(k-2*w)*Real.Gamma (k-2*w):=by
  rw [show k+1-2*w=(k-2*w)+1 by ring,Real.Gamma_add_one h.ne']
 unfold poleReg value rat gammaReg
 rw [show 4-w=(3:ℝ)+1-w by ring,A 3 (by linarith),show 3-w=(2:ℝ)+1-w by ring,A 2 (by linarith),show 2-w=(1:ℝ)+1-w by ring,A 1 (by linarith)]
 rw [show 6-2*w=(5:ℝ)+1-2*w by ring,B 5 (by linarith),show 5-2*w=(4:ℝ)+1-2*w by ring,B 4 (by linarith),show 4-2*w=(3:ℝ)+1-2*w by ring,B 3 (by linarith),show 3-2*w=(2:ℝ)+1-2*w by ring,B 2 (by linarith),show 2-2*w=(1:ℝ)+1-2*w by ring,B 1 (by linarith)]
 field_simp [(show 1-w≠0 by linarith),(show 5-2*w≠0 by linarith),(show 4-2*w≠0 by linarith),(show 3-2*w≠0 by linarith),(show 2-2*w≠0 by linarith),(show 1-2*w≠0 by linarith),(Real.Gamma_pos_of_pos (show 0<1-2*w by linarith)).ne'] <;>ring

lemma rat_zero:rat 0=1/40:=by norm_num [rat]
lemma reg_zero:gammaReg 0=1:=by norm_num [gammaReg,Real.Gamma_one]
lemma rat_jet:HasDerivAt rat (-1/150) 0:=by
 let J:=hasDerivAt_id (0:ℝ)
 have T (k:ℝ):HasDerivAt (fun w:ℝ=>k-2*w) (-2) 0:=by simpa [id_eq] using (J.const_mul 2).const_sub k
 have A:=(((J.const_sub 3).mul ((J.const_sub 2).pow 3)).mul ((J.const_sub 1).pow 3))
 have B:=(((((T 5).mul (T 4)).mul (T 3)).mul (T 2)).mul (T 1)).const_mul 8
 convert A.div B (by norm_num) using 1
 · funext w; simp [rat,Pi.mul_apply,Pi.pow_apply,Pi.div_apply] <;> ring
 · norm_num [id_eq]

#print axioms actual_family
#print axioms actual_gamma_shift
#print axioms rat_jet
end AdS5CFT4.Protected.StrongTwistFourFinite
