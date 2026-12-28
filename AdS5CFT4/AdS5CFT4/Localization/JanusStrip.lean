import Mathlib
/-! # Half-BPS Janus strip: original harmonic functions and warp product
Reconstruction of the lost gravity side from Estes et al. 1403.6475,
eqs. (3.2),(3.68). Positive α₁,α₂ and open y∈(0,π/2); no D5 sources.
The warp formula itself is a given classical half-BPS IIB solution.
-/
open Real
noncomputable section
namespace AdS5CFT4.Localization.JanusStrip
def h₁(a d x y:ℝ):=2*a*cosh (x-d/2)*sin y
def h₂(b d x y:ℝ):=2*b*cosh (x+d/2)*cos y
def w(a b d y:ℝ):= -2*a*b*cosh d*sin y*cos y
def grad₁(a d x y:ℝ):=((2*a*sinh (x-d/2)*sin y)^2+(2*a*cosh (x-d/2)*cos y)^2)/4
def grad₂(b d x y:ℝ):=((2*b*sinh (x+d/2)*cos y)^2+(2*b*cosh (x+d/2)*sin y)^2)/4
theorem h₁_dx (a d x y:ℝ):HasDerivAt (fun t ↦h₁ a d t y) (2*a*sinh (x-d/2)*sin y) x:=by
  unfold h₁;convert (((hasDerivAt_id x).sub_const (d/2)).cosh.const_mul (2*a)).mul_const (sin y) using 1 <;>simp
theorem h₂_dx (b d x y:ℝ):HasDerivAt (fun t ↦h₂ b d t y) (2*b*sinh (x+d/2)*cos y) x:=by
  unfold h₂;convert (((hasDerivAt_id x).add_const (d/2)).cosh.const_mul (2*b)).mul_const (cos y) using 1 <;>simp
theorem x₂₁ (a d x y:ℝ):HasDerivAt (fun t ↦deriv (fun s ↦h₁ a d s y) t) (h₁ a d x y) x:=by
  simp_rw [(h₁_dx a d _ y).deriv]
  unfold h₁;convert (((hasDerivAt_id x).sub_const (d/2)).sinh.const_mul (2*a)).mul_const (sin y) using 1 <;>simp
theorem x₂₂ (b d x y:ℝ):HasDerivAt (fun t ↦deriv (fun s ↦h₂ b d s y) t) (h₂ b d x y) x:=by
  simp_rw [(h₂_dx b d _ y).deriv]
  unfold h₂;convert (((hasDerivAt_id x).add_const (d/2)).sinh.const_mul (2*b)).mul_const (cos y) using 1 <;>simp
theorem harmonic₁ (a d x y:ℝ):
    deriv (fun t ↦deriv (fun s ↦h₁ a d s y) t) x+deriv (fun t ↦deriv (h₁ a d x) t) y=0:=by
  rw [(x₂₁ a d x y).deriv]
  have E(t:ℝ):deriv (h₁ a d x) t=2*a*cosh (x-d/2)*cos t:=by unfold h₁;exact ((hasDerivAt_sin t).const_mul _).deriv
  simp_rw [E,((hasDerivAt_cos y).const_mul (2*a*cosh (x-d/2))).deriv]
  unfold h₁;ring
theorem harmonic₂ (b d x y:ℝ):
    deriv (fun t ↦deriv (fun s ↦h₂ b d s y) t) x+deriv (fun t ↦deriv (h₂ b d x) t) y=0:=by
  rw [(x₂₂ b d x y).deriv]
  have E(t:ℝ):deriv (h₂ b d x) t=2*b*cosh (x+d/2)*(-sin t):=by unfold h₂;exact ((hasDerivAt_cos t).const_mul _).deriv
  simp_rw [E]
  have D:HasDerivAt (fun t:ℝ ↦2*b*cosh (x+d/2)*(-sin t)) (2*b*cosh (x+d/2)*(-cos y)) y:=((hasDerivAt_sin y).neg).const_mul _
  rw [D.deriv];unfold h₂;ring
theorem product (a b d x y:ℝ):h₁ a d x y*h₂ b d x y=2*a*b*(cosh (2*x)+cosh d)*sin y*cos y:=by
  have P:2*cosh (x-d/2)*cosh (x+d/2)=cosh (2*x)+cosh d:=by
    have A:=cosh_add (x-d/2) (x+d/2)
    have B:=cosh_sub (x+d/2) (x-d/2)
    rw [show (x-d/2)+(x+d/2)=2*x by ring] at A
    rw [show (x+d/2)-(x-d/2)=d by ring] at B
    linear_combination -A-B
  unfold h₁ h₂;linear_combination (2*a*b*sin y*cos y)*P
theorem w_actual (a b d x y:ℝ):w a b d y=
    (2*(2*a*sinh (x-d/2)*sin y)*(2*b*sinh (x+d/2)*cos y)
     +2*(2*a*cosh (x-d/2)*cos y)*(-2*b*cosh (x+d/2)*sin y))/4:=by
  unfold w
  rw [show d=(x+d/2)-(x-d/2) by ring,cosh_sub];ring
def F (a b d x y:ℝ)(g h:ℝ):=2*h₁ a d x y*h₂ b d x y*g-h^2*w a b d y
def N₁ (a b d x y:ℝ):=F a b d x y (grad₁ a d x y) (h₁ a d x y)
def N₂ (a b d x y:ℝ):=F a b d x y (grad₂ b d x y) (h₂ b d x y)
def root4 (x:ℝ):=sqrt (sqrt x)
theorem root4_pos {x:ℝ}(X:0< x):0< root4 x:=sqrt_pos.mpr (sqrt_pos.mpr X)
theorem root4_pow {x:ℝ}(X:0≤ x):root4 x^4=x:=by
  unfold root4;rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt X]
def rhoSq(h1 h2 F1 F2 W:ℝ):=root4 (256*F1*F2*W^2/(h1^4*h2^4))
def f1Sq(h1 F1 F2 W:ℝ):=root4 (16*h1^8*F2*W^2/F1^3)
def f2Sq(h2 F1 F2 W:ℝ):=root4 (16*h2^8*F1*W^2/F2^3)
def f4Sq(F1 F2 W:ℝ):=root4 (16*F1*F2/W^2)
-- The paper uses ρ² dv d v̄ (not 4ρ²), so its ρ⁸ already contains 2⁸.
def area(h1 h2 F1 F2 W:ℝ):=rhoSq h1 h2 F1 F2 W*f1Sq h1 F1 F2 W*f2Sq h2 F1 F2 W*f4Sq F1 F2 W
theorem warp {h1 h2 F1 F2 W:ℝ}(H1:0<h1)(H2:0<h2)(P:0<F1)(Q:0<F2)(R:W<0):
    area h1 h2 F1 F2 W=32*h1*h2*(-W):=by
  unfold area rhoSq f1Sq f2Sq f4Sq
  have L:0≤ root4 (256*F1*F2*W^2/(h1^4*h2^4))*root4 (16*h1^8*F2*W^2/F1^3)*
       root4 (16*h2^8*F1*W^2/F2^3)*root4 (16*F1*F2/W^2):=by unfold root4;positivity
  have K:0≤32*h1*h2*(-W):=mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) H1.le) H2.le) (neg_nonneg.mpr R.le)
  apply (pow_left_inj₀ L K (by decide : (4:ℕ)≠0)).mp
  simp only [mul_pow]
  rw [root4_pow (by positivity : 0≤256*F1*F2*W^2/(h1^4*h2^4)),
      root4_pow (by positivity : 0≤16*h1^8*F2*W^2/F1^3),
      root4_pow (by positivity : 0≤16*h2^8*F1*W^2/F2^3),
      root4_pow (by positivity : 0≤16*F1*F2/W^2)]
  field_simp [ne_of_gt H1,ne_of_gt H2,ne_of_gt P,ne_of_gt Q,ne_of_lt R] <;> ring
def L8 (a b d:ℝ):=(16*a*b*cosh d)^2
def angular (y:ℝ):=(sin y)^2*(cos y)^2
def strip (d x:ℝ):=1+cosh (2*x)/cosh d
theorem strip_area {a b d x y:ℝ}(A:0< a)(B:0< b)(Y:0< y)(Z:y<π/2):
    area (h₁ a d x y) (h₂ b d x y) (N₁ a b d x y) (N₂ a b d x y) (w a b d y)=
      L8 a b d/2*angular y*strip d x:=by
  have SY:0<sin y:=sin_pos_of_pos_of_lt_pi Y (by linarith [pi_pos])
  have CY:0<cos y:=cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],Z⟩
  have H1:0< h₁ a d x y:=by unfold h₁;positivity
  have H2:0< h₂ b d x y:=by unfold h₂;positivity
  have W:w a b d y<0:=by unfold w;have C:=cosh_pos d;nlinarith only [mul_pos (mul_pos (mul_pos (mul_pos A B) C) SY) CY]
  have G1:0≤ grad₁ a d x y:=by unfold grad₁;positivity
  have G2:0≤ grad₂ b d x y:=by unfold grad₂;positivity
  have N1:0< N₁ a b d x y:=by unfold N₁ F;nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num:0≤(2:ℝ)) H1.le) H2.le) G1,mul_neg_of_pos_of_neg (sq_pos_of_pos H1) W]
  have N2:0< N₂ a b d x y:=by unfold N₂ F;nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num:0≤(2:ℝ)) H1.le) H2.le) G2,mul_neg_of_pos_of_neg (sq_pos_of_pos H2) W]
  rw [warp H1 H2 N1 N2 W,show 32*h₁ a d x y*h₂ b d x y=32*(h₁ a d x y*h₂ b d x y) by ring,product]
  unfold w L8 angular strip;field_simp [ne_of_gt (cosh_pos d)];ring
#print axioms harmonic₁
#print axioms harmonic₂
#print axioms strip_area
end AdS5CFT4.Localization.JanusStrip
