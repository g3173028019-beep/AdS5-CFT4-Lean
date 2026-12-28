import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic
/-! # Actual scalar Gaussian kernel and maximal U(1)_Y violating raising.
The physical Ward normalization is the independent input
G_N^(w)=2^w D_(w−1)...D_0 G_N, D_w=i(y∂_τ−iw/2)
(arXiv:2109.08086 equations 1.11–1.13). All derivatives here
are real partial derivatives of the actual complex-valued kernel;
no holomorphicity of the nonholomorphic Gaussian is assumed.
-/
noncomputable section
open Complex Real
namespace AdS5CFT4.Localization.MUV
def plus (m n x y:ℝ):ℂ:=(m:ℂ)+n*x+I*n*y
def minus (m n x y:ℝ):ℂ:=(m:ℂ)+n*x-I*n*y
def scale(t y:ℝ):ℂ:=(π*t:ℂ)/y
def chi(m n t x y:ℝ):ℂ:=scale t y*plus m n x y*minus m n x y
def L(m n t x y:ℝ):ℂ:=scale t y*minus m n x y^2
def cell(w:ℕ)(m n t x y:ℝ):ℂ:=L m n t x y^w*Complex.exp (-chi m n t x y)

theorem plus_x(m n x y:ℝ):HasDerivAt (fun u↦plus m n u y) (n:ℂ) x:=by
  convert (((((hasDerivAt_id' x).ofReal_comp).const_mul (n:ℂ)).const_add (m:ℂ)).add_const (I*n*y)) using 1
  · funext u;rfl
  · simp
theorem minus_x(m n x y:ℝ):HasDerivAt (fun u↦minus m n u y) (n:ℂ) x:=by
  convert (((((hasDerivAt_id' x).ofReal_comp).const_mul (n:ℂ)).const_add (m:ℂ)).sub_const (I*n*y)) using 1
  · funext u;rfl
  · simp
theorem plus_y(m n x y:ℝ):HasDerivAt (plus m n x) (I*n) y:=by
  convert ((((hasDerivAt_id' y).ofReal_comp).const_mul (I*n)).const_add ((m:ℂ)+n*x)) using 1
  · funext u;rfl
  · simp
theorem minus_y(m n x y:ℝ):HasDerivAt (minus m n x) (-I*n) y:=by
  convert ((hasDerivAt_id' y).ofReal_comp.const_mul (I*n)).const_sub ((m:ℂ)+n*x) using 1
  · funext u;rfl
  · simp
theorem scale_y(t y:ℝ)(Y:0 < y):HasDerivAt (scale t) (-scale t y/y) y:=by
  convert ((hasDerivAt_const y (π*t:ℂ)).div ((hasDerivAt_id' y).ofReal_comp) (Complex.ofReal_ne_zero.mpr Y.ne')) using 1
  · funext u;rfl
  · unfold scale;simp only [Complex.ofReal_one];ring

def chiX(m n t x y:ℝ):ℂ:=scale t y*n*(plus m n x y+minus m n x y)
def chiY(m n t x y:ℝ):ℂ:= -chi m n t x y/y+scale t y*I*n*(minus m n x y-plus m n x y)
def LX(m n t x y:ℝ):ℂ:=2*scale t y*n*minus m n x y
def LY(m n t x y:ℝ):ℂ:= -L m n t x y/y-2*scale t y*I*n*minus m n x y

theorem chi_x(m n t x y:ℝ):HasDerivAt (fun u↦chi m n t u y) (chiX m n t x y) x:=by
  convert (((plus_x m n x y).const_mul (scale t y)).fun_mul (minus_x m n x y)) using 1
  · funext u;rfl
  · unfold chiX;(try simp only [Pi.pow_apply,Pi.neg_apply]);ring
theorem chi_y(m n t x y:ℝ)(Y:0 < y):HasDerivAt (chi m n t x) (chiY m n t x y) y:=by
  convert (((scale_y t y Y).fun_mul (plus_y m n x y)).fun_mul (minus_y m n x y)) using 1
  · funext u;rfl
  · unfold chiY chi;(try simp only [Pi.pow_apply,Pi.neg_apply]);ring
theorem L_x(m n t x y:ℝ):HasDerivAt (fun u↦L m n t u y) (LX m n t x y) x:=by
  convert (((minus_x m n x y).pow 2).const_mul (scale t y)) using 1
  · funext u;rfl
  · unfold LX;(try simp only [Pi.pow_apply,Pi.neg_apply]);ring
theorem L_y(m n t x y:ℝ)(Y:0 < y):HasDerivAt (L m n t x) (LY m n t x y) y:=by
  convert ((scale_y t y Y).fun_mul ((minus_y m n x y).pow 2)) using 1
  · funext u;rfl
  · unfold LY L;(try simp only [Pi.pow_apply,Pi.neg_apply]);ring

theorem chi_E(m n t x y:ℝ)(Y:0 < y):
    y*(chiY m n t x y+I*chiX m n t x y)= -L m n t x y:=by
  unfold chiY chiX chi L scale plus minus
  field_simp [Complex.ofReal_ne_zero.mpr Y.ne'] <;>ring
theorem L_E(m n t x y:ℝ)(Y:0 < y):
    y*(LY m n t x y+I*LX m n t x y)= -L m n t x y:=by
  unfold LY LX L;field_simp [Complex.ofReal_ne_zero.mpr Y.ne'] <;>ring

/-- Pointwise true two real partial derivatives for every weight. -/
def jet(w:ℕ)(l dl c dc:ℂ):ℂ:=((w:ℂ)*l^(w-1)*dl-l^w*dc)*Complex.exp (-c)

theorem cell_x(w:ℕ)(m n t x y:ℝ):HasDerivAt
    (fun u↦cell w m n t u y)
    (jet w (L m n t x y) (LX m n t x y) (chi m n t x y) (chiX m n t x y)) x:=by
  convert (((L_x m n t x y).pow w).fun_mul ((chi_x m n t x y).neg.cexp)) using 1
  · funext u;rfl
  · unfold jet;(try simp only [Pi.pow_apply,Pi.neg_apply]);ring
theorem cell_y(w:ℕ)(m n t x y:ℝ)(Y:0 < y):HasDerivAt
    (cell w m n t x)
    (jet w (L m n t x y) (LY m n t x y) (chi m n t x y) (chiY m n t x y)) y:=by
  convert (((L_y m n t x y Y).pow w).fun_mul ((chi_y m n t x y Y).neg.cexp)) using 1
  · funext u;rfl
  · unfold jet;(try simp only [Pi.pow_apply,Pi.neg_apply]);ring

theorem jet_E(w:ℕ)(m n t x y:ℝ)(Y:0 < y):
    y*(jet w (L m n t x y) (LY m n t x y) (chi m n t x y) (chiY m n t x y)+
      I*jet w (L m n t x y) (LX m n t x y) (chi m n t x y) (chiX m n t x y))+
       w*cell w m n t x y=cell (w+1) m n t x y:=by
  let l:=L m n t x y
  have A:=L_E m n t x y Y
  have B:=chi_E m n t x y Y
  unfold jet cell
  calc
    _= ((w:ℂ)*l^(w-1)*(y*(LY m n t x y+I*LX m n t x y))-
       l^w*(y*(chiY m n t x y+I*chiX m n t x y))+w*l^w)*Complex.exp (-chi m n t x y):=by unfold l;ring
    _=l^(w+1)*Complex.exp (-chi m n t x y):=by
      rw [A,B]
      cases w with
      | zero => simp [l]
      | succ w => simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ];unfold l;ring
    _=_:=rfl

theorem actual_raising(w:ℕ)(m n t x y:ℝ)(Y:0 < y):
    y*(deriv (cell w m n t x) y+I*deriv (fun u↦cell w m n t u y) x)+
       w*cell w m n t x y=cell (w+1) m n t x y:=by
  rw [(cell_y w m n t x y Y).deriv,(cell_x w m n t x y).deriv]
  exact jet_E w m n t x y Y
#print axioms actual_raising
end AdS5CFT4.Localization.MUV
