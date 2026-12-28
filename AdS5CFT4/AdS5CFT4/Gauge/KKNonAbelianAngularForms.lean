import AdS5CFT4.Gauge.KKNonAbelianBracket
import Mathlib.LinearAlgebra.Alternating.Basic
/-! Actual oriented round S5 angular volume as a six-vector
determinant. Its associated three-form is the Hodge dual of
the internal two-form u·dY ∧ v·dY (unit sphere). The derivative
of this form is computed from genuine affine coordinate jets,
not from a postulated global angular form or IIB Bianchi equation.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators
set_option maxRecDepth 1024

def det6(v:I→Vec):ℝ:=(Matrix.of v).det
theorem det6_actual(v:I→Vec):det6 v=Matrix.det (fun i j=>v i j):=rfl
def omega5(y a b c d e:Vec):ℝ:=det6 ![y,a,b,c,d,e]
def omega3(u v y a b c:Vec):ℝ:=det6 ![u,v,y,a,b,c]

theorem det6_update_add(w:I→Vec)(i:I)(u v:Vec):
    det6 (Function.update w i (u+v))=det6 (Function.update w i u)+det6 (Function.update w i v):=by
  exact Matrix.det_updateRow_add (Matrix.of w) i u v
theorem det6_update_smul(w:I→Vec)(i:I)(s:ℝ)(u:Vec):
    det6 (Function.update w i (s•u))=s*det6 (Function.update w i u):=by
  exact Matrix.det_updateRow_smul (Matrix.of w) i s u
theorem det6_swap(w:I→Vec)(i j:I)(h:i≠j):
    det6 (w ∘ Equiv.swap i j)= -det6 w:=by
  have E:=Matrix.det_permute (Equiv.swap i j) (Matrix.of w)
  rw [Equiv.Perm.sign_swap h] at E
  simpa [det6,Matrix.submatrix,Function.comp_def] using E
theorem det6_zero_row(w:I→Vec)(i:I)(h:w i=0):det6 w=0:=by
  exact Matrix.det_eq_zero_of_row_eq_zero (A:=Matrix.of w) i (fun j=>by exact congrFun h j)
theorem det6_equal_row(w:I→Vec)(i j:I)(h:i≠j)(he:w i=w j):det6 w=0:=by
  exact Matrix.det_zero_of_row_eq (M:=Matrix.of w) h he

theorem swap01(a b c d e f:Vec):det6 ![b,a,c,d,e,f]= -det6 ![a,b,c,d,e,f]:=by
  have E:(![a,b,c,d,e,f]:I→Vec) ∘ Equiv.swap 0 1=![b,a,c,d,e,f]:=by
    funext i
    fin_cases i <;> norm_num [Function.comp_apply,Equiv.swap_apply_def]
  rw [←E,det6_swap _ _ _ (by decide)]
theorem swap23(u v a b c d:Vec):det6 ![u,v,b,a,c,d]= -det6 ![u,v,a,b,c,d]:=by
  have E:(![u,v,a,b,c,d]:I→Vec) ∘ Equiv.swap 2 3=![u,v,b,a,c,d]:=by
    funext i
    fin_cases i <;> norm_num [Function.comp_apply,Equiv.swap_apply_def]
  rw [←E,det6_swap _ _ _ (by decide)]
theorem swap34(u v a b c d:Vec):det6 ![u,v,a,c,b,d]= -det6 ![u,v,a,b,c,d]:=by
  have E:(![u,v,a,b,c,d]:I→Vec) ∘ Equiv.swap 3 4=![u,v,a,c,b,d]:=by
    funext i
    fin_cases i <;> norm_num [Function.comp_apply,Equiv.swap_apply_def]
  rw [←E,det6_swap _ _ _ (by decide)]
theorem swap45(u v a b c d:Vec):det6 ![u,v,a,b,d,c]= -det6 ![u,v,a,b,c,d]:=by
  have E:(![u,v,a,b,c,d]:I→Vec) ∘ Equiv.swap 4 5=![u,v,a,b,d,c]:=by
    funext i
    fin_cases i <;> norm_num [Function.comp_apply,Equiv.swap_apply_def]
  rw [←E,det6_swap _ _ _ (by decide)]

theorem update2(u v y a b c z:Vec):
    Function.update (![u,v,y,a,b,c]:I→Vec) 2 z=![u,v,z,a,b,c]:=by
  funext i
  fin_cases i <;> norm_num [Function.update]
theorem omega3_linear(u v y z a b c:Vec)(t:ℝ):
    omega3 u v (y+t•z) a b c=omega3 u v y a b c+t*omega3 u v z a b c:=by
  unfold omega3
  rw [←update2 u v y a b c (y+t•z),det6_update_add,det6_update_smul]
  rw [update2,update2]

theorem actual_omega3_derivative(u v y z a b c:Vec):
    HasDerivAt (fun t:ℝ=>omega3 u v (y+t•z) a b c) (omega3 u v z a b c) 0:=by
  simp_rw [omega3_linear]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (omega3 u v z a b c)).const_add (omega3 u v y a b c))

/-- Exterior derivative of the ambient three-form on constant
coordinate vectors. Its pullback to the sphere is its restriction
to four tangent vectors. The real four ordinary derivatives and
alternating signs are literal, not supplied coefficients. -/
def dOmega3(u v y a b c d:Vec):ℝ:=
    deriv (fun t:ℝ=>omega3 u v (y+t•a) b c d) 0-
    deriv (fun t:ℝ=>omega3 u v (y+t•b) a c d) 0+
    deriv (fun t:ℝ=>omega3 u v (y+t•c) a b d) 0-
    deriv (fun t:ℝ=>omega3 u v (y+t•d) a b c) 0

theorem actual_dOmega3(u v y a b c d:Vec):
    dOmega3 u v y a b c d=4*det6 ![u,v,a,b,c,d]:=by
  unfold dOmega3
  simp_rw [(actual_omega3_derivative _ _ _ _ _ _ _).deriv]
  unfold omega3
  rw [swap23 u v a b c d,swap23 u v a c b d,swap34 u v a b c d,
    swap23 u v a d b c,swap34 u v a b d c,swap45 u v a b c d]
  ring
#print axioms actual_omega3_derivative
#print axioms actual_dOmega3
end AdS5CFT4.Gauge.KKNonAbelian
