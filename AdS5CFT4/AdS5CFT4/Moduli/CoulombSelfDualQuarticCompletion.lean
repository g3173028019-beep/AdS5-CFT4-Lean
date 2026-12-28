import Mathlib
noncomputable section
set_option maxRecDepth 2048
namespace AdS5CFT4.Moduli.CoulombSelfDualCompletion
open Polynomial Finset
open scoped BigOperators Polynomial
abbrev V:=Fin 3→ℝ

def dot(E B:V):ℝ:=∑ i:Fin 3,E i*B i
def xinv(E B:V):ℝ:=(dot B B-dot E E)/2
def yinv(E B:V):ℝ:=dot E B
def D(lx ly:ℝ)(E B:V):V:=fun i=> -lx*E i+ly*B i
def H(lx ly:ℝ)(E B:V):V:=fun i=> -lx*B i-ly*E i
theorem actual_GZ(lx ly:ℝ)(E B:V):
    yinv E B-dot (D lx ly E B) (H lx ly E B)=yinv E B*(1-lx^2+ly^2)+2*xinv E B*lx*ly:=by
  simp [xinv,yinv,dot,D,H,Fin.sum_univ_succ];ring
def lag(a b c d e f g x y:ℝ):ℝ:= -x+a*x^2+b*y^2+c*x^3+d*x*y^2+e*x^4+f*x^2*y^2+g*y^4
def dx(a c d e f x y:ℝ):ℝ:= -1+2*a*x+3*c*x^2+d*y^2+4*e*x^3+2*f*x*y^2
def dy(b d f g x y:ℝ):ℝ:=2*b*y+2*d*x*y+2*f*x^2*y+4*g*y^3
theorem actual_partials(a b c d e f g x y:ℝ):
    HasDerivAt (fun r=>lag a b c d e f g r y) (dx a c d e f x y) x ∧
    HasDerivAt (lag a b c d e f g x) (dy b d f g x y) y:=by
  have hx:HasDerivAt (fun r:ℝ=>e*r^4+c*r^3+(a+f*y^2)*r^2+(d*y^2-1)*r+b*y^2+g*y^4)
    (e*(4*x^3)+c*(3*x^2)+(a+f*y^2)*(2*x)+(d*y^2-1)) x:=by
    convert (((((((hasDerivAt_pow 4 x).const_mul e).add ((hasDerivAt_pow 3 x).const_mul c)).add ((hasDerivAt_pow 2 x).const_mul (a+f*y^2))).add ((hasDerivAt_id x).const_mul (d*y^2-1))).add_const (b*y^2)).add_const (g*y^4)) using 1 <;> first | rfl | ring
  have hy:HasDerivAt (fun r:ℝ=>(b+d*x+f*x^2)*r^2+g*r^4+(-x+a*x^2+c*x^3+e*x^4))
    ((b+d*x+f*x^2)*(2*y)+g*(4*y^3)) y:=by
    convert ((((hasDerivAt_pow 2 y).const_mul (b+d*x+f*x^2)).add ((hasDerivAt_pow 4 y).const_mul g)).add_const (-x+a*x^2+c*x^3+e*x^4)) using 1 <;> first | rfl | ring
  constructor
  · have F : (fun r=>lag a b c d e f g r y) = (fun r:ℝ=>e*r^4+c*r^3+(a+f*y^2)*r^2+(d*y^2-1)*r+b*y^2+g*y^4) := by funext r; unfold lag; ring
    rw [F]
    convert hx using 1
    unfold dx
    ring
  · have F : lag a b c d e f g x = (fun r:ℝ=>(b+d*x+f*x^2)*r^2+g*r^4+(-x+a*x^2+c*x^3+e*x^4)) := by funext r; unfold lag; ring
    rw [F]
    convert hy using 1
    unfold dy
    ring
def LX(a c d e f x y:ℝ):ℝ[X]:=monomial 0 (-1)+monomial 1 (2*a*x)+monomial 2 (3*c*x^2+d*y^2)+monomial 3 (4*e*x^3+2*f*x*y^2)
def LY(b d f g x y:ℝ):ℝ[X]:=monomial 1 (2*b*y)+monomial 2 (2*d*x*y)+monomial 3 (2*f*x^2*y+4*g*y^3)
def residual(a b c d e f g x y:ℝ):ℝ[X]:=
    monomial 1 y*(1-LX a c d e f x y*LX a c d e f x y+LY b d f g x y*LY b d f g x y)+monomial 1 (2*x)*(LX a c d e f x y*LY b d f g x y)
theorem actual_eval(a b c d e f g x y t:ℝ):
    (residual a b c d e f g x y).eval t=(t*y)*(1-(dx a c d e f (t*x) (t*y))^2+(dy b d f g (t*x) (t*y))^2)+2*(t*x)*dx a c d e f (t*x) (t*y)*dy b d f g (t*x) (t*y):=by
  simp [residual,LX,LY,dx,dy];ring
private theorem coeff_step(a b c d e f g x y:ℝ)(n:ℕ):
    (residual a b c d e f g x y).coeff (n+1)=
      y*(1-LX a c d e f x y*LX a c d e f x y+LY b d f g x y*LY b d f g x y).coeff n+2*x*(LX a c d e f x y*LY b d f g x y).coeff n:=by
  unfold residual
  rw [coeff_add,coeff_monomial_mul,coeff_monomial_mul]
theorem actual_coeff2(a b c d e f g x y:ℝ):(residual a b c d e f g x y).coeff 2=4*(a-b)*x*y:=by
  change (residual a b c d e f g x y).coeff (1+1)=_
  rw [coeff_step]
  simp only [LX,LY,add_mul,mul_add,sub_mul,mul_sub,monomial_mul_monomial,coeff_add,coeff_sub,coeff_monomial_apply,coeff_one]
  norm_num <;> ring
theorem actual_coeff3(a b c d e f g x y:ℝ):(residual a b c d e f g x y).coeff 3=
    (6*c-4*a^2-4*d+8*a*b)*x^2*y+(2*d+4*b^2)*y^3:=by
  change (residual a b c d e f g x y).coeff (2+1)=_
  rw [coeff_step]
  simp only [LX,LY,add_mul,mul_add,sub_mul,mul_sub,monomial_mul_monomial,coeff_add,coeff_sub,coeff_monomial_apply,coeff_one]
  norm_num <;> ring
theorem actual_coeff4(a b c d e f g x y:ℝ):(residual a b c d e f g x y).coeff 4=
    (8*e-12*a*c-4*f+8*a*d+12*b*c)*x^3*y+(4*f-4*a*d+12*b*d-8*g)*x*y^3:=by
  change (residual a b c d e f g x y).coeff (3+1)=_
  rw [coeff_step]
  simp only [LX,LY,add_mul,mul_add,sub_mul,mul_sub,monomial_mul_monomial,coeff_add,coeff_sub,coeff_monomial_apply,coeff_one]
  norm_num <;> ring
theorem actual_duality_completion(a b c d e f g:ℝ)
    (h2:∀x y,(residual a b c d e f g x y).coeff 2=0)
    (h3:∀x y,(residual a b c d e f g x y).coeff 3=0)
    (h4:∀x y,(residual a b c d e f g x y).coeff 4=0):
    b=a ∧ c= -2*a^2 ∧ d= -2*a^2 ∧ f=2*e-4*a^3 ∧ g=e-4*a^3:=by
  have H2:=h2 1 1;rw [actual_coeff2] at H2;norm_num at H2
  have hb:b=a:=by linarith
  have H30:=h3 0 1;rw [actual_coeff3,hb] at H30;norm_num at H30
  have hd:d= -2*a^2:=by linarith
  have H31:=h3 1 1;rw [actual_coeff3,hb,hd] at H31;norm_num at H31
  have hc:c= -2*a^2:=by nlinarith
  have H41:=h4 1 1;rw [actual_coeff4,hb,hc,hd] at H41;norm_num at H41
  have H42:=h4 2 1;rw [actual_coeff4,hb,hc,hd] at H42;norm_num at H42
  refine ⟨hb,hc,hd,?_,?_⟩ <;> nlinarith
theorem actual_free_F8(a e x y:ℝ):
    (residual a a (-2*a^2) (-2*a^2) e (2*e-4*a^3) (e-4*a^3) x y).coeff 2=0 ∧
    (residual a a (-2*a^2) (-2*a^2) e (2*e-4*a^3) (e-4*a^3) x y).coeff 3=0 ∧
    (residual a a (-2*a^2) (-2*a^2) e (2*e-4*a^3) (e-4*a^3) x y).coeff 4=0:=by
  rw [actual_coeff2,actual_coeff3,actual_coeff4]
  refine ⟨?_,?_,?_⟩ <;> ring
#print axioms actual_GZ
#print axioms actual_partials
#print axioms actual_duality_completion
#print axioms actual_free_F8
end AdS5CFT4.Moduli.CoulombSelfDualCompletion
