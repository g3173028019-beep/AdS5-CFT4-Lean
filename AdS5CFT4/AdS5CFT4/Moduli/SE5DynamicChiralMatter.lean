import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.SE5DynamicChiralMatter
open Complex
def z(r:ℝ):ℂ:=r
def w(x y t:ℝ):ℂ:=(t:ℂ)*(x+I*y)
def dz(r u P:ℝ):ℂ:=u+I*r*P
def dw(x y dx dy P t:ℝ):ℂ:=(t:ℂ)*((dx-P*y)+I*(dy+P*x))
def xp(r x y t:ℝ):ℂ:=z r+w x y t
def xm(r x y t:ℝ):ℂ:=z r-w x y t
def dp(r u x y dx dy P t:ℝ):ℂ:=dz r u P+dw x y dx dy P t
def dm(r u x y dx dy P t:ℝ):ℂ:=dz r u P-dw x y dx dy P t
/-- Literal M'=e^(-Φ/2)M1 and N'=e^(Φ/2)N1/i from actual
 aligned ξ,χ together with a general heavy orthogonal perturbation. -/
def M(r u x y dx dy P b c t:ℝ):ℂ:=dp r u x y dx dy P t+((c/2:ℝ):ℂ)*xp r x y t
def N(r u x y dx dy P b c t:ℝ):ℂ:=dm r u x y dx dy P t-((c/2:ℝ):ℂ)*xm r x y t-I*b*xp r x y t
def normC(a:ℂ):ℝ:=a.re^2+a.im^2
def Q(P b:ℝ):ℝ:=P-b/2
def mn(r u x y dx dy P b c t:ℝ):ℝ:=normC (M r u x y dx dy P b c t)+normC (N r u x y dx dy P b c t)
def base(r u P b c:ℝ):ℝ:=2*(u^2+r^2*(Q P b)^2)+r^2*(b^2+c^2)/2
def linear(r u x y dx dy P b c:ℝ):ℝ:=2*(x*(c*u+r*b^2)+y*(b*u-r*b*c)+r*c*dx+r*b*dy)
def quad(x y dx dy P b c:ℝ):ℝ:=
 (dx-P*y+c*x/2)^2+(dy+P*x+c*y/2)^2+(-dx+P*y+c*x/2+b*y)^2+(-dy-P*x+c*y/2-b*x)^2
lemma actual_MN_path(r u x y dx dy P b c t:ℝ):
 mn r u x y dx dy P b c t=base r u P b c+t*linear r u x y dx dy P b c+t^2*quad x y dx dy P b c:=by
 unfold mn M N normC base linear quad Q dp dm xp xm dz dw z w
 simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.div_re,Complex.div_im] <;> norm_num <;>ring
lemma actual_MN_jet(r u x y dx dy P b c:ℝ):HasDerivAt (mn r u x y dx dy P b c) (linear r u x y dx dy P b c) 0:=by
 have E:mn r u x y dx dy P b c=(fun t:ℝ=>base r u P b c+t*linear r u x y dx dy P b c+t^2*quad x y dx dy P b c):=funext fun t=>actual_MN_path r u x y dx dy P b c t
 rw [E]
 apply ((((hasDerivAt_id' (0:ℝ)).mul_const (linear r u x y dx dy P b c)).const_add (base r u P b c)).add ((hasDerivAt_pow 2 (0:ℝ)).mul_const (quad x y dx dy P b c))).congr_deriv
 norm_num
/-- Original K1 scalar part ξ*Dχ+ξDχ*−χDξ*−χ*Dξ,
 expressed in scaled xplus,xminus, at fixed E=−A,h=0. -/
def kRaw(X Y DX DY:ℂ)(b c:ℝ):ℂ:=2*b*star X*X+I*(star X*DY+star Y*DX-X*star DY-Y*star DX)-I*c*(star X*Y-X*star Y)
def k(r u x y dx dy P b c t:ℝ):ℝ:=(kRaw (xp r x y t) (xm r x y t) (dp r u x y dx dy P t) (dm r u x y dx dy P t) b c).re
def kQuad(x y dx dy P b:ℝ):ℝ:=2*b*(x^2+y^2)+4*(x*dy-y*dx+P*(x^2+y^2))
lemma actual_K1_path(r u x y dx dy P b c t:ℝ):
 k r u x y dx dy P b c t= -4*r^2*Q P b+4*t*r*(b*x-c*y)+t^2*kQuad x y dx dy P b:=by
 unfold k kRaw xp xm dp dm dz dw w z Q kQuad
 simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;>ring
lemma actual_K1_jet(r u x y dx dy P b c:ℝ):HasDerivAt (k r u x y dx dy P b c) (4*r*(b*x-c*y)) 0:=by
 have E0:k r u x y dx dy P b c=(fun t:ℝ=> -4*r^2*Q P b+4*t*r*(b*x-c*y)+t^2*kQuad x y dx dy P b):=funext fun t=>actual_K1_path r u x y dx dy P b c t
 rw [E0]
 have E:(fun t:ℝ=> -4*r^2*Q P b+4*t*r*(b*x-c*y)+t^2*kQuad x y dx dy P b)=fun t=> -4*r^2*Q P b+t*(4*r*(b*x-c*y))+t^2*kQuad x y dx dy P b:=by funext t;ring
 rw [E]
 apply ((((hasDerivAt_id' (0:ℝ)).mul_const (4*r*(b*x-c*y))).const_add (-4*r^2*Q P b)).add ((hasDerivAt_pow 2 (0:ℝ)).mul_const (kQuad x y dx dy P b))).congr_deriv
 norm_num
/-- Original e^Z=1+3i(ξ*χ−ξχ*) and angle mass norm
 from M0=3iξ,N0=3i(χ−aξ), after scaling τ doublet. -/
def Page(r x y t:ℝ):ℝ:=(1+3*I*(star (xp r x y t)*(I*xm r x y t)-(xp r x y t)*star (I*xm r x y t))).re
def angularMass(r x y t:ℝ):ℝ:=9*(normC (xp r x y t)+normC (xm r x y t))
lemma actual_potential_even(r x y t:ℝ):Page r x y t=1-6*(r^2-t^2*(x^2+y^2)) ∧ angularMass r x y t=18*(r^2+t^2*(x^2+y^2)):=by
 constructor <;>simp only [Page,angularMass,normC,xp,xm,z,w] <;>simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;>ring
/-- Both internal flux potential sources have no first normal jet. -/
lemma actual_potential_normal(r x y:ℝ):HasDerivAt (Page r x y) 0 0 ∧ HasDerivAt (angularMass r x y) 0 0:=by
 constructor
 · have E:Page r x y=(fun t:ℝ=>1-6*(r^2-t^2*(x^2+y^2))):=funext fun t=>(actual_potential_even r x y t).1
   rw [E]
   apply (((((hasDerivAt_pow 2 (0:ℝ)).mul_const (x^2+y^2)).const_sub (r^2)).const_mul 6).const_sub 1).congr_deriv;norm_num
 · have E:angularMass r x y=(fun t:ℝ=>18*(r^2+t^2*(x^2+y^2))):=funext fun t=>(actual_potential_even r x y t).2
   rw [E]
   apply ((((hasDerivAt_pow 2 (0:ℝ)).mul_const (x^2+y^2)).const_add (r^2)).const_mul 18).congr_deriv;norm_num
#print axioms actual_MN_path
#print axioms actual_MN_jet
#print axioms actual_K1_path
#print axioms actual_K1_jet
#print axioms actual_potential_even
#print axioms actual_potential_normal
end AdS5CFT4.Moduli.SE5DynamicChiralMatter
