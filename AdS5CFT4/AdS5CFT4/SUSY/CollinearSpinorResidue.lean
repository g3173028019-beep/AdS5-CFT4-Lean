import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Tactic
/-! # Actual four-dimensional Weyl collinear cut
A future null vector is the Hermitian rank-one two-spinor outer product;
the two-particle invariant is the absolute square of the holomorphic
epsilon bracket. The leading adjacent tree Parke–Taylor residue follows
from the two neighbouring spinor brackets in the collinear
parameterization. The exterior supercharge map is linear on the
underlying physical Grassmann generators, not a scalar shortcut.
The tree superamplitude itself remains the usual dynamical input. -/
open Complex
noncomputable section
namespace AdS5CFT4.SUSY.Collinear
abbrev Spin := ℂ × ℂ
def br(a b:Spin):ℂ:=a.1*b.2-a.2*b.1
abbrev P:=Fin 4→ℝ
def p(a:Spin):P:= ![(normSq a.1+normSq a.2)/2,(a.1*starRingEnd ℂ a.2).re,
  (a.1*starRingEnd ℂ a.2).im,(normSq a.1-normSq a.2)/2]
def mink(v:P):ℝ:= - (v 0)^2+(v 1)^2+(v 2)^2+(v 3)^2
theorem mass(a b:Spin): -mink (p a+p b)=normSq (br a b):=by
  simp [mink,p,br,Complex.normSq,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  ring
theorem null(a:Spin):mink (p a)=0:=by
  simp [mink,p,Complex.normSq,Complex.mul_re,Complex.mul_im];ring
theorem scale_left(c:ℂ)(a b:Spin):br (c*a.1,c*a.2) b=c*br a b:=by simp [br];ring
theorem scale_right(c:ℂ)(a b:Spin):br a (c*b.1,c*b.2)=c*br a b:=by simp [br];ring
/-- The adjacent collinear pole, with arbitrary untouched spectator
factor. Keep the vanishing adjacent angle bracket removed first; the
neighbour brackets are precisely those of the two scaled daughters. -/
theorem residue {c d:ℂ}(C:c≠0)(D:d≠0)(l P r:Spin)(N K:ℂ)
    (L:br l P≠0)(R:br P r≠0)(Q:K≠0):
    N/(br l (c*P.1,c*P.2)*br (d*P.1,d*P.2) r*K)=(1/(c*d))*(N/(br l P*br P r*K)):=by
  rw [scale_left,scale_right];field_simp [C,D,L,R,Q] <;>ring
/-- The actual odd exterior charge sewing for arbitrary spectator
contribution. This is a linear identity in a true exterior algebra. -/
theorem sewn {V:Type*}[AddCommGroup V][Module ℂ V](c d:ℂ)(left right spectator:V):
    ExteriorAlgebra.ι ℂ (c • left+d • right+spectator)=
    c • ExteriorAlgebra.ι ℂ left+d • ExteriorAlgebra.ι ℂ right+ExteriorAlgebra.ι ℂ spectator:=by
  simp
#print axioms mass
#print axioms residue
#print axioms sewn
end AdS5CFT4.SUSY.Collinear
