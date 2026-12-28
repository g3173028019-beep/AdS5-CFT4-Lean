import AdS5CFT4.Localization.CurvatureNotebookFourier
/-! Actual second-order Laurent jets of the normalized source
in the original authors' notebook SimpRes (nine TS terms).
The overall g² and i are factored out. For the tilted kernels
exp(±2φ(u_x−u_y)) is absorbed into the Laurent factors, leaving
only the actual rational-sum kernel before its exponential. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.CurvatureNotebook
open AdS5CFT4.Localization.CurvatureContour

structure Jet where
  c0:Poly
  c1:Poly
  c2:Poly
def const(a:Poly):Jet:=⟨a,[],[]⟩
def jadd (a b:Jet):Jet:=⟨add a.c0 b.c0,add a.c1 b.c1,add a.c2 b.c2⟩
def jmul (a b:Jet):Jet:=⟨mul a.c0 b.c0,
  add (mul a.c0 b.c1) (mul a.c1 b.c0),
  add (add (mul a.c0 b.c2) (mul a.c1 b.c1)) (mul a.c2 b.c0)⟩
def jscale(q:ℚ)(a:Jet):Jet:=⟨smul q a.c0,smul q a.c1,smul q a.c2⟩
instance:Mul Jet:=⟨jmul⟩
instance:Add Jet:=⟨jadd⟩

def X:Poly:=mono 1 0 0 1 0
def iX:Poly:=mono 1 0 0 (-1) 0
def Y:Poly:=mono 1 0 0 0 1
def iY:Poly:=mono 1 0 0 0 (-1)
def U:Poly:=add X iX
def V:Poly:=add Y iY
def Jx:Poly:=add X (smul (-1) iX)
def Jy:Poly:=add Y (smul (-1) iY)
def F:Poly:=mono 1 1 0 0 0
def C:Poly:=add (mono (2/3) 0 1 0 0) (mono 2 2 0 0 0)

-- S±/I1 at positive small g, with diagonal ratio I2/I1=2φg+O(g³).
def rx:Jet:=⟨iX,mono 2 1 0 (-2) 0,
    mul C (mono 1 0 0 (-3) 0)⟩
def ry:Jet:=⟨iY,mono 2 1 0 0 (-2),
    mul C (mono 1 0 0 0 (-3))⟩
def rho:Jet:=⟨[],mono 2 1 0 0 0,[]⟩
-- Entire exponential jet of 4φg times the indicated Laurent polynomial.
def ex(a:Poly):Jet:=⟨one,smul 4 (mul F a),smul 8 (mul (mul F F) (mul a a))⟩
def ep:Jet:=ex (add iX (smul (-1) iY))
def ep2:Jet:=ex (add X (smul (-1) iY))
def em:Jet:=ex (add iY (smul (-1) iX))

def jUV:Jet:=const (mul U V)
def both:Jet:=const (mul (mul U V) (mul Jx Jy))
def left:Jet:=const (mul (mul U V) Jx)
def right:Jet:=const (mul (mul U V) Jy)

-- These are the nine TS structures with actual g normalization,
-- expressed after dividing the contour density by i*g² and
-- cancelling each simple end pole by its own Zhukovsky Jacobian.
def pA1:Jet:=jscale (-2) (both*ry*ry*ep)
def pA2:Jet:=jscale (-2) (both*rx*ry*ep2)
def zA:Jet:=jscale 2 (both*rx*ry)
def pR1:Jet:=jscale 2 (left*ry*ep)
def pR2:Jet:=jscale 2 (right*ry*ep)
def pB:Jet:=right*rho*ry*ry*ep
def mB:Jet:=right*rho*rx*rx*em
def zB:Jet:=jscale (-2) (right*rho*rx*ry)
def zR:Jet:=jscale (-4) (const (mul X (mul V Jy))*ry)

def plus:Jet:=pA1+pA2+pR1+pR2+pB
def zero:Jet:=zA+zB+zR
def minus:Jet:=mB
-- u_x−u_y = g(U−V) exactly, for the kernel Taylor coefficients.
def d:Jet:=⟨[],add U (smul (-1) V),[]⟩

def jeval (f P:ℂ)(p:ℝ×ℝ)(a:Jet):ℂ × ℂ × ℂ:=
  (eval f P p a.c0,eval f P p a.c1,eval f P p a.c2)
def tripleMul (a b:ℂ × ℂ × ℂ):ℂ × ℂ × ℂ:=
  (a.1*b.1,a.1*b.2.1+a.2.1*b.1,a.1*b.2.2+a.2.1*b.2.1+a.2.2*b.1)
theorem actual_jet_mul(f P:ℂ)(p:ℝ×ℝ)(a b:Jet):
    jeval f P p (a*b)=tripleMul (jeval f P p a) (jeval f P p b):=by
  unfold jeval tripleMul
  change (eval f P p (mul a.c0 b.c0),eval f P p (add (mul a.c0 b.c1) (mul a.c1 b.c0)),
    eval f P p (add (add (mul a.c0 b.c2) (mul a.c1 b.c1)) (mul a.c2 b.c0)))=_
  simp only [eval_mul,eval_add]
#print axioms actual_jet_mul
end AdS5CFT4.Localization.CurvatureNotebook
