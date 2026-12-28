import AdS5CFT4.Localization.CurvatureNotebookJet
import AdS5CFT4.Localization.CurvatureContourContinuity
/-! Continuous second-order jets on the compact circle parameters.
Multiplication keeps the actual continuous remainder, so an
integrated coefficient cannot silently assume interchange between
weak powers and infinite contour sums. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureContour (circle2 circle2_support)
open AdS5CFT4.Localization.CurvatureNotebook

abbrev Point:=ℝ×ℝ
abbrev T:=ℝ×Point

def domain (r:ℝ):Set T:=Icc (-r) r ×ˢ univ
def compactDomain (r:ℝ):Set T:=Icc (-r) r ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)

structure Expansion(r:ℝ)(f:ℝ→Point→ℂ)(a b c:Point→ℂ) where
  rem:ℝ→Point→ℂ
  identity:∀g∈Icc (-r) r,∀p,f g p=a p+(g:ℂ)*b p+(g:ℂ)^2*(c p+rem g p)
  a_cont:Continuous a
  b_cont:Continuous b
  c_cont:Continuous c
  rem_cont:ContinuousOn (fun p:T=>rem p.1 p.2) (domain r)
  rem_zero:∀p,rem 0 p=0

def expansion_const(r:ℝ)(a:Point→ℂ)(A:Continuous a):
    Expansion r (fun _ p=>a p) a (fun _=>0) (fun _=>0) where
  rem:=fun _ _=>0
  identity:=by intros;simp
  a_cont:=A
  b_cont:=continuous_const
  c_cont:=continuous_const
  rem_cont:=continuousOn_const
  rem_zero:=by simp
def expansion_linear(r:ℝ)(b:Point→ℂ)(B:Continuous b):
    Expansion r (fun g p=>(g:ℂ)*b p) (fun _=>0) b (fun _=>0) where
  rem:=fun _ _=>0
  identity:=by intros;simp
  a_cont:=continuous_const
  b_cont:=B
  c_cont:=continuous_const
  rem_cont:=continuousOn_const
  rem_zero:=by simp

def addExpansion{r:ℝ}{f h:ℝ→Point→ℂ}{a b c A B C:Point→ℂ}
    (F:Expansion r f a b c)(H:Expansion r h A B C):
    Expansion r (fun g p=>f g p+h g p) (fun p=>a p+A p) (fun p=>b p+B p) (fun p=>c p+C p) where
  rem:=fun g p=>F.rem g p+H.rem g p
  identity:=by intro g G p; rw [F.identity g G p,H.identity g G p];ring
  a_cont:=F.a_cont.add H.a_cont
  b_cont:=F.b_cont.add H.b_cont
  c_cont:=F.c_cont.add H.c_cont
  rem_cont:=F.rem_cont.add H.rem_cont
  rem_zero:=by intro p;rw [F.rem_zero,H.rem_zero,add_zero]

def mulExpansion{r:ℝ}{f h:ℝ→Point→ℂ}{a b c A B C:Point→ℂ}
    (F:Expansion r f a b c)(H:Expansion r h A B C):
    Expansion r (fun g p=>f g p*h g p) (fun p=>a p*A p)
      (fun p=>a p*B p+b p*A p) (fun p=>a p*C p+b p*B p+c p*A p) where
  rem:=fun g p=>a p*H.rem g p+F.rem g p*A p+
      (g:ℂ)*(b p*(C p+H.rem g p)+(c p+F.rem g p)*B p)+
      (g:ℂ)^2*(c p+F.rem g p)*(C p+H.rem g p)
  identity:=by intro g G p;rw [F.identity g G p,H.identity g G p];ring
  a_cont:=F.a_cont.mul H.a_cont
  b_cont:=(F.a_cont.mul H.b_cont).add (F.b_cont.mul H.a_cont)
  c_cont:=((F.a_cont.mul H.c_cont).add (F.b_cont.mul H.b_cont)).add (F.c_cont.mul H.a_cont)
  rem_cont:=by
    have ac:ContinuousOn (fun p:T=>a p.2) (domain r):=(F.a_cont.comp continuous_snd).continuousOn
    have bc:ContinuousOn (fun p:T=>b p.2) (domain r):=(F.b_cont.comp continuous_snd).continuousOn
    have cc:ContinuousOn (fun p:T=>c p.2) (domain r):=(F.c_cont.comp continuous_snd).continuousOn
    have Ac:ContinuousOn (fun p:T=>A p.2) (domain r):=(H.a_cont.comp continuous_snd).continuousOn
    have Bc:ContinuousOn (fun p:T=>B p.2) (domain r):=(H.b_cont.comp continuous_snd).continuousOn
    have Cc:ContinuousOn (fun p:T=>C p.2) (domain r):=(H.c_cont.comp continuous_snd).continuousOn
    have Gc:ContinuousOn (fun p:T=>(p.1:ℂ)) (domain r):=(Complex.continuous_ofReal.comp continuous_fst).continuousOn
    exact (((ac.mul H.rem_cont).add (F.rem_cont.mul Ac)).add
      (Gc.mul ((bc.mul (Cc.add H.rem_cont)).add ((cc.add F.rem_cont).mul Bc)))).add
      (((Gc.pow 2).mul (cc.add F.rem_cont)).mul (Cc.add H.rem_cont))
  rem_zero:=by intro p;simp [F.rem_zero,H.rem_zero]

def scaleExpansion{r:ℝ}{f:ℝ→Point→ℂ}{a b c:Point→ℂ}
    (F:Expansion r f a b c)(q:ℂ):
    Expansion r (fun g p=>q*f g p) (fun p=>q*a p) (fun p=>q*b p) (fun p=>q*c p) where
  rem:=fun g p=>q*F.rem g p
  identity:=by intro g G p;rw [F.identity g G p];ring
  a_cont:=continuous_const.mul F.a_cont
  b_cont:=continuous_const.mul F.b_cont
  c_cont:=continuous_const.mul F.c_cont
  rem_cont:=continuousOn_const.mul F.rem_cont
  rem_zero:=by intro p;rw [F.rem_zero,mul_zero]

abbrev EvalExpansion(r:ℝ)(f:ℝ→Point→ℂ)(φ P:ℂ)(J:Jet):Type:=
  Expansion r f (fun p=>eval φ P p J.c0) (fun p=>eval φ P p J.c1) (fun p=>eval φ P p J.c2)

def evalConst(r:ℝ)(φ P:ℂ)(a:Poly):
    EvalExpansion r (fun _ p=>eval φ P p a) φ P (const a):=
  expansion_const r _ (eval_cont φ P a)
def evalAdd{r:ℝ}{f h:ℝ→Point→ℂ}{φ P:ℂ}{a b:Jet}
    (F:EvalExpansion r f φ P a)(H:EvalExpansion r h φ P b):
    EvalExpansion r (fun g p=>f g p+h g p) φ P (a+b):=by
  unfold EvalExpansion at *
  convert addExpansion F H using 1 <;> funext p <;> exact eval_add φ P p _ _
def evalMul{r:ℝ}{f h:ℝ→Point→ℂ}{φ P:ℂ}{a b:Jet}
    (F:EvalExpansion r f φ P a)(H:EvalExpansion r h φ P b):
    EvalExpansion r (fun g p=>f g p*h g p) φ P (a*b):=by
  unfold EvalExpansion at *
  convert mulExpansion F H using 1
  · funext p
    change eval φ P p (mul a.c0 b.c0)=_
    rw [eval_mul]
  · funext p
    change eval φ P p (add (mul a.c0 b.c1) (mul a.c1 b.c0))=_
    simp only [eval_add,eval_mul]
  · funext p
    change eval φ P p (add (add (mul a.c0 b.c2) (mul a.c1 b.c1)) (mul a.c2 b.c0))=_
    simp only [eval_add,eval_mul]
def evalScale{r:ℝ}{f:ℝ→Point→ℂ}{φ P:ℂ}{a:Jet}
    (F:EvalExpansion r f φ P a)(q:ℚ):
    EvalExpansion r (fun g p=>(q:ℂ)*f g p) φ P (jscale q a):=by
  unfold EvalExpansion at *
  convert scaleExpansion F (q:ℂ) using 1 <;>
    funext p <;> exact eval_smul φ P p _ _

#print axioms mulExpansion
end AdS5CFT4.Localization.CurvatureWeakJet
