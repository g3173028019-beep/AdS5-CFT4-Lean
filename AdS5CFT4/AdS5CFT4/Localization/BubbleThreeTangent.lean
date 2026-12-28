import AdS5CFT4.Localization.BubbleThreeOrbits
/-! Actual complex tangent to the moment-map equations and the
infinitesimal complex gauge orbit. The two quotient coordinates
at each of the three normalized seeds are proven, not coords off
from a guessed index. -/
noncomputable section
namespace AdS5CFT4.Localization.BubbleThree

def add(d v:Data):Data:=⟨d.a+v.a,d.b+v.b,d.ih+v.ih,d.il+v.il,d.jh+v.jh,d.jl+v.jl⟩
def scale(s:ℂ)(v:Data):Data:=⟨s*v.a,s*v.b,s*v.ih,s*v.il,s*v.jh,s*v.jl⟩
def momentH(d:Data):ℂ:=-d.a*d.b+d.ih*d.jh
def momentL(d:Data):ℂ:=d.a*d.b+d.il*d.jl
def linH(d v:Data):ℂ:=-v.a*d.b-d.a*v.b+v.ih*d.jh+d.ih*v.jh
def linL(d v:Data):ℂ:=v.a*d.b+d.a*v.b+v.il*d.jl+d.il*v.jl
def tangent(d v:Data):Prop:=linH d v=0∧linL d v=0
theorem actual_linearization(d v:Data)(ε:ℂ):
    momentH (add d (scale ε v))=momentH d+ε*linH d v+ε^2*momentH v ∧
    momentL (add d (scale ε v))=momentL d+ε*linL d v+ε^2*momentL v:=by
  constructor <;>simp [momentH,momentL,add,scale,linH,linL] <;>ring

def gaugeT(d:Data)(uH uL:ℂ):Data:=
  ⟨(uL-uH)*d.a,(uH-uL)*d.b,uH*d.ih,uL*d.il,-uH*d.jh,-uL*d.jl⟩
theorem actual_gauge_variation(d:Data)(uH uL ε:ℂ)(H:1+ε*uH≠0)(L:1+ε*uL≠0):
    let v:=act 1 1 (1+ε*uH) (1+ε*uL) d
    let g:=gaugeT d uH uL
    (1+ε*uH)*(v.a-d.a)=ε*g.a ∧
    (1+ε*uL)*(v.b-d.b)=ε*g.b ∧
    v.ih-d.ih=ε*g.ih ∧ v.il-d.il=ε*g.il ∧
    (1+ε*uH)*(v.jh-d.jh)=ε*g.jh ∧
    (1+ε*uL)*(v.jl-d.jl)=ε*g.jl:=by
  dsimp
  repeat' apply And.intro
  all_goals simp [act,gaugeT] <;>field_simp [H,L] <;>ring
theorem gauge_tangent(d:Data)(D:moment d)(uH uL:ℂ):
    tangent d (gaugeT d uH uL):=by
  unfold tangent linH linL gaugeT
  constructor <;>ring

-- Two surviving tangent coordinates in the fixed-seed quotients.
def coords(k:Fin 3)(v:Data):ℂ × ℂ:=
  match k with
  | 0 =>(v.a,v.b)
  | 1 =>(v.il,v.jl)
  | 2 =>(v.ih,v.jh)
def sliceVel(k:Fin 3)(p:ℂ × ℂ):Data:=
  match k with
  | 0 =>⟨p.1,p.2,0,0,0,0⟩
  | 1 =>⟨0,0,0,p.1,0,p.2⟩
  | 2 =>⟨0,0,p.1,0,p.2,0⟩
def gaugeRead(k:Fin 3)(v:Data):ℂ × ℂ:=
  match k with
  | 0 =>(v.ih,v.il)
  | 1 =>(v.ih,v.ih+v.a)
  | 2 =>(v.il+v.b,v.il)
theorem normal_tangent(k:Fin 3)(p:ℂ × ℂ):tangent (seed k) (sliceVel k p):=by
  fin_cases k <;>simp [seed,sliceVel,tangent,linH,linL]
theorem normal_read(k:Fin 3)(p:ℂ × ℂ):coords k (sliceVel k p)=p:=by fin_cases k <;>rfl
theorem gauge_read(k:Fin 3)(uH uL:ℂ):coords k (gaugeT (seed k) uH uL)=(0,0):=by
  fin_cases k <;>simp [coords,gaugeT,seed]
theorem split_tangent(k:Fin 3)(v:Data)(T:tangent (seed k) v):
    v=add (sliceVel k (coords k v)) (gaugeT (seed k) (gaugeRead k v).1 (gaugeRead k v).2):=by
  fin_cases k
  · simp [tangent,seed,linH,linL] at T
    apply data_ext <;>simp [add,sliceVel,coords,gaugeT,gaugeRead,seed,T.1,T.2]
  · simp [tangent,seed,linH,linL] at T
    have JH:v.jh=0:=by linear_combination T.1+T.2
    apply data_ext <;>simp [add,sliceVel,coords,gaugeT,gaugeRead,seed,T.2,JH]
  · simp [tangent,seed,linH,linL] at T
    have JL:v.jl=0:=by linear_combination T.2-T.1
    apply data_ext <;>simp [add,sliceVel,coords,gaugeT,gaugeRead,seed,T.1,JL]
#print axioms actual_linearization
#print axioms actual_gauge_variation
#print axioms split_tangent
end AdS5CFT4.Localization.BubbleThree
