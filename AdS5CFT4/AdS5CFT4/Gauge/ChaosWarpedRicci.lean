import AdS4CFT3.HorizonDifferential
/-! # Add the missing fifth coordinate to the reusable 4D metric engine
For g₅=G₄+W dy² with ∂y=0, compute 4 Ric₅ on base indices by genuine
five-index contractions. No four-dimensional RN field equation, matter
term, or four-dimensional pole-skipping scale is imported. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos
open AdS4CFT3.Planar.Hor
variable {K:Type*} [CommRing K]
abbrev Ax:=Option Idx
def S5 (f:Ax→K):=f none+S (fun i=>f (some i))
def block (g:Idx→Idx→K) (w:K):Ax→Ax→K
 | some a,some b=>g a b | none,none=>w | _,_=>0
structure Fibre (K:Type*) where
  w:K
  inv:K
  dw:Idx→K
  di:Idx→K
  dd:Idx→Idx→K
def gi5 (g:Frame K) (w:Fibre K):=block g.gi w.inv
def dg5 (g:Frame K) (w:Fibre K) :Ax→Ax→Ax→K
 | some a=>block (g.dg a) (w.dw a) | none=>fun _ _=>0
def dgi5 (g:Frame K) (w:Fibre K):Ax→Ax→Ax→K
 | some a=>block (g.dgi a) (w.di a) | none=>fun _ _=>0
def dd5 (g:Frame K) (w:Fibre K):Ax→Ax→Ax→Ax→K
 | some a,some b=>block (g.dd a b) (w.dd a b) | _,_=>fun _ _=>0
def lo5 (g:Frame K) (w:Fibre K) (a b c:Ax):=dg5 g w b a c+dg5 g w c a b-dg5 g w a b c
def dlo5 (g:Frame K) (w:Fibre K) (a i j k:Ax):=dd5 g w a j i k+dd5 g w a k i j-dd5 g w a i j k
def gamma5 (g:Frame K) (w:Fibre K) (i j k:Ax):=S5 fun l=>gi5 g w i l*lo5 g w l j k
def dgamma5 (g:Frame K) (w:Fibre K) (a i j k:Ax):=S5 fun l=>dgi5 g w a i l*lo5 g w l j k+gi5 g w i l*dlo5 g w a l j k
def div5 (g:Frame K) (w:Fibre K) (j k:Ax):=S5 fun i=>dgamma5 g w i i j k-dgamma5 g w k i j i
def prod5 (g:Frame K) (w:Fibre K) (j k:Ax):=S5 fun i=>S5 fun l=>gamma5 g w i i l*gamma5 g w l j k-gamma5 g w i k l*gamma5 g w l j i
def fourRic5 (g:Frame K) (w:Fibre K) (j k:Ax):=div5 g w j k+div5 g w j k+prod5 g w j k
def logW (w:Fibre K) (a:Idx):=w.inv*w.dw a
def dlogW (w:Fibre K) (a b:Idx):=w.di a*w.dw b+w.inv*w.dd a b
private theorem SS (f g:Idx→K):S (fun i=>f i+g i)=S f+S g:=by unfold S;ring
theorem baseΓ (g:Frame K) (w:Fibre K) (i j k:Idx):gamma5 g w (some i) (some j) (some k)=gamma g i j k:=by simp [gamma5,S5,gi5,dg5,lo5,block,gamma,lo]
theorem baseΓd (g:Frame K) (w:Fibre K) (a i j k:Idx):dgamma5 g w (some a) (some i) (some j) (some k)=dgamma g a i j k:=by simp [dgamma5,S5,gi5,dgi5,dg5,dd5,lo5,dlo5,block,dgamma,lo,dlo]
private theorem gffb (g:Frame K) (w:Fibre K) (l:Idx):gamma5 g w none none (some l)=logW w l:=by simp [gamma5,S5,S,lo5,dg5,gi5,block,logW]
private theorem gfbf (g:Frame K) (w:Fibre K) (l:Idx):gamma5 g w none (some l) none=logW w l:=by simp [gamma5,S5,S,lo5,dg5,gi5,block,logW]
private theorem gfbb (g:Frame K) (w:Fibre K) (i l:Idx):gamma5 g w none (some i) (some l)=0:=by simp [gamma5,S5,S,lo5,dg5,gi5,block]
private theorem gbfb (g:Frame K) (w:Fibre K) (i l:Idx):gamma5 g w (some i) none (some l)=0:=by simp [gamma5,S5,S,lo5,dg5,gi5,block]
private theorem gbbf (g:Frame K) (w:Fibre K) (i l:Idx):gamma5 g w (some i) (some l) none=0:=by simp [gamma5,S5,S,lo5,dg5,gi5,block]
private theorem gfff (g:Frame K) (w:Fibre K):gamma5 g w none none none=0:=by simp [gamma5,S5,S,lo5,dg5,gi5,block]
theorem warp_div (g:Frame K) (w:Fibre K) (a b:Idx):div5 g w (some a) (some b)=divergence g a b-dlogW w b a:=by
  have d0:dgamma5 g w none none (some a) (some b)=0:=by simp [dgamma5,S5,S,lo5,dlo5,dgi5,gi5,dg5,dd5,block]
  have d1:dgamma5 g w (some b) none (some a) none=dlogW w b a:=by simp [dgamma5,S5,S,lo5,dlo5,dgi5,gi5,dg5,dd5,block,dlogW]
  simp [div5,S5,d0,d1,baseΓd,divergence];ring
theorem warp_prod (g:Frame K) (w:Fibre K) (a b:Idx):prod5 g w (some a) (some b)=product g a b+
    S (fun l=>logW w l*gamma g l a b)-logW w a*logW w b:=by
  simp [prod5,S5,baseΓ,gffb,gfbf,gfbb,gbfb,gbbf,gfff,product,S];ring
theorem fifth_dimension (g:Frame K) (w:Fibre K) (a b:Idx):
  fourRic5 g w (some a) (some b)=fourRic g a b-2*dlogW w b a+S (fun l=>logW w l*gamma g l a b)-logW w a*logW w b:=by rw [fourRic5,warp_div,warp_prod,fourRic];ring
#print axioms fifth_dimension
end AdS5CFT4.Gauge.Chaos
