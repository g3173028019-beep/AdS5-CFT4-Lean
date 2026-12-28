import AdS5CFT4.Gauge.CartanChiralForms
/-! Genuine local exterior slots for the independent Abelian
Cartan sources. The actual 2+2 and 1+2+2 shuffle functions
from CartanChiralForms are reused. First ordinary coordinate
jets are kept separate from derived exterior coefficients. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanDual
open CartanChiral (Idx Pnt One Two wedge4 wedge5 spaceD)
abbrev Three:=Idx→Idx→Idx→ℝ
abbrev Four:=Idx→Idx→Idx→Idx→ℝ
abbrev Five:=Idx→Idx→Idx→Idx→Idx→ℝ

def d1(P:Two):Two:=fun i j=>P i j-P j i
def d2(Q:Three):Three:=fun i j k=>Q i j k-Q j i k+Q k i j
def d3(R:Four):Four:=fun i j k l=>R i j k l-R j i k l+R k i j l-R l i j k
def w11(A B:One):Two:=fun i j=>A i*B j-A j*B i
def w12(A:One)(F:Two):Three:=fun i j k=>A i*F j k-A j*F i k+A k*F i j
def w13(A:One)(D:Three):Four:=fun i j k l=>A i*D j k l-A j*D i k l+A k*D i j l-A l*D i j k

def w12Jet(A:One)(F:Two)(P:Two)(Q:Three):Four:=fun s i j k=>
  w12 (P s) F i j k+w12 A (Q s) i j k

theorem d_w12(A:One)(F:Two)(P:Two)(Q:Three)(i j k l:Idx):
    d3 (w12Jet A F P Q) i j k l=
      wedge4 (d1 P) F i j k l-w13 A (d2 Q) i j k l:=by
  unfold d3 w12Jet w12 wedge4 d1 w13 d2
  ring

def prodJet(chi:ℝ)(L:One)(F:Two)(Q:Three):Three:=fun s i j=>L s*F i j+chi*Q s i j
theorem d_scalarF(chi:ℝ)(L:One)(F:Two)(Q:Three)(i j k:Idx):
    d2 (prodJet chi L F Q) i j k=w12 L F i j k+chi*d2 Q i j k:=by
  unfold d2 prodJet w12;ring

theorem actual_scalarF_jet {chi:ℝ→ℝ}{F:ℝ→Two}{t v:ℝ}{Q:Two}
    (L:HasDerivAt chi v t)(J:∀i j,HasDerivAt (fun s=>F s i j) (Q i j) t)(i j:Idx):
    HasDerivAt (fun s=>chi s*F s i j) (v*F t i j+chi t*Q i j) t:=by
  apply (L.mul (J i j)).congr_deriv
  ring

theorem actual_w12_jet {A:ℝ→One}{F:ℝ→Two}{t:ℝ}{P:One}{Q:Two}
    (JA:∀i,HasDerivAt (fun s=>A s i) (P i) t)
    (JF:∀i j,HasDerivAt (fun s=>F s i j) (Q i j) t)(i j k:Idx):
    HasDerivAt (fun s=>w12 (A s) (F s) i j k)
      (w12 P (F t) i j k+w12 (A t) Q i j k) t:=by
  unfold w12
  apply (((JA i).mul (JF j k)).sub ((JA j).mul (JF i k)) |>.add ((JA k).mul (JF i j))).congr_deriv
  ring

def d1Jet(R:Three):Three:=fun a i j=>R a i j-R a j i
def d2Jet(S:Four):Four:=fun a i j k=>S a i j k-S a j i k+S a k i j

theorem dd_scalar(P:Two)(sym:∀i j,P i j=P j i)(i j:Idx):d1 P i j=0:=by unfold d1;rw [sym i j];ring
theorem dd_one(R:Three)(sym:∀i j k,R i j k=R j i k)(i j k:Idx):
    d2 (d1Jet R) i j k=0:=by
  unfold d2 d1Jet
  rw [sym i j k,sym i k j,sym j k i];ring

theorem dd_two(S:Four)(sym:∀i j k l,S i j k l=S j i k l)(i j k l:Idx):
    d3 (d2Jet S) i j k l=0:=by
  unfold d3 d2Jet
  rw [sym i j k l,sym i k j l,sym i l j k,sym j k i l,sym j l i k,sym k l i j]
  ring

/-- The exterior jet is literally CartanChiral.spaceD of the
original gauge potential, hence no arbitrary assignment of F. -/
theorem actual_coordinate_F (A:Pnt→One)(x:Pnt)(i j:Idx):
    CartanChiral.exterior A x i j=d1 (fun i j=>spaceD (fun y=>A y j) x i) i j:=rfl

#print axioms d_w12
#print axioms d_scalarF
#print axioms actual_w12_jet
#print axioms dd_one
#print axioms dd_two
end AdS5CFT4.Gauge.CartanDual
