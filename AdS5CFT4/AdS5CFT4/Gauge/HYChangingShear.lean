import AdS5CFT4.Gauge.HYEinsteinJet
/-! # The independently changing-shear original Einstein source
At the rest point choose u_x=ε² v y, u_y=ε² v x, b=1+ε²xy.
Its mixed time/spatial velocity Hessian and acceleration are nonzero,
whereas every first-grad stationary product vanishes. The following
arrays are the actual second-order metric jets in this distinct flow.
-/
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity.EJ.Changing
def cross (i j:Nat):ℝ:=if ((i=2 ∧ j=3) ∨ (i=3 ∧ j=2)) then 1 else 0
def gd (b:Base) (a i j:Nat) (n:Grad):ℝ:=if (n=0) then dg b 0 a i j 0 else if (n=1) then 0 else
  if (a=0) then 2*b.r^2*b.F*cross i j else if (2 ≤ a ∧ min i j=0) then b.r*cross a (max i j) else 0
def gddr (b:Base) (a i j:Nat) (n:Grad):ℝ:=if (n=0) then ddg b 0 1 a i j 0 else if (n=1) then 0 else
  if (a=0) then 2*(2*b.r*b.F+b.r^2*b.D)*cross i j
  else if (2 ≤ a ∧ min i j=0) then cross a (max i j) else 0
def gdd (b:Base) (a e i j:Nat) (n:Grad):ℝ:=
  if (a=1) then gddr b e i j n else if (e=1) then gddr b a i j n else if (n=2) then
    if (min a e=0 ∧ 2 ≤ max a e) then
      if (min i j=0) then -b.R^2*cross (max a e) (max i j) else if (min i j=1) then -cross (max a e) (max i j) else 0
    else if (2 ≤ a ∧ 2 ≤ e ∧ i=0 ∧ j=0) then -4*b.R^2*cross a e else 0
  else 0
def ci (b:Base) (i j:Nat) (n:Grad):ℝ:=if (n=0) then inv b 0 i j 0 else 0
def igd (b:Base) (a i j:Nat) (n:Grad):ℝ:=
  if (n=0) then ig b 0 a i j 0 else if (n=1) then 0 else
  if (a=0) then -2*b.R^2*b.F*cross i j else if (2 ≤ a ∧ min i j=1) then -b.R*cross a (max i j) else 0
def lowC (b:Base) (a i j:Nat) (n:Grad):ℝ:=(gd b i a j n+gd b j a i n-gd b a i j n)/2
def dlowC (b:Base) (e a i j:Nat) (n:Grad):ℝ:=(gdd b e i a j n+gdd b e j a i n-gdd b e a i j n)/2
def Γ (b:Base) (k i j:Nat) (n:Grad):ℝ:=sum5 (fun a=>ci b k a 0*lowC b a i j n)
def ric (b:Base):ℝ:=sum5 (fun k=>sum5 (fun a=>ci b k a 0*(dlowC b k a 2 3 2-dlowC b 3 a 2 k 2)
      +bil (igd b k k a) (lowC b a 2 3) 2-bil (igd b 3 k a) (lowC b a 2 k) 2
      +bil (Γ b k 2 3) (Γ b a k a) 2-bil (Γ b a 2 k) (Γ b k 3 a) 2))
set_option maxHeartbeats 900000 in
theorem actual_changing {r:ℝ} (hr:0<r) (F D E:ℝ):
   -r*ric (atR r F D E)=3*r^2*F+2*r^3*D-r:=by
  norm_num [ric,Γ,lowC,dlowC,ci,igd,gdd,gddr,gd,atR,sum5,bil,cross,inv,ig,ri,ddg,dg,rg,rrg,mixedg,M,MM,MMt,MS,SS,S,δ]
  field_simp [hr.ne'] <;>ring
#print axioms actual_changing
end AdS5CFT4.Gauge.FluidGravity.EJ.Changing

