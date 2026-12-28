import Mathlib.Tactic
/-! # Reconstructed genuine 5D stationary rest-frame Einstein jet
Use b=1+ε² xᵀM²x/2, u_i=εΣ_k M_ki x_k, u_v=−sqrt(1+u_i u_i).
The first-gradient fluid metric is r²η_{μν}+u_μu_ν/(b⁴r²)
−r(u_μ a_ν+u_ν a_μ)+r² b F(br)(P∇u+transpose, trace-free),
with g_{rμ}=−u_μ. These are its coefficients and first/second derivatives
at the local rest point (ε² order). Radial derivative is retained explicitly.
-/
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity.EJ
abbrev Grad:=Fin 3
structure Base where
  r:ℝ
  R:ℝ
  F:ℝ
  D:ℝ
  E:ℝ
def atR (r F D E:ℝ):Base:=⟨r,1/r,F,D,E⟩
def sum5 (f:Nat→ℝ):=f 0+f 1+f 2+f 3+f 4
def δ (i j:Nat):ℝ:=if (i=j) then 1 else 0
def M (z:ℝ) (i j:Nat):ℝ:=if ((i=2 ∨ i=3) ∧ j=4) then 1 else if (i=4 ∧ (j=2 ∨ j=3)) then z else 0
def S (z:ℝ) (i j:Nat):=M z i j+M z j i
def MM (z:ℝ) (i j:Nat):=sum5 (fun k=>M z i k*M z k j)
def MMt (z:ℝ) (i j:Nat):=sum5 (fun k=>M z i k*M z j k)
def MS (z:ℝ) (i j:Nat):=sum5 (fun k=>M z i k*S z k j)
def SS (z:ℝ) (i j:Nat):=sum5 (fun k=>S z i k*S z k j)
def edge (i j:Nat):ℝ:=S 0 i j
def diagB (i j:Nat):ℝ:=SS 0 i j
def bil (a b:Grad→ℝ) : Grad→ℝ := ![a 0*b 0,a 0*b 1+a 1*b 0,a 0*b 2+a 1*b 1+a 2*b 0]
def cg (b:Base) (z:ℝ) (i j:Nat) : Grad→ℝ:= ![
  if (i=0 ∧ j=0) then -b.r^2+b.R^2 else if ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) then 1 else if (2 ≤ i ∧ 2 ≤ j) then b.r^2*δ i j else 0,
  if (2 ≤ i ∧ 2 ≤ j) then b.r^2*b.F*S z i j else 0,0]
def rg (b:Base) (z:ℝ) (i j:Nat) : Grad→ℝ:= ![
  if (i=0 ∧ j=0) then -2*b.r-2*b.R^3 else if (2 ≤ i ∧ 2 ≤ j) then 2*b.r*δ i j else 0,
  if (2 ≤ i ∧ 2 ≤ j) then (2*b.r*b.F+b.r^2*b.D)*S z i j else 0,0]
def rrg (b:Base) (z:ℝ) (i j:Nat) : Grad→ℝ:= ![
  if (i=0 ∧ j=0) then -2+6*b.R^4 else if (2 ≤ i ∧ 2 ≤ j) then 2*δ i j else 0,
  if (2 ≤ i ∧ 2 ≤ j) then (2*b.F+4*b.r*b.D+b.r^2*b.E)*S z i j else 0,0]
def dg (b:Base) (z:ℝ) (e i j:Nat) (n:Grad):ℝ:=
  if (e=1) then rg b z i j n else if (e=0) then 0 else
  (![0,
    if (min i j=0 ∧ 2 ≤ max i j) then -b.R^2*M z e (max i j) else if (min i j=1 ∧ 2 ≤ max i j) then -M z e (max i j) else 0,
    if (min i j=0 ∧ 2 ≤ max i j) then b.r*MM z e (max i j)-b.r^2*b.F*MS z e (max i j) else 0]:Grad→ℝ) n
def mixedg (b:Base) (z:ℝ) (e i j:Nat):Grad→ℝ:= ![0,
  if (min i j=0 ∧ 2 ≤ max i j) then 2*b.R^3*M z e (max i j) else 0,
  if (min i j=0 ∧ 2 ≤ max i j) then MM z e (max i j)-(2*b.r*b.F+b.r^2*b.D)*MS z e (max i j) else 0]
def ddg (b:Base) (z:ℝ) (a e i j:Nat) (n:Grad):ℝ:=
  if (a=0 ∨ e=0) then 0 else if (a=1 ∧ e=1) then rrg b z i j n
  else if (a=1) then mixedg b z e i j n else if (e=1) then mixedg b z a i j n else
  (![0,0,
    if (i=0 ∧ j=0) then b.R^2*(2*MMt z a e-4*MM z a e)
    else if (min i j=0 ∧ max i j=1) then MMt z a e
    else if (2 ≤ i ∧ 2 ≤ j) then b.R^2*(M z a i*M z e j+M z e i*M z a j) else 0]:Grad→ℝ) n
def inv (b:Base) (z:ℝ) (i j:Nat):Grad→ℝ:= ![
  if ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) then 1 else if (i=1 ∧ j=1) then b.r^2-b.R^2 else if (2 ≤ i ∧ 2 ≤ j) then b.R^2*δ i j else 0,
  if (2 ≤ i ∧ 2 ≤ j) then -b.R^2*b.F*S z i j else 0,
  if (2 ≤ i ∧ 2 ≤ j) then b.R^2*b.F^2*SS z i j else 0]
def ri (b:Base) (z:ℝ) (i j:Nat):Grad→ℝ:= ![
  if (i=1 ∧ j=1) then 2*b.r+2*b.R^3 else if (2 ≤ i ∧ 2 ≤ j) then -2*b.R^3*δ i j else 0,
  if (2 ≤ i ∧ 2 ≤ j) then (2*b.R^3*b.F-b.R^2*b.D)*S z i j else 0,
  if (2 ≤ i ∧ 2 ≤ j) then (2*b.R^2*b.F*b.D-2*b.R^3*b.F^2)*SS z i j else 0]
def ig (b:Base) (z:ℝ) (e i j:Nat):Grad→ℝ:=
  if (e=1) then ri b z i j else if (e=0) then ![0,0,0] else ![0,
    if (min i j=0 ∧ 2 ≤ max i j) then b.R^2*M z e (max i j) else if (min i j=1 ∧ 2 ≤ max i j) then M z e (max i j) else 0,
    if (min i j=0 ∧ 2 ≤ max i j) then -b.R^2*b.F*MS z e (max i j) else if (min i j=1 ∧ 2 ≤ max i j) then -b.R*MM z e (max i j) else 0]
def low (b:Base) (z:ℝ) (a i j:Nat) (n:Grad):ℝ:=(dg b z i a j n+dg b z j a i n-dg b z a i j n)/2
def dlow (b:Base) (z:ℝ) (e a i j:Nat) (n:Grad):ℝ:=(ddg b z e i a j n+ddg b z e j a i n-ddg b z e a i j n)/2
def connection (b:Base) (z:ℝ) (k i j:Nat) (n:Grad):ℝ:=sum5 (fun a=>bil (inv b z k a) (low b z a i j) n)
def chiH (b:Base) (z:ℝ):ℝ:=sum5 (fun k=>sum5 (fun a=>bil (inv b z k a) (fun n=>dlow b z k a 2 3 n-dlow b z 3 a 2 k n) 2))
def chiI (b:Base) (z:ℝ):ℝ:=sum5 (fun k=>sum5 (fun a=>bil (ig b z k k a) (low b z a 2 3) 2-bil (ig b z 3 k a) (low b z a 2 k) 2))
def chiT (b:Base) (z:ℝ):ℝ:=sum5 (fun k=>sum5 (fun a=>bil (connection b z k 2 3) (connection b z a k a) 2))
def chiQ (b:Base) (z:ℝ):ℝ:= -sum5 (fun k=>sum5 (fun a=>bil (connection b z a 2 k) (connection b z k 3 a) 2))
def ricXY (b:Base) (z:ℝ):=chiH b z+chiI b z+chiT b z+chiQ b z
end AdS5CFT4.Gauge.FluidGravity.EJ

