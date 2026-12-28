import AdS5CFT4.Moduli.D3BlackConnection
import AdS5CFT4.Gauge.BulkSoundEFClock
/-! Actual five-dimensional EF linearized Einstein calculus of the
longitudinal D3 metric, no divisions by the vanishing horizon lapse.
Index order (v,r,z,x,y). Fourier derivative coefficients s,p stand for
-2i w,+2i q; normalized tangential perturbations r²(A,B,C,D,D) in
EF radial gauge. The Schur complement inverse and the true background
Christoffels are inherited from the original regular black solution.
The variation δΓ=g⁻¹(δΓ_low−hΓ) and its derivative are literal
linearizations of the original Levi-Civita formula. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.EF
open Complex Matrix
abbrev Ix:=Fin 5
def S (f:Ix→ℂ):ℂ:=f 0+f 1+f 2+f 3+f 4
def F(r:ℂ):ℂ:=r^2-1/r^2
def Fd(r:ℂ):ℂ:=2*r+2/r^3
def Fdd(r:ℂ):ℂ:=2-6/r^4
def metric(r:ℂ)(i j:Ix):ℂ:=
  if i=0∧j=0 then -F r else if (i=0∧j=1)∨(i=1∧j=0) then 1
  else if i=j∧i≠0∧i≠1 then r^2 else 0
def inverse(r:ℂ)(i j:Ix):ℂ:=
  if (i=0∧j=1)∨(i=1∧j=0) then 1 else if i=1∧j=1 then F r
  else if i=j∧i≠0∧i≠1 then 1/r^2 else 0

def oldIx : Ix→AdS5CFT4.Moduli.Black.Ix:=
  ![.v,.r,.x 0,.x 1,.x 2]

theorem old_metric_match(r:ℝ)(i j:Ix):
    metric r i j=(AdS5CFT4.Moduli.Black.metric 1 r (r^2-1/r^2) (oldIx i) (oldIx j):ℂ):=by
  fin_cases i <;>fin_cases j <;>
    norm_num [oldIx,metric,F,AdS5CFT4.Moduli.Black.metric] <;>push_cast <;>ring

theorem old_inverse_match(r:ℝ)(i j:Ix):
    inverse r i j=(AdS5CFT4.Moduli.Black.inverse 1 r (r^2-1/r^2) (oldIx i) (oldIx j):ℂ):=by
  fin_cases i <;>fin_cases j <;>
    norm_num [oldIx,inverse,F,AdS5CFT4.Moduli.Black.inverse] <;>push_cast <;>ring

theorem true_inverse {r:ℂ}(rn:r≠0)(i j:Ix):
    S (fun k=>inverse r i k*metric r k j)=if i=j then 1 else 0:=by
  fin_cases i <;>fin_cases j <;>norm_num [S,inverse,metric,F,rn] <;>
    field_simp [rn] <;>ring

/-- Sparse actual index raising with the true inverse. -/
def raiseI(r:ℂ)(i:Ix)(V:Ix→ℂ):ℂ:=
  if i=0 then V 1 else if i=1 then V 0+F r*V 1 else V i/r^2

theorem actual_raising(r:ℂ)(i:Ix)(V:Ix→ℂ):
    raiseI r i V=S (fun k=>inverse r i k*V k):=by
  fin_cases i <;>norm_num [raiseI,S,inverse] <;>ring

def raiseDerivative(r:ℂ)(a i:Ix)(V:Ix→ℂ):ℂ:=
  if a≠1 then 0 else if i=0 then 0 else if i=1 then Fd r*V 1 else -2*V i/r^3

def Γ(r:ℂ)(k i j:Ix):ℂ:=
  if k=0∧i=0∧j=0 then Fd r/2 else
  if k=1∧i=0∧j=0 then F r*Fd r/2 else
  if k=1∧((i=0∧j=1)∨(i=1∧j=0)) then -Fd r/2 else
  if k=0∧i=j∧i≠0∧i≠1 then -r else
  if k=1∧i=j∧i≠0∧i≠1 then -F r*r else
  if k≠0∧k≠1∧((i=1∧j=k)∨(i=k∧j=1)) then 1/r else 0

def Γd(r:ℂ)(k i j:Ix):ℂ:=
  if k=0∧i=0∧j=0 then Fdd r/2 else
  if k=1∧i=0∧j=0 then (Fd r*Fd r+F r*Fdd r)/2 else
  if k=1∧((i=0∧j=1)∨(i=1∧j=0)) then -Fdd r/2 else
  if k=0∧i=j∧i≠0∧i≠1 then -1 else
  if k=1∧i=j∧i≠0∧i≠1 then -Fd r*r-F r else
  if k≠0∧k≠1∧((i=1∧j=k)∨(i=k∧j=1)) then -1/r^2 else 0

theorem actual_bg_symbols(r:ℝ)(k i j:Ix):
    Γ r k i j=(AdS5CFT4.Moduli.Black.symbols 1 r (r^2-1/r^2)
      (2*r+2/r^3) (oldIx k) (oldIx i) (oldIx j):ℂ):=by
  fin_cases k <;>fin_cases i <;>fin_cases j <;>
    norm_num [oldIx,Γ,F,Fd,AdS5CFT4.Moduli.Black.symbols] <;>push_cast <;>ring

structure Jet where
  A : ℂ
  B : ℂ
  C : ℂ
  D : ℂ

def component(J:Jet)(i j:Ix):ℂ:=
  if i=0∧j=0 then J.A else if (i=0∧j=2)∨(i=2∧j=0) then J.B
  else if i=2∧j=2 then J.C else if i=j∧(i=3∨i=4) then J.D else 0
def h(r:ℂ)(J:Jet)(i j:Ix):ℂ:=r^2*component J i j
def hr(r:ℂ)(J U:Jet)(i j:Ix):ℂ:=2*r*component J i j+h r U i j
def hrr(r:ℂ)(J U W:Jet)(i j:Ix):ℂ:=2*component J i j+4*r*component U i j+h r W i j

def freq(s p:ℂ)(i:Ix):ℂ:=if i=0 then s else if i=2 then p else 0
def hPart(r s p:ℂ)(J U:Jet)(a i j:Ix):ℂ:=
  if a=1 then hr r J U i j else freq s p a*h r J i j
def hSecond(r s p:ℂ)(J U W:Jet)(a b i j:Ix):ℂ:=
  if a=1∧b=1 then hrr r J U W i j else
  if a=1 then freq s p b*hr r J U i j else
  if b=1 then freq s p a*hr r J U i j else freq s p a*freq s p b*h r J i j

def lowVar(r s p:ℂ)(J U:Jet)(l i j:Ix):ℂ:=
  (hPart r s p J U i l j+hPart r s p J U j l i-hPart r s p J U l i j)/2
def lowVarPart(r s p:ℂ)(J U W:Jet)(a l i j:Ix):ℂ:=
  (hSecond r s p J U W a i l j+hSecond r s p J U W a j l i-hSecond r s p J U W a l i j)/2

def connLow(r s p:ℂ)(J U:Jet)(l i j:Ix):ℂ:=
  lowVar r s p J U l i j-S (fun m=>h r J l m*Γ r m i j)
def connLowPart(r s p:ℂ)(J U W:Jet)(a l i j:Ix):ℂ:=
  lowVarPart r s p J U W a l i j-
    S (fun m=>hPart r s p J U a l m*Γ r m i j+
      h r J l m*(if a=1 then Γd r m i j else 0))
def connVar(r s p:ℂ)(J U:Jet)(k i j:Ix):ℂ:=
  raiseI r k (fun l=>connLow r s p J U l i j)
def connVarPart(r s p:ℂ)(J U W:Jet)(a k i j:Ix):ℂ:=
  raiseDerivative r a k (fun l=>connLow r s p J U l i j)+
    raiseI r k (fun l=>connLowPart r s p J U W a l i j)

def ein(r s p:ℂ)(J U W:Jet)(i j:Ix):ℂ:=
  S (fun k=>connVarPart r s p J U W k k i j-connVarPart r s p J U W j k i k)+
  S (fun k=>S (fun l=>connVar r s p J U k k l*Γ r l i j+
    Γ r k k l*connVar r s p J U l i j-
    connVar r s p J U k j l*Γ r l i k-Γ r k j l*connVar r s p J U l i k))+
  4*h r J i j

#print axioms old_metric_match
#print axioms actual_bg_symbols
#print axioms true_inverse
end AdS5CFT4.Gauge.BulkSound.EF
