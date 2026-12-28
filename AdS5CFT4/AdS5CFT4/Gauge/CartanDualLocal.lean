import AdS5CFT4.Gauge.CartanDualExterior
/-! True local two-group modified field strength of the dual
massless Cartan B₂. H=dB₂−κ A∧F_other and dH=−κ F_A∧F_other.
Original coordinate jets, a genuine gauge shift δB₂=κ χ F_other,
and actual Abelian Bianchi conditions are explicit. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanDual
open CartanChiral (Idx Pnt One Two wedge4 spaceD)

def H(κ:ℝ)(A:One)(F:Two)(DB:Three):Three:=fun i j k=>
  d2 DB i j k-κ*w12 A F i j k

def HJet(κ:ℝ)(A:One)(F:Two)(P:Two)(Q:Three)(S:Four):Four:=fun s i j k=>
  d2Jet S s i j k-κ*w12Jet A F P Q s i j k

theorem actual_modified_bianchi(κ:ℝ)(A:One)(F:Two)(P:Two)(Q:Three)(S:Four)
    (closed:∀i j k,d2 Q i j k=0)(sym:∀i j k l,S i j k l=S j i k l)(i j k l:Idx):
    d3 (HJet κ A F P Q S) i j k l= -κ*wedge4 (d1 P) F i j k l:=by
  have E:d3 (HJet κ A F P Q S) i j k l=
      d3 (d2Jet S) i j k l-κ*d3 (w12Jet A F P Q) i j k l:=by
    unfold d3 HJet;ring
  rw [E,dd_two S sym,d_w12]
  unfold w13
  simp only [closed,mul_zero,sub_zero,zero_add,zero_sub,add_zero]
  ring

def shiftedA(A L:One):One:=fun i=>A i+L i
def shiftedDB(κ chi:ℝ)(DB:Three)(L:One)(F:Two)(Q:Three):Three:=
  fun i j k=>DB i j k+κ*prodJet chi L F Q i j k

theorem actual_H_gauge(κ chi:ℝ)(A L:One)(F:Two)(Q DB:Three)
    (closed:∀i j k,d2 Q i j k=0)(i j k:Idx):
    H κ (shiftedA A L) F (shiftedDB κ chi DB L F Q) i j k=H κ A F DB i j k:=by
  have E:d2 (shiftedDB κ chi DB L F Q) i j k=
      d2 DB i j k+κ*d2 (prodJet chi L F Q) i j k:=by unfold d2 shiftedDB;ring
  unfold H
  rw [E,d_scalarF,closed i j k]
  unfold w12 shiftedA
  ring

theorem actual_F_unchanged(P D:Two)(sym:∀i j,D i j=D j i)(i j:Idx):
    d1 (fun i j=>P i j+D i j) i j=d1 P i j:=by
  unfold d1
  dsimp only
  rw [sym i j];ring

theorem actual_gauge_shift_jet {κ:ℝ}{chi:ℝ→ℝ}{B F:ℝ→Two}{t v:ℝ}{DB DF:Two}
    (Dchi:HasDerivAt chi v t)(JB:∀i j,HasDerivAt (fun s=>B s i j) (DB i j) t)
    (JF:∀i j,HasDerivAt (fun s=>F s i j) (DF i j) t)(i j:Idx):
    HasDerivAt (fun s=>B s i j+κ*chi s*F s i j)
      (DB i j+κ*(v*F t i j+chi t*DF i j)) t:=by
  apply ((JB i j).add (((Dchi.const_mul κ).mul (JF i j)))).congr_deriv
  ring

theorem actual_H_jet {κ:ℝ}{A:ℝ→One}{F:ℝ→Two}{DB:ℝ→Three}{t:ℝ}
    {P:One}{Q:Two}{S:Three}
    (JA:∀i,HasDerivAt (fun q=>A q i) (P i) t)
    (JF:∀i j,HasDerivAt (fun q=>F q i j) (Q i j) t)
    (JB:∀i j k,HasDerivAt (fun q=>DB q i j k) (S i j k) t)(i j k:Idx):
    HasDerivAt (fun q=>H κ (A q) (F q) (DB q) i j k)
      (d2 S i j k-κ*(w12 P (F t) i j k+w12 (A t) Q i j k)) t:=by
  unfold H d2
  exact (((JB i j k).sub (JB j i k)).add (JB k i j)).sub
    ((actual_w12_jet JA JF i j k).const_mul κ)

#print axioms actual_modified_bianchi
#print axioms actual_H_gauge
#print axioms actual_gauge_shift_jet
#print axioms actual_H_jet
end AdS5CFT4.Gauge.CartanDual
