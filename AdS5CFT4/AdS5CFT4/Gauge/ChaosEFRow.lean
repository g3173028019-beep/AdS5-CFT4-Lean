import AdS5CFT4.Gauge.ChaosWarpedRicci
import AdS4CFT3.HorizonEinstein
/-! # The actual 5D constraint degeneracy, separate from a boundary pole
The extra y direction is first warped into the real 5D Ricci tensor.
Only the four-coordinate contraction results of HorizonEinstein are
reused. Its four-dimensional Einstein/Maxwell equation is not used. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos
open AdS4CFT3.Planar.Hor
def Ybg:RJ:=⟨1,2,2⟩
def fibre (A:Sound) (Y:RJ):Fibre D:=
  let w:=j 1 Y.v;let inv:=j 1 (-Y.v)
  let dw:=fun a=>j (dR Ybg a) (dW A Y a)
  ⟨w,inv,dw,fun a=> -(inv*inv)*dw a,fun a b=>j (ddR Ybg a b) (ddW A Y a b)⟩
def correctedRow (s q a x tr:ℂ):=(3*s-q^2)*a+(s-2)*(2*q*x-s*tr)
def correction {K:Type*} [CommRing K] (F:Frame K) (W:Fibre K) (a b:Idx) :=
  -2*dlogW W b a+S (fun l=>logW W l*gamma F l a b)-logW W a*logW W b
theorem split_row {K:Type*} [CommRing K] (F:Frame K) (W:Fibre K) (a b:Idx):
  fourRic5 F W (some a) (some b)=fourRic F a b+correction F W a b:=by rw [fifth_dimension,correction];ring
set_option maxHeartbeats 1600000 in
theorem extra (A:Sound) (Y:RJ):(correction (tensor A) (fibre A Y) 0 0).snd =
    (-2*A.s^2+A.p*A.s)*Y.v+2*(A.s-A.p)*A.h.v:=by
  have two:(2:D).fst=2:=rfl
  norm_num [two,correction,dlogW,logW,fibre,Ybg,S,gamma,lo,tensor,back,amp,iback,iamp,dR,dW,ddR,ddW,wave,zeroJ,jmul] <;>ring
def einstein5 (A:Sound) (Y:RJ):=fourRic5 (tensor A) (fibre A Y) (some 0) (some 0)+j 16 0*(tensor A).g 0 0
theorem computed (A:Sound) (Y:RJ) (p:A.p=4) (b:A.b= -4):
  (einstein5 A Y).snd=2*correctedRow A.s A.q A.h.v A.x.v (A.t.v+A.u.v+Y.v):=by
  simp only [einstein5,split_row,TrivSqZeroExt.snd_add,extra,fourRic,div_calc,prod_calc,jmul,jfst,jsnd,zero_mul,add_zero]
  change _+16*A.h.v=_
  rw [p,b];unfold correctedRow;ring
theorem rank_loss {s q:ℂ} (sn:s≠0):
   (∀a x tr,correctedRow s q a x tr=0) ↔ s=2 ∧ q^2=6:=by
  constructor
  · intro all
    have d:=all 0 0 1
    have e:(s-2)*s=0:=by dsimp [correctedRow] at d;linear_combination -d
    have s2: s=2:=sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right sn)
    refine ⟨s2,?_⟩;have h:=all 1 0 0;rw [s2] at h;unfold correctedRow at h;linear_combination -h
  · rintro ⟨rfl,h⟩ a x tr;norm_num [correctedRow,h]
/-- Tangent constraints at the lost row; distinguishes the rank loss
from a mere small denominator introduced by a master variable. -/
theorem tangent_row {q:ℂ} (star:q^2=6) (ds dq a x tr:ℂ):
    HasDerivAt (fun t:ℂ=>correctedRow (2+t*ds) (q+t*dq) a x tr)
      ((3*ds-2*q*dq)*a+ds*(2*q*x-2*tr)) 0:=by
  have I:=hasDerivAt_id' (0:ℂ)
  have S0:=(I.mul_const ds).const_add 2;have Q0:=(I.mul_const dq).const_add q
  have D:=((((S0.const_mul 3).sub (Q0.pow 2)).mul_const a).add ((S0.sub_const 2).mul (((Q0.const_mul 2).mul_const x).sub (S0.mul_const tr))))
  apply D.congr_deriv;simp <;>ring
#print axioms computed
#print axioms rank_loss
end AdS5CFT4.Gauge.Chaos
