import AdS5CFT4.Gauge.ChaosEFRow
import AdS5CFT4.Gauge.ChaosEFInverseLite
import AdS5CFT4.Gauge.ChaosKruskal
/-! # Five-dimensional nonlinear Einstein surface equation differentiated
The base inverse retains the ε² g_vx² correction. The extra warped inverse
is 1/W(ε), not an invented inverse jet. Thus the rank-loss theorem works
with a derivative of the original curvature of a finite metric family. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos
open AdS4CFT3.Planar.Hor Fast
def fullFibre (A:Sound) (Y:RJ) (e:ℂ):Fibre ℂ:=
  let M:=fibre A Y
  let wi:=(val M.w e)⁻¹
  ⟨val M.w e,wi,fun a=>val (M.dw a) e,fun a=> -(wi*wi)*val (M.dw a) e,fun a b=>val (M.dd a b) e⟩
theorem genuine_inverse {e:ℂ} (A:Sound) (Y:RJ) (ht:1+e*A.t.v≠0) (hu:1+e*A.u.v≠0) (hy:1+e*Y.v≠0) (a b:Ax):
    S5 (fun i=>block (surfaceFrame A e).g (fullFibre A Y e).w a i*
           block (surfaceFrame A e).gi (fullFibre A Y e).inv i b)=if a=b then 1 else 0:=by
  cases a <;>cases b
  case some.some i j=>
    simpa only [S5,block,zero_mul,zero_add,Option.some.injEq,surfaceFrame] using! true_inverse A e ht hu i j
  all_goals simp [S5,S,block,fullFibre,val,fibre,hy]
theorem fibre_inverse_rep (A:Sound) (Y:RJ):Rep (fun e=>(fullFibre A Y e).inv) (fibre A Y).inv:=by
  have h:=Fast.inv (lin ((fibre A Y).w)) (by simp [fibre])
  simpa [fullFibre,fibre,reci] using h
theorem correction_rep (A:Sound) (Y:RJ) (a b:Idx):
    Rep (fun e=>correction (surfaceFrame A e) (fullFibre A Y e) a b) (correction (AdS4CFT3.Planar.Hor.tensor A) (fibre A Y) a b):=by
  have iv:=fibre_inverse_rep A Y
  have dw (i):Rep (fun e=>(fullFibre A Y e).dw i) ((fibre A Y).dw i):=lin _
  have dd (i k):Rep (fun e=>(fullFibre A Y e).dd i k) ((fibre A Y).dd i k):=lin _
  have di (i):Rep (fun e=>(fullFibre A Y e).di i) ((fibre A Y).di i):=Rmul (Fast.neg (Rmul iv iv)) (dw i)
  have g (i):Rep (fun e=>logW (fullFibre A Y e) i) (logW (fibre A Y) i):=Rmul iv (dw i)
  have dg:Rep (fun e=>dlogW (fullFibre A Y e) b a) (dlogW (fibre A Y) b a):=Radd (Rmul (di b) (dw a)) (Rmul iv (dd b a))
  exact Rsub (Radd (Rmul (Rconst (-2)) dg) (RS fun l=>Rmul (g l) (rΓ A l a b))) (Rmul (g a) (g b))
def nonlinearEinstein (A:Sound) (Y:RJ) (e:ℂ):=
  fourRic5 (surfaceFrame A e) (fullFibre A Y e) (some 0) (some 0)+16*(surfaceFrame A e).g 0 0
set_option maxHeartbeats 600000 in
theorem original_horizon_row (A:Sound) (Y:RJ) (p:A.p=4) (b:A.b= -4):
    HasDerivAt (nonlinearEinstein A Y) (2*correctedRow A.s A.q A.h.v A.x.v (A.t.v+A.u.v+Y.v)) 0:=by
  have rep:Rep (nonlinearEinstein A Y) (einstein5 A Y):=by
    unfold nonlinearEinstein einstein5;simp_rw [split_row]
    have gg:=Rmul (Rconst 16) (lin ((AdS4CFT3.Planar.Hor.tensor A).g 0 0))
    exact Radd (Radd (Ric00 A) (correction_rep A Y 0 0)) gg
  exact rep.2.congr_deriv (computed A Y p b)
theorem true_D3_parameters :
    AdS5CFT4.Moduli.Black.lapseD 1 1 1=4 ∧ AdS5CFT4.Moduli.Black.lapseDD 1 1 1= -4:=by norm_num [AdS5CFT4.Moduli.Black.lapseD,AdS5CFT4.Moduli.Black.lapseDD]
#print axioms original_horizon_row
end AdS5CFT4.Gauge.Chaos
