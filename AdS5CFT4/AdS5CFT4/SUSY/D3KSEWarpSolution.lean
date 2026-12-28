import AdS5CFT4.SUSY.D3KSEWarpVariation
import AdS5CFT4.SUSY.D3KSEGateCount
/-! Genuine regular-source-free D3 Killing spinor for arbitrary
positive differentiable H, A=log(H)/4. The full previous
Einstein/flux solution ensures physical H; this layer proves
actual local original gravitino equations on its sixteen
projected real seed parameters. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.WarpD3
open Matrix BigOperators Dyon Real
open AdS5CFT4.Moduli AdS5CFT4.Moduli.Warp
open AdS5CFT4.SUSY.D3WarpKSE
open Ix
def epsWarp(A:D3Transverse→ℝ)(y:D3Transverse)(v:V32):V32:=exp (-A y/2) • v
lemma warp_gate(A:D3Transverse→ℝ)(y:D3Transverse)(v:V32)(G:gate*ᵥ v= -v):
 gate*ᵥ epsWarp A y v= -(epsWarp A y v):=by rw [epsWarp,Matrix.mulVec_smul,G,smul_neg]
lemma warp_chiral(A:D3Transverse→ℝ)(y:D3Transverse)(v:V32)(C:chirality*ᵥ v=v):
 chirality*ᵥ epsWarp A y v=epsWarp A y v:=by rw [epsWarp,Matrix.mulVec_smul,C]
lemma warp_scale_pos(A:D3Transverse→ℝ)(y:D3Transverse):0<exp (-A y/2):=exp_pos _
lemma warp_nonzero(A:D3Transverse→ℝ)(y:D3Transverse)(v:V32)(hv:v≠0):
 epsWarp A y v≠0:=smul_ne_zero (exp_pos _).ne' hv
lemma scale_deriv{A:D3Transverse→ℝ}{y:D3Transverse}{d:Fin 6→ℝ}
 (H:∀a,HasDerivAt (fun s:ℝ=>A (y+s•transverseAxis a)) (d a) 0)(a:Fin 6):
 HasDerivAt (fun s:ℝ=>exp (-A (y+s•transverseAxis a)/2))
 ((-d a/2)*exp (-A y/2)) 0:=by
 have E:=((H a).neg.div_const 2).exp
 convert E using 1 <;>simp <;>ring
theorem eps_deriv{A:D3Transverse→ℝ}{y:D3Transverse}{d:Fin 6→ℝ}
 (H:∀a,HasDerivAt (fun s:ℝ=>A (y+s•transverseAxis a)) (d a) 0)(a:Fin 6)(v:V32)(q:S32):
 HasDerivAt (fun s:ℝ=>epsWarp A (y+s•transverseAxis a) v q)
 (((-d a/2)*exp (-A y/2):ℝ) • v q) 0:=by
 simp_rw [epsWarp,Pi.smul_apply]
 exact (scale_deriv H a).smul_const _
def framePartial(A:D3Transverse→ℝ)(y:D3Transverse)(a:Fin 6)(v:V32):V32:=
 fun q=>exp (-A y) • deriv (fun s:ℝ=>epsWarp A (y+s•transverseAxis a) v q) 0
lemma partial_read{A:D3Transverse→ℝ}{y:D3Transverse}{d:Fin 6→ℝ}
 (H:∀a,HasDerivAt (fun s:ℝ=>A (y+s•transverseAxis a)) (d a) 0)(a:Fin 6)(v:V32):
 framePartial A y a v=(-(hgrad (A y) d a/2):ℝ) • epsWarp A y v:=by
 ext q
 unfold framePartial
 rw [(eps_deriv H a v q).deriv,epsWarp,Pi.smul_apply,Pi.smul_apply,smul_smul,smul_smul]
 unfold hgrad
 congr 1
 ring
def frameGamma:Ix→M32|p i=>P i|t a=>N a
def actualRR(A:ℝ)(d:Fin 6→ℝ)(k:Ix):M32:=rrTerm (hgrad A d) (frameGamma k)
def worldEquation(A:D3Transverse→ℝ)(y:D3Transverse)(d:Fin 6→ℝ)(i:Fin 4)(v:V32):V32:=
 (actualSpin A y (p i)+actualRR (A y) d (p i))*ᵥ epsWarp A y v
def transEquation(A:D3Transverse→ℝ)(y:D3Transverse)(d:Fin 6→ℝ)(a:Fin 6)(v:V32):V32:=
 framePartial A y a v+(actualSpin A y (t a)+actualRR (A y) d (t a))*ᵥ epsWarp A y v
theorem actual_world_KSE{A:D3Transverse→ℝ}{y:D3Transverse}{d:Fin 6→ℝ}
 (H:∀a,HasDerivAt (fun s:ℝ=>A (y+s•transverseAxis a)) (d a) 0)
 (v:V32)(C:chirality*ᵥ v=v)(G:gate*ᵥ v= -v)(i:Fin 4):
 worldEquation A y d i v=0:=by
 unfold worldEquation actualRR frameGamma
 rw [actual_spin_read H]
 exact world_gate_cancel _ _ _ _ (warp_chiral _ _ _ C) (warp_gate _ _ _ G)
theorem actual_trans_KSE{A:D3Transverse→ℝ}{y:D3Transverse}{d:Fin 6→ℝ}
 (H:∀a,HasDerivAt (fun s:ℝ=>A (y+s•transverseAxis a)) (d a) 0)
 (v:V32)(C:chirality*ᵥ v=v)(G:gate*ᵥ v= -v)(a:Fin 6):
 transEquation A y d a v=0:=by
 unfold transEquation actualRR frameGamma
 rw [partial_read H,actual_spin_read H,transverse_gate_reduce _ _ _ _ (warp_chiral _ _ _ C) (warp_gate _ _ _ G),neg_smul,neg_add_cancel]
theorem seed_chiral(v:V16):chirality*ᵥ left v=left v:=by
 ext p
 cases p <;>simp [chirality,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,left]
theorem actual_multicenter{K:ℕ}(b:ℝ)(centers:Fin K→D3Transverse)(charges:Fin K→ℝ)(y:D3Transverse)
 (reg:∀a,y≠centers a)(pos:0<multiWarp b centers charges y)(v:V16)(G:v∈selected):
 let A:=Multi.warpA b centers charges
 let d:=Multi.warpD b centers charges y
 (∀i:Fin 4,worldEquation A y d i (left v)=0) ∧
 (∀a:Fin 6,transEquation A y d a (left v)=0):=by
 dsimp
 have H:=Multi.log_jet b centers charges y reg pos
 exact ⟨fun i=>actual_world_KSE H _ (seed_chiral v) ((selected_gate v).mp G) i,
         fun a=>actual_trans_KSE H _ (seed_chiral v) ((selected_gate v).mp G) a⟩
theorem warp_amplitude_eq{H:ℝ}(hp:0<H):
 exp (-(log H/4)/2)=H^(-1/8:ℝ):=by
 rw [Real.rpow_def_of_pos hp]
 congr 1
 ring
#print axioms eps_deriv
#print axioms actual_world_KSE
#print axioms actual_trans_KSE
#print axioms actual_multicenter
#print axioms warp_amplitude_eq
end AdS5CFT4.SUSY.IIBSpin.WarpD3
