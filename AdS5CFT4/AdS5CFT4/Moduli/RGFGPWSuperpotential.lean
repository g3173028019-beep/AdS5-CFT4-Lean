import AdS5CFT4.Moduli.RGGPPZPotential
/-! Freedman–Gubser–Pilch–Warner, hep-th/9904017 eq. 5.6:
W=[(ρ⁶−2)cosh(2χ)−(3ρ⁶+2)]/(4ρ²).
Canonical fields x=√24 logρ, y=2χ and U=(4/L)W give the
canonical Einstein-scalar potential. We independently compute
the two stationary vacua, not assume a central-charge ratio
or the existence of the connecting regular heteroclinic. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.FGPW
open Real
def R(x:ℝ):ℝ:=exp (x/sqrt 6)
def U(L x y:ℝ):ℝ:=(R x^2*(cosh y-3)-2*(cosh y+1)/R x)/L
def Ux(L x y:ℝ):ℝ:=2/(L*sqrt 6)*(R x^2*(cosh y-3)+(cosh y+1)/R x)
def Uy(L x y:ℝ):ℝ:=(R x^2-2/R x)*sinh y/L
def V(L x y:ℝ):ℝ:=(Ux L x y^2+Uy L x y^2)/2-U L x y^2/3
theorem Rpos(x:ℝ):0<R x:=exp_pos _
theorem R_jet(x:ℝ):HasDerivAt R (R x/sqrt 6) x:=by
  apply (((hasDerivAt_id x).div_const (sqrt 6)).exp).congr_deriv
  unfold R;simp [div_eq_mul_inv,mul_comm]
theorem actual_Ux {L:ℝ}(lp:0<L)(x y:ℝ):
    HasDerivAt (fun t=>U L t y) (Ux L x y) x:=by
  have s:0<sqrt (6:ℝ):=by positivity
  apply (((((R_jet x).pow 2).mul_const (cosh y-3)).sub
    ((hasDerivAt_const x (2*(cosh y+1))).div (R_jet x) (Rpos x).ne')).div_const L).congr_deriv
  unfold Ux;field_simp [lp.ne',s.ne',(Rpos x).ne'] <;>ring
theorem actual_Uy {L:ℝ}(lp:0<L)(x y:ℝ):
    HasDerivAt (U L x) (Uy L x y) y:=by
  apply (((((hasDerivAt_cosh y).sub_const 3).const_mul (R x^2)).sub
    (((hasDerivAt_cosh y).add_const 1).const_mul 2 |>.div_const (R x))).div_const L).congr_deriv
  unfold Uy;ring
theorem critical_V {L x y:ℝ}(lp:0<L)(xz:Ux L x y=0)(yz:Uy L x y=0):
    HasDerivAt (fun t=>V L t y) 0 x ∧ HasDerivAt (V L x) 0 y:=by
  have xx:DifferentiableAt ℝ (fun t=>Ux L t y) x:=by unfold Ux R;fun_prop (disch:=positivity)
  have yx:DifferentiableAt ℝ (fun t=>Uy L t y) x:=by unfold Uy R;fun_prop (disch:=positivity)
  have xy:DifferentiableAt ℝ (Ux L x) y:=by unfold Ux;fun_prop
  have yy:DifferentiableAt ℝ (Uy L x) y:=by unfold Uy;fun_prop
  constructor
  · apply ((((xx.hasDerivAt.pow 2).add (yx.hasDerivAt.pow 2)).div_const 2).sub (((actual_Ux lp x y).pow 2).div_const 3)).congr_deriv
    simp [xz,yz]
  · apply ((((xy.hasDerivAt.pow 2).add (yy.hasDerivAt.pow 2)).div_const 2).sub (((actual_Uy lp x y).pow 2).div_const 3)).congr_deriv
    simp [xz,yz]
theorem UV {L:ℝ}(lp:0<L):
    U L 0 0= -6/L ∧ Ux L 0 0=0 ∧ Uy L 0 0=0:=by norm_num [U,Ux,Uy,R] <;>ring
def xIR:ℝ:=sqrt 6/3*log 2
def yIR:ℝ:=log 3
theorem RIR_cube:(R xIR)^3=2:=by
  have s:0<sqrt (6:ℝ):=by positivity
  have e:xIR/sqrt 6=log 2/3:=by unfold xIR;field_simp [s.ne']
  unfold R;rw [e]
  calc exp (log 2/3)^3=exp ((log 2/3)+(log 2/3)+(log 2/3)):=by rw [exp_add,exp_add];ring
    _=2:=by rw [show log (2:ℝ)/3+log 2/3+log 2/3=log 2 by ring,exp_log (by norm_num)]
theorem coshIR:cosh yIR=5/3:=by unfold yIR;rw [cosh_eq,exp_neg,exp_log (by norm_num)];norm_num
theorem sinhIR:sinh yIR=4/3:=by unfold yIR;rw [sinh_eq,exp_neg,exp_log (by norm_num)];norm_num
theorem IR {L:ℝ}(lp:0<L):
    U L xIR yIR= -8/(L*R xIR) ∧ Ux L xIR yIR=0 ∧ Uy L xIR yIR=0:=by
  have r:=RIR_cube
  have pos:=Rpos xIR
  unfold U Ux Uy
  rw [coshIR,sinhIR]
  have e:R xIR^2=2/R xIR:=by field_simp [pos.ne'];exact r
  rw [e]
  constructor
  · ring
  · constructor <;>ring
/-- Both stationary field configurations are actual Einstein
AdS vacua of this scalar sector. -/
theorem stationary_vacuum {L x y:ℝ}(lp:0<L)(xz:Ux L x y=0)(yz:Uy L x y=0)(u:ℝ):
    let d:= -U L x y/6
    satisfies (fun t=>d*t) u (V L x y) (fun _:Fin 2=>0) ∧
    (HasDerivAt (fun t=>V L t y) 0 x ∧ HasDerivAt (V L x) 0 y):=by
  dsimp only
  let d:= -U L x y/6
  have h:∀t:ℝ,HasDerivAt (fun t=>d*t) ((fun _:ℝ=>d) t) t:=by
    intro t;simpa using (hasDerivAt_id t).const_mul d
  have hh:∀ᶠ t in nhds u,HasDerivAt (fun t=>d*t) ((fun _:ℝ=>d) t) t:=Filter.Eventually.of_forall h
  have e:HasDerivAt (fun _:ℝ=>d) 0 u:=hasDerivAt_const _ _
  constructor
  · change satisfies (fun t=>d*t) u (V L x y) (fun _:Fin 2=>0)
    apply (true_reduced_equations _ hh (h u) e).mpr
    simp [kinetic,V,xz,yz,d];ring
  · exact critical_V lp xz yz
def LIR(L:ℝ):ℝ:=3*L*R xIR/4
theorem radii {L:ℝ}(lp:0<L):
    -U L 0 0/6=1/L ∧ -U L xIR yIR/6=1/LIR L:=by
  rw [(UV lp).1,(IR lp).1];unfold LIR;constructor <;>ring
theorem central_ratio {L:ℝ}(lp:0<L):
    (LIR L)^3=27/32*L^3:=by
  unfold LIR
  calc _=(27/64)*L^3*(R xIR)^3:=by ring
    _=_:=by rw [RIR_cube];ring
theorem bulk_anomaly_match {L:ℝ}(lp:0<L)(G:ℝ):
    cfun G (-U L xIR yIR/6)=27/32*cfun G (-U L 0 0/6):=by
  rw [(radii lp).1,(radii lp).2,fixed_point_c lp,fixed_point_c (show 0<LIR L by unfold LIR;positivity [Rpos xIR])]
  rw [central_ratio lp];ring
#print axioms actual_Ux
#print axioms actual_Uy
#print axioms stationary_vacuum
#print axioms bulk_anomaly_match
end AdS5CFT4.Moduli.RGWall.FGPW
