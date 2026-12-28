import AdS5CFT4.Gauge.ChaosDetuneRadial
/-! # UV logarithmic source for detuned frequency and momentum
Resolved first-order coordinates must respect both UV indicial powers.
The true resonant coefficient is −A(0)²/2; the subtraction at u=0 is
kept fixed in a common convention even as the pole/zero location moves.
The leftover drives contain at most u log u and are genuinely continuous. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Detune.Code
open Complex Real Set Filter Rad
open Rad.R (eval Safe)
def uvA0:=R.atU 0 uvA
def uvC0:=R.atU 0 uvC
def uvD0:=R.atU 0 uvD
def logY:=b0*uvC0*half
def logZ:=uvD0*uvC0
def fY:=R.dd 0 uvA+uvA*uvA0-logY
def fYL:=uvA*logY+uvC0*R.dd 0 uvB+uvB*logZ
def fZ:=R.dd 0 uvC+uvC*uvA0-logZ
def fZL:=uvC*logY+uvC0*R.dd 0 uvD+uvD*logZ
theorem forcing_safe (p:Param) (U:ℂ) (h:Standard p U) (fn:1-U*U≠0):
    Safe p U fY ∧ Safe p U fYL ∧ Safe p U fZ ∧ Safe p U fZL:=by
  obtain ⟨A,B,C,D⟩:=uv_base_safe p U h fn
  obtain ⟨A0,B0,C0,D0⟩:=uv_base_safe p 0 ⟨h.1,by norm_num⟩ (by norm_num)
  have dA:=R.dd_safe uvA p U 0 A A0;have dB:=R.dd_safe uvB p U 0 B B0
  have dC:=R.dd_safe uvC p U 0 C C0;have dD:=R.dd_safe uvD p U 0 D D0
  simp [fY,fYL,fZ,fZL,uvA0,uvC0,uvD0,b0,logZ,logY,half,R.eval_sub,R.safe_sub,R.Safe,R.atU_safe,
    A,B,C,D,A0,B0,C0,D0,dA,dB,dC,dD]
def py (a L u l:ℂ):=1+a*u+L*u^2*l
def pyd (a L u l:ℂ):=a+L*(2*u*l+u)
def pz (m t u l:ℂ):=m*u*l+t*u^2*l
def pzd (m t u l:ℂ):=m*(l+1)+t*(2*u*l+u)
theorem forced_rows (p:Param) (U log:ℂ) (h:Standard p U) (fn:1-U*U≠0):
  let V:=eval p U
  let y:=py (V uvA0) (V logY) U log;let z:=pz (V uvC0) (V logZ) U log
  V uvA*y+V uvB*z-pyd (V uvA0) (V logY) U log=U*(V fY+V fYL*(U*log)) ∧
  U*(V uvC*y+V uvD*z)-U*pzd (V uvC0) (V logZ) U log+z=U^2*(V fZ+V fZL*(U*log)):=by
  obtain ⟨A,B,C,D⟩:=uv_base_safe p U h fn
  obtain ⟨A0,B0,C0,D0⟩:=uv_base_safe p 0 ⟨h.1,by norm_num⟩ (by norm_num)
  have dA:=R.dd_val uvA p U 0 A A0;have dB:=R.dd_val uvB p U 0 B B0
  have dC:=R.dd_val uvC p U 0 C C0;have dD:=R.dd_val uvD p U 0 D D0
  simp only [sub_zero] at dA dB dC dD
  dsimp only
  simp only [fY,fYL,fZ,fZL,uvA0,uvC0,uvD0,b0,logZ,logY,half,R.eval_sub,R.safe_sub,R.eval_add,R.eval_mul,R.eval_neg,R.atU_val,eval,py,pyd,pz,pzd]
  constructor
  · linear_combination dA+(U*log*eval p 0 uvC)*dB
  · linear_combination U*dC+(U^2*log*eval p 0 uvC)*dD
theorem logarithm_from_matrix (p:Param):
    eval p 0 logY = -(eval p 0 uvA)^2/2 ∧ eval p 0 b0=(p.1-1)^2:=by
  simp only [logY,b0,uvA0,uvC0,uvA,uvB,uvC,a,b,c,g,black,sh,s,t,l,half,R.eval_sub,R.eval_div,R.safe_sub,R.safe_div,eval,R.atU_val,R.eval_add,R.eval_mul,R.eval_neg,R.eval_nat]
  norm_num;constructor <;>ring
#print axioms forced_rows
end AdS5CFT4.Gauge.Chaos.Detune.Code
