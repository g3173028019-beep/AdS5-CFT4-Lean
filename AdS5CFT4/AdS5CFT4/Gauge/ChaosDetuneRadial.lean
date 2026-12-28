import AdS5CFT4.Gauge.ChaosDetunedSystem
import AdS5CFT4.Gauge.ChaosRadialRational
/-! # Honest rational matrix on the two half intervals
Separate the ordinary UV source exponent from the normalizable exponent
and the regular ingoing horizon eigenvector from the singular one.
The residues are derived from the Einstein master, not fitted. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Detune.Code
open Complex Set Filter Rad
open Rad.R (e r u eval Safe)
abbrev half:R:=R.k (1/2)
def l:R:=e*r
def t:R:= -(1-l)*(1-l)/(2+e)
def s:R:=(r*(2-l)-t)*half
def sh:R:=s*u+t/(1+u)
def black:R:=1-u*u
def g:R:=e-black
def a:R:=g*sh-l*u
def b:R:=g*g
def c:R:= -(sh*sh)
def d:R:=(1+(1-l)*u*u)/u-g*sh
def k:R:=r*r*half
def v:R:=e*e*half/(1-l)
structure Four (T:Type*) where
  aa:T
  ab:T
  ba:T
  bb:T
def hor:Four R:=
  let hA:= -a/(1+u);let hB:= -b/(1+u);let hC:= -c/(1+u);let hD:= -d/(1+u)
  let j1:=hA+k*hB;let j2:=hC+k*hD
  let z1:=j2-k*j1;let z2:=hD-k*hB+v*z1
  ⟨j1-v*z1,hB+v*j1-v*z2,z1,z2⟩
def Divs (p:Param):Prop:=2+p.1≠0 ∧ 1-p.1*p.2≠0
def Standard (p:Param) (U:ℂ):Prop:=2+p.1≠0 ∧ 1+U≠0
theorem core_safe (p:Param) (U:ℂ) (h:Standard p U):
   Safe p U a ∧ Safe p U b ∧ Safe p U c ∧ Safe p U sh:=by
  simp [a,b,c,sh,s,t,g,black,l,half,R.eval_sub,R.eval_div,R.safe_sub,R.safe_div,Safe,eval,h.1,h.2]
theorem core_vals (p:Param) (U:ℂ):eval p U a=A p.1 p.2 U ∧ eval p U b=B p.1 U ∧
  eval p U c=C p.1 p.2 U ∧ eval p U d=D p.1 p.2 U:=by
  simp only [a,b,c,d,g,black,sh,s,t,l,half,eval,R.eval_add,R.eval_mul,R.eval_neg,R.eval_nat,R.eval_sub,R.eval_div,R.safe_sub,R.safe_div,A,B,C,D,G,AdS5CFT4.Gauge.BulkSound.f,S,sig,tau,lam]
  norm_num [div_eq_mul_inv] <;>repeat' constructor <;>ring <;> simp
theorem basis_values (p:Param) (U:ℂ):
    eval p U k=p.2^2/2 ∧ eval p U v=p.1^2/(2*(1-lam p.1 p.2)):=by
  simp only [k,v,half,eval,R.eval_add,R.eval_mul,R.eval_nat,R.eval_sub,R.eval_div,R.safe_sub,R.safe_div,l,lam]
  simp [div_eq_mul_inv,mul_inv_rev];ring <;>simp
theorem hor_safe (p:Param) (U:ℂ) (P:Divs p) (j:1+U≠0) (z:U≠0):
    Safe p U hor.aa ∧ Safe p U hor.ab ∧ Safe p U hor.ba ∧ Safe p U hor.bb:=by
  obtain ⟨a0,b0,c0,s0⟩:=core_safe p U ⟨P.1,j⟩
  have dg:Safe p U d:=by simp [d,g,black,Safe,eval,l,R.eval_sub,R.eval_div,R.safe_sub,R.safe_div,z,s0]
  have z0:Safe p U k:=by simp [k,half,Safe]
  have z1:Safe p U v:=by simp [v,l,half,Safe,eval,R.eval_sub,R.eval_div,R.safe_sub,R.safe_div,P.2]
  simp [hor,Safe,eval,a0,b0,c0,dg,z0,z1,j,R.eval_sub,R.eval_div,R.safe_sub,R.safe_div]
/-- Residue after D=Z−r²Y/2 and P=Y−e²D/[2(1−er)]. -/
theorem tip_matrix (p:Param) (P:Divs p):eval p 1 hor.aa=0 ∧ eval p 1 hor.ab=0 ∧
    eval p 1 hor.ba=0 ∧ eval p 1 hor.bb=lam p.1 p.2-1:=by
  obtain ⟨A',B',C',D'⟩:=core_vals p 1;obtain ⟨a1,b1,c1,d1⟩:=horizon_matrix p.1 p.2
  obtain ⟨K,U⟩:=basis_values p 1
  have h:1-lam p.1 p.2≠0:=P.2
  simp only [hor,R.eval_neg,R.eval_mul,R.eval_add,R.eval_nat,R.eval_sub,R.eval_div,R.safe_sub,R.safe_div,eval,K,U,A',B',C',D',a1,b1,c1,d1]
  norm_num;unfold lam at *;repeat' constructor <;>field_simp [h] <;>ring <;>simp
def uvA:R:=a/black
def uvB:R:=b/black
def uvC:R:=c/black
def uvD:R:=((2-l)*u-g*sh)/black
def b0:R:=R.atU 0 uvB
def uv:Four R:=
  let U:=uvC*u*b0*half+uvD;let V:=uvC*u
  ⟨U,V,R.dd 0 uvB+uvA*b0*half-b0*U*half,uvA-b0*V*half⟩
theorem uv_base_safe (p:Param) (U:ℂ) (h:Standard p U) (f:1-U*U≠0):
    Safe p U uvA ∧ Safe p U uvB ∧ Safe p U uvC ∧ Safe p U uvD:=by
  obtain ⟨a0,bz,c0,s0⟩:=core_safe p U h
  simp [uvA,uvB,uvC,uvD,g,black,l,Safe,eval,R.eval_sub,R.eval_div,R.safe_sub,R.safe_div,a0,bz,c0,s0,f]
theorem uv_safe (p:Param) (U:ℂ) (h:Standard p U) (f:1-U*U≠0):
    Safe p U uv.aa ∧ Safe p U uv.ab ∧ Safe p U uv.ba ∧ Safe p U uv.bb:=by
  have h0:=uv_base_safe p 0 ⟨h.1,by norm_num⟩ (by norm_num)
  obtain ⟨a0,bz,c0,d0⟩:=uv_base_safe p U h f
  have k:Safe p U b0:=(R.atU_safe ..).mpr h0.2.1
  have j:=R.dd_safe uvB p U 0 bz h0.2.1
  simp [uv,half,k,j,a0,bz,c0,d0,Safe,R.eval_sub,R.safe_sub]
#print axioms tip_matrix
end AdS5CFT4.Gauge.Chaos.Detune.Code
