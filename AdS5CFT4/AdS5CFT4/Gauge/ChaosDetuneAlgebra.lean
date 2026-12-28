import AdS5CFT4.Gauge.ChaosDetuneUVJet
/-! # Original radial equations from both desingularized endpoint systems
These calculations are dimension- and background-specific. The abstract
regular-singular inverse is used only for existence, not to replace a
gauge-invariant Einstein row. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Detune.Code
open Complex Rad
open AdS5CFT4.Gauge.BulkSound (f)
open Rad.R (eval Safe)
def mixK (p:Param):=p.2^2/2
def mixV (p:Param):=p.1^2/(2*(1-lam p.1 p.2))
def hY (p:Param) (P Q:ℂ):=P+mixV p*Q
def hZ (p:Param) (P Q:ℂ):=mixK p*(hY p P Q)+Q
theorem horizon_raw (p:Param) {x u:ℂ} (coord:u=1-x/2) (j:1+u≠0) (P Q y z:ℂ)
  (L:x*y=eval p u hor.aa*P+eval p u hor.ab*Q)
  (Rr:x*z=eval p u hor.ba*P+eval p u hor.bb*Q):
  f u*(-2*hY p y z)=A p.1 p.2 u*hY p P Q+B p.1 u*hZ p P Q ∧
  f u*(-2*hZ p y z)=C p.1 p.2 u*hY p P Q+D p.1 p.2 u*hZ p P Q:=by
  obtain ⟨a0,bz,c0,d0⟩:=core_vals p u;obtain ⟨K,V⟩:=basis_values p u
  have H:f u=x*(1+u)/2:=by rw [coord];unfold f;ring
  change eval p u k=mixK p at K;change eval p u v=mixV p at V
  simp only [hor,Rad.R.eval_add,Rad.R.eval_sub,Rad.R.eval_mul,Rad.R.eval_div,Rad.R.eval_neg,Rad.R.eval_nat,eval,K,V,a0,bz,c0,d0] at L Rr
  field_simp [j] at L Rr
  rw [H];unfold hZ hY;constructor
  · linear_combination -L-(mixV p)*Rr
  · linear_combination -(mixK p)*L-(1+mixK p*mixV p)*Rr
theorem uv_vals (p:Param) (u:ℂ):
    eval p u uvA=A p.1 p.2 u/f u ∧ eval p u uvB=B p.1 u/f u ∧
    eval p u uvC=C p.1 p.2 u/f u ∧ eval p u uvD=((2-lam p.1 p.2)*u-G p.1 u*S p.1 p.2 u)/f u:=by
  obtain ⟨A,B,C,D⟩:=core_vals p u
  refine ⟨?_,?_,?_,?_⟩ <;>simp only [uvA,uvB,uvC,uvD,black,g,l,sh,s,t,half,R.eval_add,R.eval_sub,R.eval_mul,R.eval_div,R.eval_neg,R.eval_nat,eval,A,B,C,f,G,S,sig,tau,lam] <;>ring
def PY (p:Param) (u log:ℂ):=py (eval p 0 uvA) (eval p 0 logY) u log
def PZ (p:Param) (u log:ℂ):=pz (eval p 0 uvC) (eval p 0 logZ) u log
def PYd (p:Param) (u log:ℂ):=pyd (eval p 0 uvA) (eval p 0 logY) u log
def PZd (p:Param) (u log:ℂ):=pzd (eval p 0 uvC) (eval p 0 logZ) u log
def UY (p:Param) (src u log P Q:ℂ):=src*PY p u log+u^2*(Q+eval p 0 uvB*P/2)
def UZ (p:Param) (src u log P:ℂ):=src*PZ p u log+u*P
theorem uv_raw (p:Param) {u:ℂ} (h:Standard p u) (fn:1-u*u≠0) (U:u≠0)
    (src log P Q y z:ℂ)
    (lft:y=eval p u uv.aa*P+eval p u uv.ab*Q+src*(eval p u fZ+eval p u fZL*(u*log)))
    (rgt:u*z= -2*Q+u*(eval p u uv.ba*P+eval p u uv.bb*Q)+
       src*(eval p u fY+eval p u fYL*(u*log))-src*(eval p 0 uvB/2)*u*(eval p u fZ+eval p u fZL*(u*log))):
    let V:=eval p 0 uvB
    f u*(src*PYd p u log+2*u*(Q+V*P/2)+u^2*(z+V*y/2))=A p.1 p.2 u*UY p src u log P Q+B p.1 u*UZ p src u log P ∧
    f u*(src*PZd p u log+P+u*y)=C p.1 p.2 u*UY p src u log P Q+D p.1 p.2 u*UZ p src u log P:=by
  obtain ⟨A0,B0,C0,D0⟩:=uv_vals p u
  have K:=forced_rows p u log h fn
  simp only [uvA0,uvC0,uvD0,logY,logZ,b0,R.eval_mul,R.atU_val] at K
  have hBB:=R.dd_val uvB p u 0 (uv_base_safe p u h fn).2.1 (uv_base_safe p 0 ⟨h.1,by norm_num⟩ (by norm_num)).2.1
  simp only [sub_zero] at hBB
  dsimp only
  simp only [uv,b0,half,R.eval_add,R.eval_sub,R.eval_mul,R.atU_val,eval] at lft rgt
  have hr: f u≠0:=by unfold f;rw [sq];exact fn
  have Hd:D p.1 p.2 u=f u*(1/u+eval p u uvD):=by rw [D0,D];field_simp [U,hr];unfold f;ring
  have An:A p.1 p.2 u=f u*eval p u uvA:=by rw [A0];field_simp [hr]
  have Bn:B p.1 u=f u*eval p u uvB:=by rw [B0];field_simp [hr]
  have Cn:C p.1 p.2 u=f u*eval p u uvC:=by rw [C0];field_simp [hr]
  rw [An,Bn,Cn,Hd];unfold UY UZ PY PZ PYd PZd logY logZ; simp only [R.eval_mul,b0,uvC0,uvD0,R.atU_val]
  simp only [half,eval] at K ⊢
  constructor
  · linear_combination f u*(u*rgt+u^2*eval p 0 uvB/2*lft-P*u*hBB-src*K.1)
  · linear_combination (norm:= (field_simp [U] <;>ring)) f u*(u*lft-src/u*K.2)
#print axioms horizon_raw
#print axioms uv_raw
end AdS5CFT4.Gauge.Chaos.Detune.Code
