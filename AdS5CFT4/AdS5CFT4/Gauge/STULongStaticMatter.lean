import AdS5CFT4.Gauge.STULongStaticJets
/-! Actual stress source components in the static radial chart.
The axions carry spatial charge slopes Θ_i=q_i z, not homogeneous
background scalar velocities. Keep all longitudinal source terms. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset
open scoped BigOperators
structure RadialMatter where
  L : ℝ
  B : ℝ
  x : V
  Bp : ℝ
  xp : V
  q : V
structure RadialMatterPert where
  φ : ℝ
  ξ : V
  b : V
  x : N→V
  θ : N→V
def radialBg(P:RadialMatter):Background where
  L:=P.L
  B:=P.B
  x:=P.x
  b:=fun a=>er a*P.Bp
  dx:=fun i a=>er a*P.xp i
  q:=P.q
def radialPert(M:Base)(W:Pert)(P:RadialMatterPert):LinearPert where
  h:=staticH M W
  db:=P.φ
  dx:=P.ξ
  gb:=P.b
  gx:=P.x
  gt:=P.θ
def totalU(P:RadialMatter):ℝ:=∑i:N,U P.L P.B (P.x i)
def δU(P:RadialMatter)(V0:RadialMatterPert):ℝ:=∑i:N,U P.L P.B (P.x i)*(-4*V0.φ-V0.ξ i)
def δQ(P:RadialMatter)(V0:RadialMatterPert):ℝ:=
  ∑i:N,Y P.B (P.x i)/2*((-4*V0.φ+2*V0.ξ i)*P.q i^2+2*P.q i*V0.θ i 2)
def src(M:Base)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert)(a c:N):ℝ:=
  coordδStress (radialBg P) (radialPert M W V0) (staticG M) a c
theorem src_tt(M:Base)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert):
    src M W P V0 0 0=M.A*δU P V0+M.A*totalU P*W.tt:=by
  norm_num [src,coordδStress,δStress,radialBg,radialPert,δU,totalU,er,eZ,m0,δ,η,staticH,staticG,Fin.sum_univ_three]
  <;>ring
theorem src_tz(M:Base)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert):
    src M W P V0 0 2=(∑i:N,Y P.B (P.x i)/2*P.q i*V0.θ i 0)-totalU P*W.tz:=by
  norm_num [src,coordδStress,δStress,radialBg,radialPert,δU,totalU,er,eZ,m0,δ,η,staticH,staticG,Fin.sum_univ_three]
  <;>ring
theorem src_zz(M:Base)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert):
    src M W P V0 2 2=δQ P V0-M.C*δU P V0-M.C*totalU P*W.zz:=by
  norm_num [src,coordδStress,δStress,radialBg,radialPert,δU,totalU,δQ,er,eZ,m0,δ,η,staticH,staticG,Fin.sum_univ_three]
  <;>ring
theorem src_rr(M:Base)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert):
    src M W P V0 1 1=12*P.Bp*V0.b 1+(∑i:N,P.xp i*V0.x i 1)-M.D*δU P V0:=by
  norm_num [src,coordδStress,δStress,radialBg,radialPert,δU,totalU,er,eZ,m0,δ,η,staticH,staticG,Fin.sum_univ_three]
  <;>ring
theorem src_rt(M:Base)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert):
    src M W P V0 1 0=6*P.Bp*V0.b 0+(∑i:N,P.xp i*V0.x i 0/2):=by
  norm_num [src,coordδStress,δStress,radialBg,radialPert,δU,totalU,er,eZ,m0,δ,η,staticH,staticG,Fin.sum_univ_three]
  <;>ring
theorem src_rz(M:Base)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert):
    src M W P V0 1 2=6*P.Bp*V0.b 2+(∑i:N,P.xp i*V0.x i 2/2)+
      ∑i:N,Y P.B (P.x i)/2*P.q i*V0.θ i 1:=by
  norm_num [src,coordδStress,δStress,radialBg,radialPert,δU,totalU,er,eZ,m0,δ,η,staticH,staticG,Fin.sum_univ_three]
  <;>ring
#print axioms src_tt
#print axioms src_tz
#print axioms src_zz
#print axioms src_rr
#print axioms src_rt
#print axioms src_rz
end AdS5CFT4.Gauge.STULongDual
