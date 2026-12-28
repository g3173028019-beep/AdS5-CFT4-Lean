import AdS5CFT4.Gauge.STULongStaticMetric
import AdS5CFT4.Gauge.STULongDualField
/-! Actual coordinate Maxwell field strength of the dual axion.
The physical UV Dirichlet source for Maxwell is the curl of the
boundary potential. It is the *radial axion flux* (not the value
of the dual profile) that reconstructs this source. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset Filter Set
open scoped BigOperators
def covPath(M:Base)(P:Pert)(ε:ℝ)(a b:N):ℝ:=staticG M a b+ε*staticH M P a b
def thetaPath(P:Pert)(q ε:ℝ)(a:N):ℝ:=if a=0 then ε*P.dt else if a=1 then ε*P.dr else q+ε*P.dz
def raiseDual(M:Base)(P:Pert)(B x q ε:ℝ)(a b:N):ℝ:=
  Y (B+ε*P.db) (x+ε*P.dx)/(M.ρ*volRatio M P ε)*dualCurrent (thetaPath P q ε) a b
def lowerDual(M:Base)(P:Pert)(B x q ε:ℝ)(a b:N):ℝ:=
  ∑i:N,∑j:N,covPath M P ε a i*covPath M P ε b j*raiseDual M P B x q ε i j
theorem volume_identity(M:Base)(P:Pert){ε:ℝ}(hp:0<detRatio M P ε):
    volRatio M P ε>0∧(M.ρ*volRatio M P ε)^2=M.A*M.D*M.C*detRatio M P ε:=by
  constructor
  · exact sqrt_pos.mpr hp
  · rw [mul_pow,M.density,show volRatio M P ε^2=detRatio M P ε by exact sq_sqrt hp.le]
theorem transverse_scale(M:Base)(P:Pert){ε:ℝ}(hp:0<detRatio M P ε):
    M.A*M.C*detRatio M P ε/(M.ρ*volRatio M P ε)=M.ρ*volRatio M P ε/M.D:=by
  have V:=volume_identity M P hp
  field_simp [M.ρpos.ne',V.1.ne',M.Dpos.ne']
  linear_combination V.2.symm
theorem radial_scale(M:Base)(P:Pert){ε:ℝ}(hp:0<detRatio M P ε):
    M.D/(M.ρ*volRatio M P ε)=M.ρ*volRatio M P ε/(M.A*M.C*detRatio M P ε):=by
  have V:=volume_identity M P hp
  field_simp [M.ρpos.ne',V.1.ne',M.Apos.ne',M.Cpos.ne',hp.ne']
  linear_combination V.2.symm
theorem actual_dual_Ftz(M:Base)(P:Pert)(B x q:ℝ){ε:ℝ}(hp:0<detRatio M P ε):
    lowerDual M P B x q ε 0 2= -Jr M P B x ε:=by
  have E:lowerDual M P B x q ε 0 2=
      -(M.A*M.C*detRatio M P ε/(M.ρ*volRatio M P ε))*Y (B+ε*P.db) (x+ε*P.dx)*(ε*P.dr):=by
    norm_num [lowerDual,raiseDual,covPath,staticG,staticH,thetaPath,dualCurrent,F,η,Fin.sum_univ_three]
    unfold detRatio
    field_simp [M.Apos.ne',M.Cpos.ne'] <;>ring
  rw [E,transverse_scale M P hp]
  unfold Jr densityY;ring
theorem actual_dual_Ftr(M:Base)(P:Pert)(B x q:ℝ){ε:ℝ}(hp:0<detRatio M P ε):
    lowerDual M P B x q ε 0 1=Jz M P B x q ε:=by
  have E:lowerDual M P B x q ε 0 1=
      (M.D/(M.ρ*volRatio M P ε))*Y (B+ε*P.db) (x+ε*P.dx)*
        (M.A*(1+ε*P.tt)*(q+ε*P.dz)+ε*P.tz*(ε*P.dt)):=by
    norm_num [lowerDual,raiseDual,covPath,staticG,staticH,thetaPath,dualCurrent,F,η,Fin.sum_univ_three]
    ring
  rw [E,radial_scale M P hp]
  unfold Jz densityY invZZ invTZ
  field_simp [M.Apos.ne',M.Cpos.ne',hp.ne'] <;>ring
theorem actual_dual_Frz(M:Base)(P:Pert)(B x q:ℝ){ε:ℝ}(hp:0<detRatio M P ε):
    lowerDual M P B x q ε 1 2=Jt M P B x q ε:=by
  have E:lowerDual M P B x q ε 1 2=
      (M.D/(M.ρ*volRatio M P ε))*Y (B+ε*P.db) (x+ε*P.dx)*
        (-M.C*(1+ε*P.zz)*(ε*P.dt)+ε*P.tz*(q+ε*P.dz)):=by
    norm_num [lowerDual,raiseDual,covPath,staticG,staticH,thetaPath,dualCurrent,F,η,Fin.sum_univ_three]
    ring
  rw [E,radial_scale M P hp]
  unfold Jt densityY invTZ invTT
  field_simp [M.Apos.ne',M.Cpos.ne',hp.ne'] <;>ring
theorem actual_Ftz_jet(M:Base)(P:Pert)(B x q:ℝ):
    HasDerivAt (fun ε=>lowerDual M P B x q ε 0 2) (-(M.ρ*Y B x*(P.dr/M.D))) 0:=by
  have C:ContinuousAt (detRatio M P) 0:=(ratio_jet M P).continuousAt
  have V:∀ᶠ u in nhds (detRatio M P 0),(0:ℝ)<u:=eventually_gt_nhds (by rw [ratio_zero];norm_num)
  have P0:∀ᶠ ε in nhds (0:ℝ),0<detRatio M P ε:=C.eventually V
  apply ((actual_Jr_jet M P B x).neg.congr_deriv (by ring)).congr_of_eventuallyEq
  filter_upwards [P0] with ε h
  exact actual_dual_Ftz M P B x q h
#print axioms actual_dual_Ftz
#print axioms actual_dual_Ftr
#print axioms actual_dual_Frz
#print axioms actual_Ftz_jet
end AdS5CFT4.Gauge.STULongDual
