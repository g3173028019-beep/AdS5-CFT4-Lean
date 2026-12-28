import AdS5CFT4.Gauge.STULongSigmaVariations
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Actual static-chart finite-momentum longitudinal axion current,
with all helicity-zero metric perturbations in radial gauge. The
inverse (t,z) block and its determinant are exact at every
ordinary perturbation parameter ε, before the linearization. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset
open scoped BigOperators
structure Base where
  A : ℝ
  D : ℝ
  C : ℝ
  ρ : ℝ
  Apos : 0<A
  Dpos : 0<D
  Cpos : 0<C
  ρpos : 0<ρ
  -- true background metric density
  density : ρ^2=A*D*C
structure Pert where
  tt : ℝ
  tz : ℝ
  zz : ℝ
  db : ℝ
  dx : ℝ
  dt : ℝ
  dr : ℝ
  dz : ℝ
def detRatio (M:Base)(P:Pert)(ε:ℝ):ℝ:=
  (1+ε*P.tt)*(1+ε*P.zz)+(ε*P.tz)^2/(M.A*M.C)
def volRatio(M:Base)(P:Pert)(ε:ℝ):ℝ:=sqrt (detRatio M P ε)
def invTT(M:Base)(P:Pert)(ε:ℝ):ℝ:= -(1+ε*P.zz)/(M.A*detRatio M P ε)
def invTZ(M:Base)(P:Pert)(ε:ℝ):ℝ:= ε*P.tz/(M.A*M.C*detRatio M P ε)
def invZZ(M:Base)(P:Pert)(ε:ℝ):ℝ:= (1+ε*P.tt)/(M.C*detRatio M P ε)
theorem inverse_actual(M:Base)(P:Pert){ε:ℝ}(hn:detRatio M P ε≠0):
    (-M.A*(1+ε*P.tt))*invTT M P ε+(ε*P.tz)*invTZ M P ε=1 ∧
    (-M.A*(1+ε*P.tt))*invTZ M P ε+(ε*P.tz)*invZZ M P ε=0 ∧
    (ε*P.tz)*invTT M P ε+(M.C*(1+ε*P.zz))*invTZ M P ε=0 ∧
    (ε*P.tz)*invTZ M P ε+(M.C*(1+ε*P.zz))*invZZ M P ε=1:=by
  unfold invTT invTZ invZZ
  have H:=M.Apos.ne';have K:=M.Cpos.ne'
  have Z:=hn
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [H,K,Z] <;>unfold detRatio <;>field_simp [H,K] <;>ring
theorem ratio_zero(M:Base)(P:Pert):detRatio M P 0=1:=by simp [detRatio]
theorem ratio_jet(M:Base)(P:Pert):HasDerivAt (detRatio M P) (P.tt+P.zz) 0:=by
  unfold detRatio
  have T:=((hasDerivAt_id' (0:ℝ)).mul_const P.tt).const_add 1
  have Z:=((hasDerivAt_id' (0:ℝ)).mul_const P.zz).const_add 1
  have C:=((hasDerivAt_id' (0:ℝ)).mul_const P.tz).pow 2
  apply ((T.mul Z).add (C.div_const (M.A*M.C))).congr_deriv
  simp <;>ring
theorem vol_jet(M:Base)(P:Pert):HasDerivAt (volRatio M P) ((P.tt+P.zz)/2) 0:=by
  unfold volRatio
  convert (ratio_jet M P).sqrt (by rw [ratio_zero];norm_num) using 1 <;>simp [ratio_zero]
theorem invTT_jet(M:Base)(P:Pert):HasDerivAt (invTT M P) (P.tt/M.A) 0:=by
  unfold invTT
  have Z:=((hasDerivAt_id' (0:ℝ)).mul_const P.zz).const_add 1
  apply (Z.neg.div ((ratio_jet M P).const_mul M.A) (by simp [ratio_zero,M.Apos.ne'])).congr_deriv
  simp [ratio_zero]
  field_simp [M.Apos.ne'];ring
theorem invTZ_jet(M:Base)(P:Pert):HasDerivAt (invTZ M P) (P.tz/(M.A*M.C)) 0:=by
  unfold invTZ
  have C:HasDerivAt (fun ε:ℝ=>ε*P.tz) P.tz 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const _
  apply (C.div ((ratio_jet M P).const_mul (M.A*M.C)) (by simp [ratio_zero,M.Apos.ne',M.Cpos.ne'])).congr_deriv
  simp [ratio_zero] <;>field_simp [M.Apos.ne',M.Cpos.ne'] <;>ring
theorem invZZ_jet(M:Base)(P:Pert):HasDerivAt (invZZ M P) (-P.zz/M.C) 0:=by
  unfold invZZ
  have T:=((hasDerivAt_id' (0:ℝ)).mul_const P.tt).const_add 1
  apply (T.div ((ratio_jet M P).const_mul M.C) (by simp [ratio_zero,M.Cpos.ne'])).congr_deriv
  simp [ratio_zero]
  field_simp [M.Cpos.ne'];ring
def densityY(M:Base)(P:Pert)(B x ε:ℝ):ℝ:=
  M.ρ*volRatio M P ε*Y (B+ε*P.db) (x+ε*P.dx)
def Jt(M:Base)(P:Pert)(B x q ε:ℝ):ℝ:=
  densityY M P B x ε*(invTT M P ε*(ε*P.dt)+invTZ M P ε*(q+ε*P.dz))
def Jr(M:Base)(P:Pert)(B x ε:ℝ):ℝ:=densityY M P B x ε*(ε*P.dr/M.D)
def Jz(M:Base)(P:Pert)(B x q ε:ℝ):ℝ:=
  densityY M P B x ε*(invTZ M P ε*(ε*P.dt)+invZZ M P ε*(q+ε*P.dz))
def dil(M:Base)(P:Pert):ℝ:=(P.tt+P.zz)/2-4*P.db+2*P.dx
theorem densityY_jet(M:Base)(P:Pert)(B x:ℝ):
    HasDerivAt (densityY M P B x) (M.ρ*Y B x*dil M P) 0:=by
  unfold densityY dil
  apply ((((vol_jet M P).const_mul M.ρ).mul (STULongDual.Yvar B x P.db P.dx))).congr_deriv
  simp [volRatio,ratio_zero];ring
theorem actual_Jt_jet(M:Base)(P:Pert)(B x q:ℝ):
    HasDerivAt (Jt M P B x q) (M.ρ*Y B x*(-P.dt/M.A+q*P.tz/(M.A*M.C))) 0:=by
  unfold Jt
  have T:HasDerivAt (fun ε:ℝ=>ε*P.dt) P.dt 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const _
  have Z:=((hasDerivAt_id' (0:ℝ)).mul_const P.dz).const_add q
  apply ((densityY_jet M P B x).mul (((invTT_jet M P).mul T).add ((invTZ_jet M P).mul Z))).congr_deriv
  simp [densityY,invTT,invTZ,ratio_zero,volRatio] <;>ring <;>simp
theorem actual_Jr_jet(M:Base)(P:Pert)(B x:ℝ):
    HasDerivAt (Jr M P B x) (M.ρ*Y B x*P.dr/M.D) 0:=by
  unfold Jr
  apply ((densityY_jet M P B x).mul (((hasDerivAt_id' (0:ℝ)).mul_const P.dr).div_const M.D)).congr_deriv
  simp [densityY,volRatio,ratio_zero] <;>ring
theorem actual_Jz_jet(M:Base)(P:Pert)(B x q:ℝ):
    HasDerivAt (Jz M P B x q) (M.ρ*Y B x/M.C*(P.dz+q*(dil M P-P.zz))) 0:=by
  unfold Jz
  have T:HasDerivAt (fun ε:ℝ=>ε*P.dt) P.dt 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const _
  have Z:=((hasDerivAt_id' (0:ℝ)).mul_const P.dz).const_add q
  apply ((densityY_jet M P B x).mul (((invTZ_jet M P).mul T).add ((invZZ_jet M P).mul Z))).congr_deriv
  simp [densityY,invTZ,invZZ,ratio_zero,volRatio] <;>ring
#print axioms inverse_actual
#print axioms actual_Jt_jet
#print axioms actual_Jr_jet
#print axioms actual_Jz_jet
end AdS5CFT4.Gauge.STULongDual
