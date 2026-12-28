import AdS5CFT4.Gauge.STULongFourierJets
import AdS5CFT4.Gauge.STULongConstraintSolve
import AdS5CFT4.Gauge.STULongMomentumConstraints
/-! Literal complexification of the real longitudinal constraints.
A real-linear projection of an actual complex Fourier field gives
the actual real coordinate jets already verified. This proves
the complex formulas through any real-linear projection, not a
separate complex-valued metric ansatz. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
structure FourierFields where
  s : ℂ
  k : ℂ
  t : ModeJet
  v : ModeJet
  z : ModeJet
  b : ModeJet
  x : N→ModeJet
  q : N→ModeJet
def j1(F:FourierFields)(J:ModeJet)(a:N):ℂ:=fGrad F.s F.k J.val J.dr a
def j2(F:FourierFields)(J:ModeJet)(a b:N):ℂ:=fHess F.s F.k J.val J.dr J.drr a b
def projMetric(F:FourierFields)(R:ℂ→ₗ[ℝ]ℝ):PertJet where
  T1:=fun a=>R (j1 F F.t a)
  V1:=fun a=>R (j1 F F.v a)
  W1:=fun a=>R (j1 F F.z a)
  T2:=fun a b=>R (j2 F F.t a b)
  V2:=fun a b=>R (j2 F F.v a b)
  W2:=fun a b=>R (j2 F F.z a b)
  symT:=by intro a b;unfold j2;rw [f_sym F.s F.k F.t.val F.t.dr F.t.drr a b]
  symV:=by intro a b;unfold j2;rw [f_sym F.s F.k F.v.val F.v.dr F.v.drr a b]
  symW:=by intro a b;unfold j2;rw [f_sym F.s F.k F.z.val F.z.dr F.z.drr a b]
def projVal(F:FourierFields)(R:ℂ→ₗ[ℝ]ℝ):Pert:=valPert R F.t F.v F.z
def projMatter(F:FourierFields)(R:ℂ→ₗ[ℝ]ℝ):RadialMatterPert where
  φ:=R F.b.val
  ξ:=fun i=>R (F.x i).val
  b:=fun a=>R (j1 F F.b a)
  x:=fun i a=>R (j1 F (F.x i) a)
  θ:=fun i a=>R (j1 F (F.q i) a)
def geoRt(M:Base)(B:BgJet)(F:FourierFields):ℂ:=
  (1/(2*M.C):ℝ) • (j2 F F.v 1 2-(B.A1/M.A:ℝ) • j1 F F.v 2)-
    (1/2:ℝ) • j2 F F.z 1 0+((B.A1/M.A-B.C1/M.C)/4:ℝ) • j1 F F.z 0
def geoRz(M:Base)(B:BgJet)(F:FourierFields):ℂ:=
  (-1/(2*M.A):ℝ) • (j2 F F.v 1 0-(B.C1/M.C:ℝ) • j1 F F.v 0)-
    (1/2:ℝ) • j2 F F.t 1 2+((B.C1/M.C-B.A1/M.A)/4:ℝ) • j1 F F.t 2
def geoH(M:Base)(B:BgJet)(F:FourierFields):ℂ:=
  (B.C1/M.C/4:ℝ) • j1 F F.t 1+(B.A1/M.A/4:ℝ) • j1 F F.z 1-
    (M.D/2:ℝ) • ((1/M.A:ℝ) • j2 F F.z 0 0-(1/M.C:ℝ) • j2 F F.t 2 2-
      (2/(M.A*M.C):ℝ) • j2 F F.v 0 2)
def matRt(P:RadialMatter)(F:FourierFields):ℂ:=
  (6*P.Bp) • j1 F F.b 0+∑i:N,(P.xp i/2:ℝ) • j1 F (F.x i) 0
def matRz(P:RadialMatter)(F:FourierFields):ℂ:=
  (6*P.Bp) • j1 F F.b 2+(∑i:N,(P.xp i/2:ℝ) • j1 F (F.x i) 2)+
    ∑i:N,(Y P.B (P.x i)/2*P.q i:ℝ) • j1 F (F.q i) 1
def matU(P:RadialMatter)(F:FourierFields):ℂ:=
  ∑i:N,U P.L P.B (P.x i) • ((-4:ℝ) • F.b.val-(F.x i).val)
def matQ(P:RadialMatter)(F:FourierFields):ℂ:=
  ∑i:N,(Y P.B (P.x i)/2:ℝ) • ((P.q i^2:ℝ) • ((-4:ℝ) • F.b.val+(2:ℝ) • (F.x i).val)+
    (2*P.q i:ℝ) • j1 F (F.q i) 2)
def matH(M:Base)(P:RadialMatter)(F:FourierFields):ℂ:=
  (6*P.Bp) • j1 F F.b 1+(1/2:ℝ) • (∑i:N,P.xp i • j1 F (F.x i) 1)+
    (M.D/2:ℝ) • matU P F-(M.D/(2*M.C):ℝ) • (matQ P F-axionChargeSquare P • F.z.val)
theorem proj_geoRt(M:Base)(B:BgJet)(F:FourierFields)(R:ℂ→ₗ[ℝ]ℝ):
    R (geoRt M B F)=locRic M (projVal F R) B (projMetric F R) 1 0:=by
  rw [true_Rrt]
  simp only [map_add,map_sub,map_smul,geoRt,projMetric,smul_eq_mul]
  ring
theorem proj_geoRz(M:Base)(B:BgJet)(F:FourierFields)(R:ℂ→ₗ[ℝ]ℝ):
    R (geoRz M B F)=locRic M (projVal F R) B (projMetric F R) 1 2:=by
  rw [true_Rrz]
  simp only [map_add,map_sub,map_smul,geoRz,projMetric,smul_eq_mul]
  ring
theorem proj_geoH(M:Base)(B:BgJet)(F:FourierFields)(R:ℂ→ₗ[ℝ]ℝ):
    R (geoH M B F)=δEinsteinRR M (projVal F R) B (projMetric F R):=by
  rw [true_Hamiltonian]
  simp only [map_add,map_sub,map_smul,geoH,projMetric,smul_eq_mul]
  ring
theorem proj_matRt(M:Base)(P:RadialMatter)(F:FourierFields)(R:ℂ→ₗ[ℝ]ℝ):
    R (matRt P F)=src M (projVal F R) P (projMatter F R) 1 0:=by
  rw [src_rt]
  simp only [map_add,map_sub,map_smul,map_sum,matRt,projMatter,smul_eq_mul,Fin.sum_univ_three]
  ring
theorem proj_matRz(M:Base)(P:RadialMatter)(F:FourierFields)(R:ℂ→ₗ[ℝ]ℝ):
    R (matRz P F)=src M (projVal F R) P (projMatter F R) 1 2:=by
  rw [src_rz]
  simp only [map_add,map_sub,map_smul,map_sum,matRz,projMatter,smul_eq_mul,Fin.sum_univ_three]
  ring
theorem proj_matH(M:Base)(P:RadialMatter)(F:FourierFields)(R:ℂ→ₗ[ℝ]ℝ):
    R (matH M P F)=δSourceRR M (projVal F R) P (projMatter F R):=by
  rw [true_matter_Hamiltonian]
  simp only [map_add,map_sub,map_smul,map_sum,matH,matU,matQ,projMatter,projVal,valPert,δU,δQ,smul_eq_mul,Fin.sum_univ_three]
  ring
#print axioms proj_geoH
#print axioms proj_matH
#print axioms proj_geoRt
#print axioms proj_matRz
end AdS5CFT4.Gauge.STULongDual
