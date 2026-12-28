import AdS5CFT4.Protected.InternalTTMass
import AdS5CFT4.Protected.InternalTTActualHarmonic
import AdS5CFT4.Protected.InternalTTRoundCurvature
/-! Genuine amplitude derivative of the original ten-dimensional
Ricci minus physical five-form stress, rather than just the
linearized ansatz. The first block is S5 and the second AdS5.
We expose the geometric normal-coordinate identification
(TT jets, curvature and rough Laplace) as explicit hypotheses;
the physical selected angular chart harmonic is independently
proved by InternalTTActualHarmonic and InternalTTRoundCurvature.
No formal atlas/normal-coordinate transition is assumed proved. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT
open Real Matrix
open AdS5CFT4.Gauge.IIBLinear
open AdS5CFT4.Gauge.IIBLinear.GL
open AdS5CFT4.Gauge.IIBProduct (I J M MM block)

def actualSphereResidual(s g H:Coord I→M)(Y:Coord I→ℝ)(x:Coord J)(L t:ℝ)(i j:J):ℝ:=
 coordinateRicci (perturb (baseProduct s g) (modeProduct H Y) t) x i j-
 internalRR (s (leftCoord x)+t•(Y (rightCoord x)•H (leftCoord x))) (g (rightCoord x)) L i j

theorem true_residual_jet(s g H:Coord I→M)(Y:Coord I→ℝ)(x:Coord J)
 (hs:(s (leftCoord x)).det≠0)(hg:(g (rightCoord x)).det≠0)
 (normalS:metricPart s (leftCoord x)=0)(normalG:metricPart g (rightCoord x)=0)
 (hH:Smooth1 H)(hY:SmoothScalar1 Y)(hH2:Smooth2 H)(hY2:SmoothScalar2 Y)
 (base1:Smooth1 (baseProduct s g))(base2:Smooth2 (baseProduct s g))
 (mode1:Smooth1 (modeProduct H Y))(mode2:Smooth2 (modeProduct H Y))(L:ℝ)(i j:J):
 HasDerivAt (fun t=>actualSphereResidual s g H Y x L t i j)
 (sphereModeResidual (s (leftCoord x)) (g (rightCoord x)) (metricSecond s (leftCoord x))
    (metricSecond g (rightCoord x)) (fieldJet H Y x) L i j) 0:=
 (actual_modeRicci s g H Y x hs hg normalS normalG hH hY hH2 hY2 base1 base2 mode1 mode2 i j).fun_sub
 (true_internal_RR_variation (s (leftCoord x)) (g (rightCoord x)) (fieldJet H Y x) L i j)

theorem round_unit_ricci(E:DDMat I)(L:ℝ)
 (sym:∀a b i j,E a b i j=E a b j i)
 (round:∀i k j q:I,lowerRiemann E i k j q=((1:M) i j*(1:M) k q-(1:M) i q*(1:M) k j)/L^2)
 (i j:I):ricciJet (1:M) 0 E i j=(4/L^2)*(1:M) i j:=by
 rw [lower_curvature_Ricci (1:M) E sym]
 simp_rw [inv_one,round]
 simp [Matrix.one_apply,ite_mul,eq_comm,Finset.sum_sub_distrib,←Finset.sum_div,
   Fintype.card_fin,nsmul_eq_mul]
 by_cases e:i=j <;>simp [e] <;>ring

#print axioms true_residual_jet
#print axioms round_unit_ricci
end AdS5CFT4.Protected.KK.InternalTT
