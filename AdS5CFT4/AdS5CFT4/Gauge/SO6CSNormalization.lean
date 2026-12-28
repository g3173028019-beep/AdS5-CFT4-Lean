import AdS5CFT4.Gauge.SO6CSVariation
import AdS5CFT4.Protected.RAnomalyPfaffian
import AdS5CFT4.Moduli.D3Newton
/-! Connection A=iH for unit Hermitian R sources H, with real chiral
CS defined by −Im Ω₅(A). Its invariant is exactly the six-dimensional
Pfaffian polarization, including all noncommuting physical generators.
The overall negative bulk inflow orientation is the already independently
calibrated Cartan sign. This is the 5d local result, not a proof of the
complete nonlinear 10d SO(6) reduction. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS
open Matrix
open AdS5CFT4.Protected
open scoped BigOperators

def chiral(H:Mat):Mat:=Complex.I•H
def realCS(A:One)(P:Two):ℝ:=-(csDensity A P).im
def realInvariant(X Y Z:Mat):ℝ:=-(((chiral X*chiral Y*chiral Z).trace)+
  ((chiral X*chiral Z*chiral Y).trace)).im

theorem chiral_three(X Y Z:Mat):
    chiral X*chiral Y*chiral Z=(-Complex.I)•(X*Y*Z):=by
  unfold chiral
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,mul_neg_one]
theorem physicalRealInvariant(X Y Z:Mat):
    realInvariant X Y Z=((X*Y*Z).trace+(X*Z*Y).trace).re:=by
  unfold realInvariant
  rw [chiral_three,chiral_three]
  simp [Matrix.trace_smul,smul_eq_mul,Complex.mul_im,add_comm]
theorem exact_noncommuting_Pfaffian(X Y Z:Mat)
    (hX:X.IsHermitian)(hY:Y.IsHermitian)(hZ:Z.IsHermitian)
    (tX:X.trace=0)(tY:Y.trace=0)(tZ:Z.trace=0):
    realInvariant X Y Z=RAnomaly.polar RAnomaly.pf6
      (RAnomaly.six (RAnomaly.coordinates X)) (RAnomaly.six (RAnomaly.coordinates Y))
      (RAnomaly.six (RAnomaly.coordinates Z)):=by
  rw [physicalRealInvariant,RAnomaly.full_sources X Y Z hX hY hZ tX tY tZ]

theorem actual_unit_Cartan:
    realInvariant (Cartan.generator (Cartan.sourceAxis 0))
      (Cartan.generator (Cartan.sourceAxis 1)) (Cartan.generator (Cartan.sourceAxis 2))=1:=by
  rw [physicalRealInvariant]
  norm_num [Cartan.generator,Cartan.weights,Cartan.sourceAxis,Pi.single_apply,
    Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Fin.sum_univ_four,Complex.mul_re,Complex.mul_im]

/-- Real chiral trace primitive multiplied by the physical bulk coefficient
−L³/(48πG₅). The sign is opposite to the oriented consistent boundary
variation. The absolute mixed Cartan invariant is one in these source
units, not an additionally fitted trace normalization. -/
def bulkCoefficient (L G:ℝ):ℝ:=L^3/(48*Real.pi*G)
def physicalBulkCS (L G:ℝ)(A:One)(P:Two):ℝ:= -bulkCoefficient L G*realCS A P
theorem flux_normalized_Cartan {gs α L G10 G r:ℝ}
    (hg:0<gs)(ha:0<α)(hl:0<L)(ht:0<G10)(hG:0<G)(hr:0<r)(N:ℕ)(hN:0<N)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N)
    (iib:16*Real.pi*G10=(2*Real.pi)^7*gs^2*α^4)
    (red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G):
    bulkCoefficient L G*realInvariant (Cartan.generator (Cartan.sourceAxis 0))
      (Cartan.generator (Cartan.sourceAxis 1)) (Cartan.generator (Cartan.sourceAxis 2))=
        (N:ℝ)^2/(24*Real.pi^2)
    ∧ bulkCoefficient L G*realInvariant (Cartan.generator (Cartan.sourceAxis 0))
      (Cartan.generator (Cartan.sourceAxis 1)) (Cartan.generator (Cartan.sourceAxis 2))-
      Cartan.boundaryCoefficient (AdS5CFT4.Gauge.Anomaly.adjointDim N)=Cartan.weylUnit:=by
  rw [actual_unit_Cartan,mul_one]
  have D:=Moduli.D3_five_newton_factor hg ha hl ht hG hr N flux iib red
  have E:bulkCoefficient L G=(Real.pi*L^3/(8*G))/(6*Real.pi^2):=by
    unfold bulkCoefficient
    field_simp [Real.pi_ne_zero,hG.ne']
    <;> ring
  rw [E,D]
  constructor
  · ring
  · rw [Cartan.actual_color N hN,Cartan.weylUnit];ring
#print axioms exact_noncommuting_Pfaffian
#print axioms actual_unit_Cartan
#print axioms flux_normalized_Cartan
end AdS5CFT4.Gauge.SO6CS
