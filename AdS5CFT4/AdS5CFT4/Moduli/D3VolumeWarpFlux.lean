import AdS5CFT4.Moduli.D3VolumeWarpSphere
import AdS5CFT4.Moduli.D3RRBianchi
import AdS5CFT4.Moduli.D3RRStress
import Mathlib.LinearAlgebra.Matrix.SchurComplement
/-! Fixed five-form flux for the genuine overall S⁵ volume warp.
F₅ is self-dual in the actual Lorentz orthonormal frame; its frame
coefficient changes as e^(−5u) so that the *measured* magnetic flux
cannot change. The coordinate exterior derivative is that of actual
top-form pullbacks with the warp-dependent external density. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp
open Localized Real Matrix MeasureTheory
open scoped BigOperators
open AdS5CFT4.Moduli.IIB

def breathingRadius(L u:ℝ):ℝ:=L*exp u
def fluxAmplitude(L u:ℝ):ℝ:=4/L*exp (-5*u)
def measuredFlux(L u:ℝ):ℝ:=∫ _ :AdS5CFT4.Moduli.FiveSphere,
  fluxAmplitude L u*(breathingRadius L u)^5 ∂AdS5CFT4.Moduli.sphereMeasure
theorem fixed_measured_flux {L:ℝ}(lp:0<L)(u:ℝ):
    measuredFlux L u=4*π^3*L^4:=by
  unfold measuredFlux fluxAmplitude breathingRadius
  simp [AdS5CFT4.Moduli.fiveSphere_area,smul_eq_mul,mul_pow,←exp_natCast_mul]
  have e:exp (-5*u)*exp (5*u)=1:=by rw [←exp_add];simp
  simp only [neg_mul] at e
  field_simp [lp.ne']
  linear_combination e

theorem amplitude_selfdual(L u:ℝ):RR.HodgePair (RR.F5 (fluxAmplitude L u)) (RR.F5 (fluxAmplitude L u)):=
  RR.star_selfdual _
theorem amplitude_null(L u:ℝ):RR.inducedInner (RR.F5 (fluxAmplitude L u)) (RR.F5 (fluxAmplitude L u))=0:=
  RR.flux_null_norm _

def localAngularVolume(y:Ang 5):ℝ:=1/sqrt (1-ysq y)
def graphMatrix(y:Ang 5):Matrix (Fin 5) (Fin 5) ℝ:=fun i j=>graphMetric y i j
theorem graph_matrix_det {y:Ang 5}(hy:ysq y<1):
    (graphMatrix y).det=1/(1-ysq y):=by
  have e:graphMatrix y=1+((1-ysq y)⁻¹)•vecMulVec y y:=by
    ext i j;by_cases h:i=j<;>simp [graphMatrix,graphMetric,δ,Matrix.one_apply,vecMulVec_apply,smul_eq_mul,h] <;>ring
  rw [e,←smul_vecMulVec,vecMulVec_eq (ι:=Unit),det_one_add_replicateCol_mul_replicateRow,dotProduct_smul]
  have h:y⬝ᵥy=ysq y:=by unfold dotProduct ysq;simp [pow_two]
  rw [h]
  change 1+(1-ysq y)⁻¹*ysq y=_
  field_simp [(sub_pos.mpr hy).ne'] <;>ring
theorem graph_actual_volume {y:Ang 5}(hy:ysq y<1):
    sqrt |(graphMatrix y).det|=localAngularVolume y:=by
  unfold localAngularVolume
  rw [graph_matrix_det hy,abs_of_pos (one_div_pos.mpr (sub_pos.mpr hy)),sqrt_div (by norm_num:(0:ℝ)≤1),sqrt_one]

def externalChartDensity(A U:ℝ→ℝ)(x:RR.FChart):ℝ:=
  exp (4*A (x 4)-40*U (x 4)/3)
def magneticChartDensity(L:ℝ)(y:RR.FChart):ℝ:=L^5*localAngularVolume y
def breathingF5(L:ℝ)(A U:ℝ→ℝ)(x:RR.PChart):=
  RR.localF5 (4/L) (externalChartDensity A U) (magneticChartDensity L) x
theorem breathing_Bianchi (L:ℝ){A U:ℝ→ℝ}{x:RR.PChart}
    (dA:DifferentiableAt ℝ A (x.1 4))(dU:DifferentiableAt ℝ U (x.1 4))
    (hy:ysq x.2<1):
    extDeriv (breathingF5 L A U) x=0:=by
  unfold breathingF5
  apply RR.RR_bianchi
  · unfold externalChartDensity
    fun_prop
  · unfold magneticChartDensity localAngularVolume
    have hp:0<1-ysq x.2:=sub_pos.mpr hy
    unfold ysq at *
    fun_prop (disch:=first | positivity | exact hp.ne')

/-- The amplitude times the actual external/internal warp volume factors
is precisely the pair of coordinate densities used above. The
internal coefficient has no dependence on radius, as required by dF₅. -/
theorem coordinate_flux_factors {L:ℝ}(lp:0<L)(A U:ℝ):
    fluxAmplitude L U*exp (4*(A-5*U/3)+(-5*U/3))=(4/L)*exp (4*A-40*U/3)∧
    fluxAmplitude L U*(breathingRadius L U)^5=(4/L)*L^5:=by
  constructor
  · unfold fluxAmplitude
    rw [mul_assoc,←exp_add]
    congr 1;ring
  · unfold fluxAmplitude breathingRadius
    rw [mul_pow,←exp_natCast_mul]
    have e: exp (-5*U)*exp (5*U)=1:=by rw [←exp_add];simp
    calc
      _=(4/L)*L^5*(exp (-5*U)*exp (5*U)):=by push_cast;ring
      _=_:=by rw [e,mul_one]

def rrFrameIndex:Ix→RR.IX
  | Ix.r=>4
  | Ix.x i=>Fin.castAdd 6 i
  | Ix.s i=>Fin.natAdd 5 i
def frameSource(L U:ℝ)(i:Ix):ℝ:=
  RR.RRstress (fluxAmplitude L U) (rrFrameIndex i) (rrFrameIndex i)/
    RR.frameMetric (rrFrameIndex i) (rrFrameIndex i)
def source(L U:ℝ)(i:Ix):ℝ:=match i with
  | Ix.r|Ix.x _=> -4/L^2*exp (-10*U)
  | Ix.s _=>4/L^2*exp (-10*U)
theorem actual_RR_source {L:ℝ}(lp:0<L)(U:ℝ)(i:Ix):frameSource L U i=source L U i:=by
  have amp:(fluxAmplitude L U)^2/4=4/L^2*exp (-10*U):=by
    unfold fluxAmplitude
    rw [mul_pow,←exp_natCast_mul]
    push_cast;ring
  unfold frameSource
  rw [RR.ordered_contraction]
  cases i with
  | r =>
    norm_num [rrFrameIndex,RR.orientWeight,RR.aSet,RR.frameMetric,RR.eta,source] at *
    first | linear_combination -amp | linear_combination amp
  | x i =>
    fin_cases i <;>norm_num [rrFrameIndex,RR.orientWeight,RR.aSet,RR.frameMetric,RR.eta,source] at * <;>first | linear_combination -amp | linear_combination amp
  | s i =>
    fin_cases i <;>norm_num [rrFrameIndex,RR.orientWeight,RR.aSet,RR.frameMetric,RR.eta,source] at * <;>first | linear_combination -amp | linear_combination amp

#print axioms fixed_measured_flux
#print axioms breathing_Bianchi
#print axioms actual_RR_source
end AdS5CFT4.Moduli.VolumeWarp
