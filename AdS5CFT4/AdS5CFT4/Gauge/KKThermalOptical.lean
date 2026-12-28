import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
/-! Independent local ten-dimensional optical spatial measure
for global AdS5×S5. Use the actual metric in angular orthonormal
frames, not an inverse fit to a KK spectrum. The metric optical
normalization is for dimensionless global time (E L). -/
noncomputable section
namespace AdS5CFT4.Gauge.KKThermal
open Real Matrix MeasureTheory Metric Set
open scoped Topology
def lapseSquared(L ρ:ℝ):ℝ:=L^2/cos ρ^2
def spatialDiag(L ρ:ℝ)(i:Fin 9):ℝ:=if i=0 then lapseSquared L ρ else
    if i.val<4 then lapseSquared L ρ*sin ρ^2 else L^2
def spatialGram(L ρ:ℝ):Matrix (Fin 9) (Fin 9) ℝ:=Matrix.diagonal (spatialDiag L ρ)
def opticalGram(L ρ:ℝ):Matrix (Fin 9) (Fin 9) ℝ:=fun i j=>spatialGram L ρ i j/lapseSquared L ρ
def opticalDiag(ρ:ℝ)(i:Fin 9):ℝ:=if i=0 then 1 else if i.val<4 then sin ρ^2 else cos ρ^2
theorem optical_metric {L ρ:ℝ}(hL:0<L)(hc:0<cos ρ):
    opticalGram L ρ=Matrix.diagonal (opticalDiag ρ):=by
  have N: lapseSquared L ρ≠0:=by unfold lapseSquared;positivity
  ext i j
  unfold opticalGram spatialGram
  by_cases h:i=j
  · subst j
    rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
    unfold spatialDiag opticalDiag
    split_ifs <;>try field_simp [N]
    unfold lapseSquared
    field_simp [hL.ne',hc.ne']
  · simp [Matrix.diagonal_apply_ne _ h]
theorem optical_det {L ρ:ℝ}(hL:0<L)(hc:0<cos ρ):
    Matrix.det (opticalGram L ρ)=sin ρ^6*cos ρ^10:=by
  rw [optical_metric hL hc,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ,opticalDiag]
  ring
theorem actual_optical_radial_density {L ρ:ℝ}(hL:0<L)(hρ:0<ρ)(hρ2:ρ<π/2):
    sqrt (det (opticalGram L ρ))=sin ρ^3*cos ρ^5:=by
  have hs:=sin_pos_of_pos_of_lt_pi hρ (by linarith [pi_pos])
  have hc:=cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hρ2⟩
  rw [optical_det hL hc,show sin ρ^6*cos ρ^10=(sin ρ^3*cos ρ^5)^2 by ring,
    sqrt_sq (by positivity)]
def opticalDensity(ρ:ℝ):ℝ:=sin ρ^3*cos ρ^5
def opticalPrimitive(ρ:ℝ):ℝ:=-(cos ρ)^6/6+(cos ρ)^8/8
theorem optical_radial_integral:
    (∫ρ in 0..π/2,opticalDensity ρ)=1/24:=by
  have J:∀ρ:ℝ,HasDerivAt opticalPrimitive (opticalDensity ρ) ρ:=by
    intro ρ
    have A:=(((hasDerivAt_cos ρ).pow 6).neg.div_const 6).add (((hasDerivAt_cos ρ).pow 8).div_const 8)
    have E:-(6:ℝ)*cos ρ^5*(-sin ρ)/6+8*cos ρ^7*(-sin ρ)/8=opticalDensity ρ:=by
      unfold opticalDensity
      linear_combination -sin ρ*cos ρ^5*(sin_sq_add_cos_sq ρ)
    have A':HasDerivAt opticalPrimitive (-(6:ℝ)*cos ρ^5*(-sin ρ)/6+8*cos ρ^7*(-sin ρ)/8) ρ:=by
      exact A.congr_deriv (by norm_num only [Nat.cast_ofNat,show 6-1=5 by decide,show 8-1=7 by decide];ring)
    rw [E] at A'
    exact A'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _=>J ρ)]
  · norm_num [opticalPrimitive,cos_pi_div_two]
  · unfold opticalDensity
    exact ((continuous_sin.pow 3).mul (continuous_cos.pow 5)).intervalIntegrable ..
abbrev Ambient(n:ℕ):=EuclideanSpace ℝ (Fin n)
def angularVolume(n:ℕ):ℝ:=((volume:Measure (Ambient n)).toSphere).real univ
theorem s3_volume:angularVolume 4=2*π^2:=by
  rw [angularVolume,Measure.toSphere_real_apply_univ,Measure.real,
    InnerProductSpace.volume_ball_of_dim_even (k:=2) (show Module.finrank ℝ (Ambient 4)=2*2 by simp [Ambient]) _ _]
  norm_num [Ambient,Nat.factorial,ENNReal.toReal_ofReal (by positivity:0≤π^2/2)] <;>ring
theorem s5_volume:angularVolume 6=π^3:=by
  rw [angularVolume,Measure.toSphere_real_apply_univ,Measure.real,
    InnerProductSpace.volume_ball_of_dim_even (k:=3) (show Module.finrank ℝ (Ambient 6)=2*3 by simp [Ambient]) _ _]
  norm_num [Ambient,Nat.factorial,ENNReal.toReal_ofReal (by positivity:0≤π^3/6)] <;>ring
theorem s8_volume:angularVolume 9=32*π^4/105:=by
  rw [angularVolume,Measure.toSphere_real_apply_univ,Measure.real,
    InnerProductSpace.volume_ball_of_dim_odd (show Module.finrank ℝ (Ambient 9)=2*4+1 by simp [Ambient]) _ _]
  norm_num [Ambient,Nat.doubleFactorial]
  rw [ENNReal.toReal_ofReal (by positivity:0≤π^4*32/945)]
  ring
def opticalVolume:ℝ:=angularVolume 4*angularVolume 6*(∫ρ in 0..π/2,opticalDensity ρ)
theorem actual_optical_volume:opticalVolume=π^5/12:=by
  rw [opticalVolume,s3_volume,s5_volume,optical_radial_integral]
  ring
#print axioms actual_optical_radial_density
#print axioms optical_radial_integral
#print axioms actual_optical_volume
end AdS5CFT4.Gauge.KKThermal
