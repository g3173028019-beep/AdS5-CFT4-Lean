import AdS5CFT4.Perturbative.BESCuspCouplingDressingJet
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Actual finite thermal measure has all polynomial moments.
The true differentiated kernel has a local-in-g linear envelope,
providing the L² dominated-convergence scale without claiming a
bounded-continuous derivative in the unbounded spectral variables. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false

theorem thermal_abs_moment_L1(n:ℕ):Integrable (fun t:ℝ=>|t|^n) thermalMeasure:=by
  unfold thermalMeasure
  rw [integrable_withDensity_iff_integrable_smul' z_meas.ennreal_ofReal
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  have H:=bose_L1 (n+1) (by omega)
  apply H.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  change 0<t at T
  rw [ENNReal.toReal_ofReal (z_pos T),smul_eq_mul,abs_of_pos T,thermal_power]

theorem thermal_abs_linear_L1:Integrable (fun t:ℝ=>1+|t|) thermalMeasure:=by
  have A:Integrable (fun t:ℝ=>|t|) thermalMeasure:=by simpa only [pow_one] using thermal_abs_moment_L1 1
  exact (integrable_const (1:ℝ)).add A

theorem thermal_abs_square_L1:Integrable (fun t:ℝ=>(1+|t|)^2) thermalMeasure:=by
  have T:=((thermal_abs_moment_L1 2).add (thermal_abs_linear_L1.const_mul 2)).sub (integrable_const 1)
  apply T.congr
  exact ae_of_all _ (fun t=>by change |t|^2+2*(1+|t|)-1=(1+|t|)^2;ring)

theorem actual_dressed_core_cap(g t s:ℝ):|dressedCore g t s|≤moment 1/4:=by
  unfold dressedCore
  have H:=thermal_bound (f:=fun r=>K1 g t r*K0 g r s) (1/4) (fun r=>by
    rw [abs_mul]
    exact (mul_le_mul (K1_bound _ _ _) (K0_bound _ _ _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))
  linarith

/-- A single coefficient controls the whole spectrally unbounded
original differentiated kernel over any compact real g interval. -/
def couplingJetCap(G:ℝ):ℝ:=4+4*G*moment 1+8*G^2*(moment 1+2*moment 2)

theorem couplingJetCap_nonneg{G:ℝ}(H:0≤G):0≤couplingJetCap G:=by
  unfold couplingJetCap
  positivity [ (moment_pos 1 (by decide)).le, (moment_pos 2 (by decide)).le ]

theorem KfullJet_bound{g G:ℝ}(GG:|g|≤G)(t s:ℝ):
    |KfullJet g t s|≤couplingJetCap G*(1+|t|+|s|):=by
  have G0:0≤G:=(abs_nonneg _).trans GG
  have Z1:0≤moment 1:=(moment_pos 1 (by decide)).le
  have Z2:0≤moment 2:=(moment_pos 2 (by decide)).le
  have C:|16*g*dressedCore g t s|≤4*G*moment 1:=by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<16)]
    calc
      _≤(16*G)*(moment 1/4):=mul_le_mul (mul_le_mul_of_nonneg_left GG (by norm_num)) (actual_dressed_core_cap _ _ _) (abs_nonneg _) (by positivity)
      _=_:=by ring
  have D:|8*g^2*dressedCoreJet g t s|≤8*G^2*((|t|+|s|)*moment 1+2*moment 2):=by
    rw [abs_mul,abs_of_nonneg (by positivity :0≤8*g^2)]
    have J:g^2≤G^2:=by rw [←sq_abs g];exact pow_le_pow_left₀ (abs_nonneg _) GG _
    exact mul_le_mul (mul_le_mul_of_nonneg_left J (by norm_num)) (dressedCoreJet_bound _ _ _) (abs_nonneg _) (by positivity)
  have A:=actual_main_pair_jet_bound false g t s
  have B:=actual_main_pair_jet_bound true g t s
  unfold KfullJet
  let L:=|t|+|s|
  have X:0≤L:=by positivity
  have Y:|mainPairJet false g t s+mainPairJet true g t s+16*g*dressedCore g t s+8*g^2*dressedCoreJet g t s|≤
      4*L+4*G*moment 1+8*G^2*(L*moment 1+2*moment 2):=by
    have H:=abs_add_le (mainPairJet false g t s) (mainPairJet true g t s)
    have J:=abs_add_le (mainPairJet false g t s+mainPairJet true g t s) (16*g*dressedCore g t s)
    have K:=abs_add_le (mainPairJet false g t s+mainPairJet true g t s+16*g*dressedCore g t s)
      (8*g^2*dressedCoreJet g t s)
    change |mainPairJet false g t s|≤2*L at A
    change |mainPairJet true g t s|≤2*L at B
    change |8*g^2*dressedCoreJet g t s|≤8*G^2*(L*moment 1+2*moment 2) at D
    linarith only [H,J,K,A,B,C,D]
  apply Y.trans
  have P:0≤L*(4*G*moment 1):=by positivity
  have Q:0≤8*G^2*(moment 1+2*L*moment 2):=by positivity
  unfold couplingJetCap
  rw [show 1+|t|+|s|=1+L by unfold L;ring]
  linarith only [P,Q]

#print axioms thermal_abs_square_L1
#print axioms KfullJet_bound
end AdS5CFT4.Perturbative.BES.Cusp
