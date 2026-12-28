import AdS5CFT4.Moduli.LocalizedEnergyUnits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Same-energy small-horizon comparison with S⁵ localization.
Uniform AdS₅-Schwarzschild and independent flat 10d Tangherlini
share the same IIB flux-normalized Newton constants. A local actual
AdS₅×S⁵ branch would require separate existence and controlled
matching; we make that implication explicit rather than claim it. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized
open Real Filter Set
open scoped Topology

def matchScale:ℝ:=315*π/128
def comparisonRadius(x:ℝ):ℝ:=(matchScale*x^2*(1+x^2))^(1/7:ℝ)
def entropyRatio(x:ℝ):ℝ:=entropy10 (comparisonRadius x)/entropy5 x
def ratioPowerConst:ℝ:=(16/(105*π))^7*matchScale^8
theorem matchScale_pos:0<matchScale:=by unfold matchScale;positivity
theorem ratioPowerConst_pos:0<ratioPowerConst:=by unfold ratioPowerConst;positivity [matchScale_pos]
theorem comparisonRadius_pos {x:ℝ}(xp:0<x):0<comparisonRadius x:=by
  unfold comparisonRadius
  exact rpow_pos_of_pos (by positivity [matchScale_pos]) _
theorem comparisonRadius_pow {x:ℝ}(xp:0<x):
    comparisonRadius x^7=matchScale*x^2*(1+x^2):=by
  unfold comparisonRadius
  have h:0≤matchScale*x^2*(1+x^2):=by positivity [matchScale_pos]
  rw [←Real.rpow_natCast,←Real.rpow_mul h]
  norm_num
theorem same_dimensionless_energy {x:ℝ}(xp:0<x):epsilon10 (comparisonRadius x)=epsilon5 x:=by
  unfold epsilon10 epsilon5
  rw [comparisonRadius_pow xp]
  unfold matchScale
  field_simp [pi_ne_zero];ring
theorem entropy5_pos {x:ℝ}(xp:0<x):0<entropy5 x:=by unfold entropy5;positivity
theorem entropy10_pos {y:ℝ}(yp:0<y):0<entropy10 y:=by unfold entropy10;positivity
theorem ratio_pos {x:ℝ}(xp:0<x):0<entropyRatio x:=div_pos (entropy10_pos (comparisonRadius_pos xp)) (entropy5_pos xp)

theorem ratio_exact_power {x:ℝ}(xp:0<x):
    entropyRatio x^7=ratioPowerConst*(1+x^2)^8/x^5:=by
  have e:entropyRatio x^7=(16/(105*π))^7*(comparisonRadius x^7)^8/x^21:=by
    unfold entropyRatio entropy10 entropy5
    field_simp [xp.ne',pi_ne_zero] <;>ring
  rw [e,comparisonRadius_pow xp]
  unfold ratioPowerConst
  field_simp [xp.ne',pi_ne_zero]
theorem ratio_scaled_limit:
    Tendsto (fun x:ℝ=>entropyRatio x^7*x^5) (𝓝[>]0) (𝓝 ratioPowerConst):=by
  have c:Continuous (fun x:ℝ=>ratioPowerConst*(1+x^2)^8):=by fun_prop
  have L:Tendsto (fun x:ℝ=>ratioPowerConst*(1+x^2)^8) (𝓝[>]0) (𝓝 ratioPowerConst):=by
    simpa using c.continuousAt (x:=0).tendsto.mono_left nhdsWithin_le_nhds
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have xp:0<x:=hx
  rw [ratio_exact_power xp]
  field_simp [xp.ne']

theorem comparison_radius_limit:Tendsto comparisonRadius (𝓝[>]0) (𝓝 0):=by
  have c:Continuous comparisonRadius:=by
    unfold comparisonRadius
    exact (continuous_rpow_const (show (0:ℝ)≤1/7 by norm_num)).comp (by fun_prop)
  have e:comparisonRadius 0=0:=by norm_num [comparisonRadius]
  simpa [e] using c.continuousAt (x:=0).tendsto.mono_left nhdsWithin_le_nhds

theorem ratio_power_infty:Tendsto (fun x:ℝ=>entropyRatio x^7) (𝓝[>]0) atTop:=by
  have c:Continuous (fun x:ℝ=>ratioPowerConst*(1+x^2)^8):=by fun_prop
  have L:Tendsto (fun x:ℝ=>ratioPowerConst*(1+x^2)^8) (𝓝[>]0) (𝓝 ratioPowerConst):=by
    simpa using c.continuousAt (x:=0).tendsto.mono_left nhdsWithin_le_nhds
  have h:Tendsto (fun x:ℝ=>x⁻¹^5) (𝓝[>]0) atTop:=
    (tendsto_pow_atTop (show (5:ℕ)≠0 by decide)).comp tendsto_inv_nhdsGT_zero
  have f:=L.pos_mul_atTop ratioPowerConst_pos h
  apply f.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [ratio_exact_power hx,div_eq_mul_inv,inv_pow]
theorem entropy_ratio_infty:Tendsto entropyRatio (𝓝[>]0) atTop:=by
  apply tendsto_atTop.mpr
  intro b
  by_cases bp:0≤b
  · filter_upwards [ratio_power_infty.eventually_gt_atTop (b^7),self_mem_nhdsWithin] with x hx xp
    exact ((pow_lt_pow_iff_left₀ bp (ratio_pos xp).le (by decide:7≠0)).mp hx).le
  · filter_upwards [self_mem_nhdsWithin] with x xp
    exact (lt_of_not_ge bp).le.trans (ratio_pos xp).le

/-- With ε5~(3/4)x², the finite positive invariant
(S₁₀/S₅)^7 ε5^(5/2) establishes the ε^(−5/14) entropy-ratio law,
without assuming a global localized AdS₅×S⁵ branch. -/
theorem epsilon_scaled_limit:
    Tendsto (fun x:ℝ=>entropyRatio x^7*(sqrt (epsilon5 x))^5)
      (𝓝[>]0) (𝓝 (ratioPowerConst*(sqrt (3/4:ℝ))^5)):=by
  have eq {x:ℝ}(xp:0<x):
      entropyRatio x^7*(sqrt (epsilon5 x))^5=
        ratioPowerConst*(1+x^2)^8*(sqrt (3/4*(1+x^2)))^5:=by
    have h:sqrt (epsilon5 x)=x*sqrt (3/4*(1+x^2)):=by
      unfold epsilon5
      rw [show 3/4*x^2*(1+x^2)=x^2*(3/4*(1+x^2)) by ring,sqrt_mul (sq_nonneg _),sqrt_sq xp.le]
    rw [ratio_exact_power xp,h,mul_pow]
    field_simp [xp.ne']
  have c:Continuous (fun x:ℝ=>ratioPowerConst*(1+x^2)^8*(sqrt (3/4*(1+x^2)))^5):=by fun_prop
  have L:Tendsto (fun x:ℝ=>ratioPowerConst*(1+x^2)^8*(sqrt (3/4*(1+x^2)))^5)
      (𝓝[>]0) (𝓝 (ratioPowerConst*(sqrt (3/4:ℝ))^5)):=by
    simpa using c.continuousAt (x:=0).tendsto.mono_left nhdsWithin_le_nhds
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (eq hx).symm

theorem same_physical_energy {L G5 G10 N x:ℝ}(lp:0<L)(np:0<N)(xp:0<x)
    (g5:G5=π*L^3/(2*N^2))(g10:G10=π^4*L^8/(2*N^2)):
    flatMass G10 (L*comparisonRadius x)=AdS5CFT4.Moduli.Global.excessEnergy L G5 (L*x)∧
    entropy G10 (L*comparisonRadius x)/AdS5CFT4.Moduli.Global.areaEntropy G5 (L*x)=entropyRatio x:=by
  have p:=uniform_actual_units lp np xp g5
  have q:=local_actual_units lp np (comparisonRadius_pos xp) g10
  constructor
  · have e:=q.1.trans ((same_dimensionless_energy xp).trans p.1.symm)
    field_simp [lp.ne',np.ne'] at e
    exact e
  · have e1:AdS5CFT4.Moduli.Global.areaEntropy G5 (L*x)=entropy5 x*N^2:=
      (div_eq_iff (pow_ne_zero _ np.ne')).mp p.2
    have e2:entropy G10 (L*comparisonRadius x)=entropy10 (comparisonRadius x)*N^2:=
      (div_eq_iff (pow_ne_zero _ np.ne')).mp q.2
    rw [e1,e2]
    unfold entropyRatio
    field_simp [np.ne',(entropy5_pos xp).ne']

theorem physical_entropy_advantage {L G5 G10 N:ℝ}(lp:0<L)(np:0<N)
    (g5:G5=π*L^3/(2*N^2))(g10:G10=π^4*L^8/(2*N^2)):
    Tendsto (fun x=>entropy G10 (L*comparisonRadius x)/AdS5CFT4.Moduli.Global.areaEntropy G5 (L*x))
      (𝓝[>]0) atTop:=by
  apply entropy_ratio_infty.congr'
  filter_upwards [self_mem_nhdsWithin] with x xp
  exact (same_physical_energy lp np xp g5 g10).2.symm

/-- An actual localized branch at matched energy with a finite positive
relative entropy coefficient in the flat small-horizon asymptotic
would inherit the entropy advantage. Existence and matching remain
explicit hypotheses, not results of the flat-space comparator. -/
theorem conditional_localized_advantage {L G5 G10 N c:ℝ}(lp:0<L)(np:0<N)(cp:0<c)
    (g5:G5=π*L^3/(2*N^2))(g10:G10=π^4*L^8/(2*N^2))
    (actualLocalizedEntropy:ℝ→ℝ)
    (matching:Tendsto (fun x=>actualLocalizedEntropy x/entropy G10 (L*comparisonRadius x)) (𝓝[>]0) (𝓝 c)):
    Tendsto (fun x=>actualLocalizedEntropy x/AdS5CFT4.Moduli.Global.areaEntropy G5 (L*x))
      (𝓝[>]0) atTop:=by
  have p:=physical_entropy_advantage lp np g5 g10
  apply (matching.pos_mul_atTop cp p).congr'
  filter_upwards [self_mem_nhdsWithin] with x xp
  have q:=local_actual_units lp np (comparisonRadius_pos xp) g10
  have s:0<entropy G10 (L*comparisonRadius x):=by
    have e:(entropy G10 (L*comparisonRadius x))=entropy10 (comparisonRadius x)*N^2:=
      (div_eq_iff (pow_ne_zero _ np.ne')).mp q.2
    rw [e];exact mul_pos (entropy10_pos (comparisonRadius_pos xp)) (sq_pos_of_pos np)
  field_simp [s.ne']

#print axioms same_dimensionless_energy
#print axioms epsilon_scaled_limit
#print axioms same_physical_energy
#print axioms physical_entropy_advantage
#print axioms conditional_localized_advantage
end AdS5CFT4.Moduli.Localized
