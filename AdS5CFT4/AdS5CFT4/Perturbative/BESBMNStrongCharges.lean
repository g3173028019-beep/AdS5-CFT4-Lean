import AdS5CFT4.Perturbative.BESAllPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Actual BMN scaling of the full spectral charges at strong coupling:
physical momenta P/g and finite P, not fixed-p giant magnons. The inverse
spectral amplitudes remain inside a uniform disk strictly below one. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Filter Set MagnonRep
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def bmnEnergy(P:ℝ):ℝ:=√(1+4*P^2)
def bmnAmp(P:ℝ):ℝ:=2*P/(1+bmnEnergy P)

theorem gsin_bmn_limit(P:ℝ):Tendsto (fun g:ℝ=>g*sin (P/g)) atTop (𝓝 P):=by
  by_cases Z:P=0
  · subst P; simp
  · have A:Tendsto (fun g:ℝ=>P/g) atTop (𝓝[≠] (0:ℝ)):=by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul P
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
        exact div_ne_zero Z G.ne'
    have B: Tendsto (fun g:ℝ=>sin (P/g)/(P/g)) atTop (𝓝 (1:ℝ)):=
      tendsto_sin_div_nhdsNE_zero.comp A
    have C:=B.const_mul P
    rw [mul_one] at C
    apply C.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
    field_simp [Z,G.ne']

theorem gsin_bmn_bound(P:ℝ){g:ℝ}(G:0<g):|g*sin (P/g)|≤|P|:=by
  rw [abs_mul,abs_of_pos G]
  calc
    _≤g* |P/g|:=mul_le_mul_of_nonneg_left abs_sin_le_abs G.le
    _=_:=by rw [abs_div,abs_of_pos G];field_simp [G.ne']

theorem bmn_energy_limit(P:ℝ):Tendsto (fun g:ℝ=>energy g (P/g)) atTop (𝓝 (bmnEnergy P)):=by
  have A:=((gsin_bmn_limit (P/2)).pow 2).const_mul 16
  have B:=A.const_add 1
  have C:=Real.continuous_sqrt.continuousAt.tendsto.comp B
  convert C using 1
  · funext g
    unfold energy
    change _=√(1+16*(g*sin ((P/2)/g))^2)
    rw [show P/g/2=(P/2)/g by ring]
    ring_nf
  · unfold bmnEnergy
    congr 2
    ring

theorem bmn_amp_limit(P:ℝ):Tendsto (fun g:ℝ=>amplitude g (P/g)) atTop (𝓝 (bmnAmp P)):=by
  have A: Tendsto (fun g:ℝ=>4*(g*sin ((P/2)/g))) atTop (𝓝 (2*P)):=by
    convert (gsin_bmn_limit (P/2)).const_mul 4 using 1
    ring
  have B: Tendsto (fun g:ℝ=>1+energy g (P/g)) atTop (𝓝 (1+bmnEnergy P)):=
    (bmn_energy_limit P).const_add 1
  have C:=A.div B (by unfold bmnEnergy;positivity)
  convert C using 1
  · funext g
    unfold amplitude ρ
    simp only [Pi.div_apply]
    rw [show P/g/2=(P/2)/g by ring]
    ring
  · rfl

theorem bmnAmp_abs(P:ℝ):|bmnAmp P|<1:=by
  have E:0<bmnEnergy P:=by unfold bmnEnergy;positivity
  have H:(bmnEnergy P)^2=1+4*P^2:=by unfold bmnEnergy;exact sq_sqrt (by positivity)
  have J:|2*P|<bmnEnergy P:=by
    rw [←sq_lt_sq₀ (abs_nonneg _) E.le,sq_abs,H]
    nlinarith
  unfold bmnAmp
  rw [abs_div,abs_of_pos (by positivity:0<1+bmnEnergy P),div_lt_iff₀ (by positivity:0<1+bmnEnergy P)]
  linarith

theorem gcharge_bmn_limit(P:ℝ)(n:ℕ):
    Tendsto (fun g:ℝ=>g*chargeReal g (P/g) n) atTop (𝓝 (P*bmnAmp P^(n+1))) :=by
  have A: Tendsto (fun g:ℝ=>amplitude g (P/g)^(n+1)) atTop (𝓝 (bmnAmp P^(n+1))):=(bmn_amp_limit P).pow _
  have B: Tendsto (fun g:ℝ=>2*(g*sin ((((n:ℝ)+1)*P/2)/g))/((n:ℝ)+1)) atTop (𝓝 P):=by
    convert ((gsin_bmn_limit (((n:ℝ)+1)*P/2)).const_mul 2).div_const ((n:ℝ)+1) using 1
    field_simp (disch:=positivity)
    <;>ring
  have C:=B.mul A
  convert C using 1
  funext g
  unfold chargeReal
  rw [show ((n:ℝ)+1)*(P/g/2)=(((n:ℝ)+1)*P/2)/g by ring]
  ring

theorem gcharge_bmn_bound(P:ℝ)(n:ℕ){g R:ℝ}(G:0<g)(A:|amplitude g (P/g)|≤R):
    |g*chargeReal g (P/g) n|≤|P| * R^(n+1):=by
  have R0:0≤R:=(abs_nonneg _).trans A
  have T:|g*chargeReal g (P/g) n|=
    (2* |g*sin ((((n:ℝ)+1)*P/2)/g)|/((n:ℝ)+1))* |amplitude g (P/g)|^(n+1):=by
    unfold chargeReal
    rw [show ((n:ℝ)+1)*(P/g/2)=(((n:ℝ)+1)*P/2)/g by ring]
    simp only [abs_mul,abs_div,abs_pow,abs_of_pos (by norm_num:(0:ℝ)<2),abs_of_pos (by positivity:(0:ℝ)<(n:ℝ)+1)]
    ring
  rw [T]
  have U:2* |g*sin ((((n:ℝ)+1)*P/2)/g)|/((n:ℝ)+1)≤|P|:=by
    have B:=gsin_bmn_bound (((n:ℝ)+1)*P/2) G
    rw [abs_div,abs_mul ((n:ℝ)+1) P,abs_of_pos (by norm_num:(0:ℝ)<2),abs_of_pos (by positivity:(0:ℝ)<(n:ℝ)+1),abs_mul] at B
    rw [abs_mul]
    apply (div_le_iff₀ (by positivity:(0:ℝ)<(n:ℝ)+1)).mpr
    linarith only [B]
  exact mul_le_mul U (pow_le_pow_left₀ (abs_nonneg _) A _) (by positivity) (abs_nonneg _)

#print axioms bmn_amp_limit
#print axioms bmnAmp_abs
#print axioms gcharge_bmn_limit
#print axioms gcharge_bmn_bound
end AdS5CFT4.Perturbative.BES
