import AdS5CFT4.Moduli.CoulombThresholdProbeDispersion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce MultiPhoton Real Filter Set Finset
open scoped Topology BigOperators
lemma mass_heat_gap{m:ℝ}(mp:0<m):
 Tendsto (fun a:ℝ=>exp (-m^2/a^2)/a^5) (𝓝[>]0) (𝓝 0):=by
 have U:Tendsto (fun a:ℝ=>(a⁻¹)^2) (𝓝[>]0) atTop:=
  (tendsto_pow_atTop (by decide:(2:ℕ)≠0)).comp tendsto_inv_nhdsGT_zero
 have L:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5/2:ℝ) (m^2) (by positivity)).comp U
 apply L.congr'
 filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with a ha
 have ap:0<a:=ha
 change ((a⁻¹)^2)^(5/2:ℝ)*exp (-(m^2)*(a⁻¹)^2)=exp (-m^2/a^2)/a^5
 have A:((a⁻¹)^2)^(5/2:ℝ)=(a⁻¹)^5:=by
  rw [←Real.rpow_natCast_mul (inv_nonneg.mpr ap.le)]
  have E:(2:ℝ)*(5/2)=5:=by norm_num
  norm_num only [Nat.cast_ofNat]
  simpa using Real.rpow_natCast (a⁻¹) 5
 have B:-(m^2)*(a⁻¹)^2= -m^2/a^2:=by field_simp [ap.ne'] <;>ring
 rw [A,B,div_eq_mul_inv,inv_pow]
 ring
def finiteProbeHeat{N:ℕ}(g:ℝ)(x:Positions (N+1))(a:ℝ):ℝ:=∑j:Fin N,exp (-(probeMass g x j)^2/a^2)
theorem finite_heat_no_power_tail{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))
 (sep:∀a:Fin N,rootD x (probePairIndex a)≠0):
 Tendsto (fun a:ℝ=>finiteProbeHeat g x a/a^5) (𝓝[>]0) (𝓝 0):=by
 have J:=finite_uv_limit (univ:Finset (Fin N))
  (fun j a=>exp (-(probeMass g x j)^2/a^2)/a^5)
  (fun _=>0) (fun j _=>mass_heat_gap (actual_probe_mass_pos gp x sep j))
 simp only [sum_const_zero] at J
 apply J.congr
 intro a
 unfold finiteProbeHeat
 rw [sum_div]
#print axioms finite_heat_no_power_tail
end AdS5CFT4.Moduli.CoulombThreshold
