import AdS5CFT4.Moduli.CoulombDecayKinematics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Literal massive momentum-conserving rest-frame phase space.
Standard invariant measure d³p/((2π)^3 2E) and momentum-delta
normalization are the tree scattering input. The remaining energy
measure is computed from true positive momentum bins and its
Jacobian, not from a postulated phase factor. -/
noncomputable section
namespace AdS5CFT4.Moduli.StaticForce
open Real Set MeasureTheory Filter
open scoped Topology

def radialWeight(m n p:ℝ):ℝ:=p^2/(4*energy m p*energy n p)

def phaseBin(m n p:ℝ):ℝ:=(2*π)^((-2):ℤ)*
  (∫ _ :ℝ in 0..2*π,(1:ℝ))*(∫ θ:ℝ in 0..π,sin θ)*
  (∫ q:ℝ in 0..p,radialWeight m n q)

theorem phaseBin_normalized(m n p:ℝ):
    phaseBin m n p=1/π*(∫ q:ℝ in 0..p,radialWeight m n q):=by
  unfold phaseBin
  rw [integral_sin]
  simp only [intervalIntegral.integral_const,cos_zero,cos_pi,sub_neg_eq_add,sub_zero,
    smul_eq_mul,mul_one]
  norm_num
  field_simp [pi_ne_zero] <;>simp

theorem radial_continuous {m n:ℝ}(mp:0<m)(np:0<n):Continuous (radialWeight m n):=by
  unfold radialWeight
  have H:Continuous (fun p:ℝ=>4*energy m p*energy n p):=by unfold energy;fun_prop
  exact (continuous_id.pow 2).div H (fun p=>
    (mul_pos (mul_pos (by norm_num:0<(4:ℝ)) (energy_pos mp p)) (energy_pos np p)).ne')

theorem phaseBin_jet {m n:ℝ}(mp:0<m)(np:0<n)(p:ℝ):
    HasDerivAt (phaseBin m n) (1/π*radialWeight m n p) p:=by
  rw [show phaseBin m n = fun p=>1/π*(∫ q:ℝ in 0..p,radialWeight m n q) from funext (phaseBin_normalized m n)]
  have H:=radial_continuous mp np
  exact (intervalIntegral.integral_hasDerivAt_right (H.intervalIntegrable _ _)
    H.stronglyMeasurable.stronglyMeasurableAtFilter H.continuousAt).const_mul (1/π)

theorem energy_jet {m:ℝ}(mp:0<m)(p:ℝ):
    HasDerivAt (energy m) (p/energy m p) p:=by
  have P:0<m^2+p^2:=add_pos_of_pos_of_nonneg (sq_pos_of_pos mp) (sq_nonneg _)
  have h:=((hasDerivAt_pow 2 p).const_add (m^2)).sqrt P.ne'
  apply h.congr_deriv
  unfold energy
  norm_num
  field_simp [(sqrt_pos.mpr P).ne'] <;>ring

theorem total_energy_jet {m n:ℝ}(mp:0<m)(np:0<n)(p:ℝ):
    HasDerivAt (totalEnergy m n) (p/(energy m p)+p/(energy n p)) p:=
  (energy_jet mp p).add (energy_jet np p)

/-- Density with respect to the total conserved rest energy, on the
positive-momentum branch of the original bin measure. -/
def density(m n p:ℝ):ℝ:=deriv (phaseBin m n) p/deriv (totalEnergy m n) p

theorem actual_density {m n:ℝ}(mp:0<m)(np:0<n){p:ℝ}(pp:0<p):
    density m n p=p/(4*π*totalEnergy m n p):=by
  rw [density,(phaseBin_jet mp np p).deriv,(total_energy_jet mp np p).deriv]
  unfold radialWeight totalEnergy
  have P:=energy_pos mp p
  have Q:=energy_pos np p
  have S:0<energy m p+energy n p:=add_pos P Q
  have R:0<p/energy m p+p/energy n p:=add_pos (div_pos pp P) (div_pos pp Q)
  field_simp [pi_ne_zero,P.ne',Q.ne',S.ne',R.ne',pp.ne'] <;>ring

theorem zero_threshold_density {m n:ℝ}(mp:0<m)(np:0<n):
    Tendsto (density m n) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have H:Continuous (fun p:ℝ=>p/(4*π*totalEnergy m n p)):=by
    have D:Continuous (fun p:ℝ=>4*π*totalEnergy m n p):=by unfold totalEnergy energy;fun_prop
    exact continuous_id.div D (fun p=>
      (mul_pos (mul_pos (by norm_num:0<(4:ℝ)) pi_pos)
        (add_pos (energy_pos mp p) (energy_pos np p))).ne')
  have T:Tendsto (fun p:ℝ=>p/(4*π*totalEnergy m n p)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have K:=H.continuousAt (x:=(0:ℝ))
    have J:Tendsto (fun p:ℝ=>p/(4*π*totalEnergy m n p)) (𝓝 (0:ℝ)) (𝓝 0):=by
      simpa [ContinuousAt] using K
    exact J.mono_left nhdsWithin_le_nhds
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with p pp
  exact (actual_density mp np pp).symm

#print axioms phaseBin_jet
#print axioms actual_density
#print axioms zero_threshold_density
end AdS5CFT4.Moduli.StaticForce
