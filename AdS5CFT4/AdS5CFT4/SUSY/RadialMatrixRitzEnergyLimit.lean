import AdS5CFT4.SUSY.RadialMatrixVariationalValue

/-! Under a real isolated gap above the first k+1
independently measurable source overlaps, the actual
finite-radius variational energy converges to the kth
physical energy. The explicit error uses the genuine
summable transformed-source reference mass. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialMatrix
open Real Filter Set
open scoped Topology

theorem actual_ritz_energy_limit {m k:ℕ}(d:Spectrum m)(S:separates d)
    (B:(Fin (k+1)→ℝ)→ₗ[ℝ](Fin m→ℝ))(A:lowRightInverse d B)
    (gap:d.energy k<d.energy (k+1)){h:ℝ}(H:0<h):
    Tendsto (fun t=>ritzEnergy d t h k) atTop (𝓝 (d.energy k)):=by
  have E:Tendsto (fun t:ℝ=>exp (-t*(d.energy (k+1)-d.energy k))) atTop (𝓝 0):=by
    apply tendsto_exp_atBot.comp
    have D:(-(d.energy (k+1)-d.energy k))<0:=by linarith
    simpa only [id_eq,neg_mul,mul_neg,mul_comm] using tendsto_id.const_mul_atTop_of_neg D
  have U:Tendsto (fun t=>tailFactor (trialSpectrum d B) t) atTop (𝓝 0):=by
    change Tendsto (fun t:ℝ=>(∑'n,rowNorm (trialSpectrum d B) n)*exp (-t*(d.energy (k+1)-d.energy k))) atTop (𝓝 0)
    simpa only [mul_zero] using E.const_mul (∑'n,rowNorm (trialSpectrum d B) n)
  have V:Tendsto (fun t=>1+tailFactor (trialSpectrum d B) t) atTop (𝓝 1):=by
    simpa using U.const_add 1
  have Y:= (continuousAt_log one_ne_zero).tendsto.comp V
  have Z:Tendsto (fun t=>log (1+tailFactor (trialSpectrum d B) t)/h) atTop (𝓝 0):=by
    simpa only [Function.comp_apply,log_one,zero_div] using Y.div_const h
  have X:Tendsto (fun t=>ritzEnergy d t h k-d.energy k) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Z
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t T
      exact (actual_ritz_energy_error d S B A T H).1
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t T
      exact (actual_ritz_energy_error d S B A T H).2
  have J:=X.add_const (d.energy k)
  simpa using J

#print axioms actual_ritz_energy_limit
end AdS5CFT4.SUSY.RadialMatrix
