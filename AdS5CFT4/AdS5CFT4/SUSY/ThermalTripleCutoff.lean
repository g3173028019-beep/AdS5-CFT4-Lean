import AdS5CFT4.SUSY.ThermalTripleTrace
/-! Actual finite thermal traces converge to the complex three-point
cyclic series for arbitrary matched finite cutoffs. The usual physical
cutoff partition also tends to the full positive reference partition;
normalization does not require an infinite unsmeared trace. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalTriple
open BigOperators Matrix Finset Filter NormedSpace Complex
open scoped Topology Matrix.Norms.Operator

def cutZ(d:Data)(s:Finset ℕ):ℝ:=∑i∈s,Real.exp (-d.beta*d.energy i)

theorem actual_cut_partition(d:Data)(s:Finset ℕ):
    Matrix.trace (exp ((-d.beta:ℝ) • energyCut d s))=(cutZ d s:ℂ):=by
  have E:=actual_cut_exp d s ((-d.beta:ℝ):ℂ)
  change exp ((-d.beta:ℝ) • energyCut d s)=_ at E
  rw [E,Matrix.trace_diagonal,cutZ]
  have G(i:↥s):Complex.exp ((-d.beta:ℝ)*(d.energy i:ℂ))=(Real.exp (-d.beta*d.energy i):ℂ):=by
    rw [←Complex.ofReal_mul,←Complex.ofReal_exp]
  simp_rw [G]
  rw [←Complex.ofReal_sum]
  congr 1
  exact (Finset.sum_subtype s (fun i=>Iff.rfl) (fun i=>Real.exp (-d.beta*d.energy i))).symm

def normalizedTrace(d:Data)(s:Finset ℕ)(t u:ℝ):ℂ:=literalTrace d s t u/(cutZ d s:ℂ)

theorem actual_cutoff_limit(d:Data)(t u:ℝ):
    Tendsto (fun s:Finset ℕ=>physicalTrace d s t u) atTop (𝓝 (correlator d t u)):=by
  have H:Summable (fun p=>cell d p t u):=(actual_correlator_abs d t u).of_norm
  have E:=H.hasSum.comp finite_triple_cofinal
  simpa only [Function.comp_def,actual_trace_read,correlator] using E

theorem actual_normalized_cutoff_limit(d:Data)(t u:ℝ):
    Tendsto (fun s:Finset ℕ=>normalizedTrace d s t u) atTop (𝓝 (correlator d t u)):=by
  have X:=actual_cutoff_limit d t u
  have Z:Tendsto (fun s:Finset ℕ=>(cutZ d s:ℂ)) atTop (𝓝 (partition d:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp d.finiteZ.hasSum
  have Q:(partition d:ℂ)≠0:=by exact_mod_cast (partition_pos d).ne'
  have Y: Tendsto (fun s:Finset ℕ=>physicalTrace d s t u*(partition d:ℂ)/(cutZ d s:ℂ))
      atTop (𝓝 (correlator d t u*(partition d:ℂ)/(partition d:ℂ))):=
    (X.mul_const _).div Z Q
  rw [mul_div_cancel_right₀ _ Q] at Y
  apply Y.congr
  intro s
  unfold normalizedTrace physicalTrace
  rw [div_mul_cancel₀ _ Q]

#print axioms actual_cut_partition
#print axioms actual_cutoff_limit
#print axioms actual_normalized_cutoff_limit
end AdS5CFT4.SUSY.ThermalTriple
