import AdS5CFT4.Moduli.D3ShellNoiseScale
/-! Controlled finite-center approximation probability away from the
shell. This upper bound is rigorous for the independent ensemble;
large variance near the shell alone is not a lower bound on typical
fluctuations or a statement about quantum Yang–Mills eigenvalues. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.Shell.Noise
open Real Filter Set MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal BigOperators

theorem sample_memLp(N:ℕ)(u:D3Transverse)(un:‖u‖=1){t:ℝ}(tp:0≤t)(tl:t<1):
    MemLp (sampleMean N t u) 2 (ensemble N):=by
  have H(i:Fin N):MemLp (fun ω:Fin N→FiveSphere=>unitGreen t u (ω i)) 2 (ensemble N):=
    (uniform_memLp u un tp tl).comp_measurePreserving (coordinate_preserves N i)
  have S:MemLp (sampleSum N t u) 2 (ensemble N):=memLp_finsetSum univ (fun i _=>H i)
  exact S.const_mul _

theorem actual_chebyshev(N:ℕ)(Np:0<N){h C R a:ℝ}(Cn:C≠0)(Rp:0<R)(ap:0≤a)(ar:a<R)
    (u:D3Transverse)(un:‖u‖=1){ε:ℝ}(ep:0<ε):
    ensemble N {ω|ε≤|actualRatio N h C R a u ω-1|}≤
      ENNReal.ofReal (noise N (a/R)/ε^2):=by
  have E:actualRatio N h C R a u=sampleMean N (a/R) u:=funext (actual_ratio_eq N Np Cn Rp ap u un)
  have H:MemLp (actualRatio N h C R a u) 2 (ensemble N):=by
    rw [E]
    exact sample_memLp N u un (div_nonneg ap Rp.le) ((div_lt_one Rp).mpr ar)
  have q:=meas_ge_le_variance_div_sq H ep
  rw [(actual_ratio_variance N Np Cn Rp ap ar u un).1,(actual_ratio_variance N Np Cn Rp ap ar u un).2] at q
  exact q

theorem near_shell_probability_bound(N:ℕ)(Np:0<N){h C R a:ℝ}
    (Cn:C≠0)(Rp:0<R)(ap:0≤a)(ar:a<R)(close:1/2≤(a/R)^2)
    (u:D3Transverse)(un:‖u‖=1){ε:ℝ}(ep:0<ε):
    ensemble N {ω|ε≤|actualRatio N h C R a u ω-1|}≤
      ENNReal.ofReal (1/(shellScale N (a/R)*ε^2)):=by
  apply (actual_chebyshev N Np Cn Rp ap ar u un ep).trans
  apply ENNReal.ofReal_le_ofReal
  have H:noise N (a/R)≤1/shellScale N (a/R):=
    (near_shell_variance_bounds Np (div_nonneg ap Rp.le) ((div_lt_one Rp).mpr ar) close).2
  calc
    _≤(1/shellScale N (a/R))/ε^2:=div_le_div_of_nonneg_right H (sq_nonneg _)
    _=_:=by ring

#print axioms actual_chebyshev
#print axioms near_shell_probability_bound
end AdS5CFT4.Moduli.Multi.Shell.Noise
