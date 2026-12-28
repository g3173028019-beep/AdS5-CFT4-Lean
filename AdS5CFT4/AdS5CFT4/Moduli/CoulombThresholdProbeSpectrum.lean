import AdS5CFT4.Moduli.CoulombThresholdProbeTrace
import AdS5CFT4.Moduli.CoulombThresholdInverseMoment
/-! Selected probe-to-source neutral singlet pair spectrum of the
literal mixed color trace. The probe background projector is held
fixed in the Gaussian expansion; source-source channels are absent. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce MultiPhoton Real MeasureTheory Finset
open scoped BigOperators
def probeMass{N:ℕ}(g:ℝ)(x:Positions (N+1))(i:Fin N):ℝ:=rootMass g x (probePairIndex i)
def probeAmp{N:ℕ}(B:RootPair (N+1)→FullScalarFrame)(a b:Fin N)(i j:Fin 5):ℂ:=
 ∑r:Fin N,if a=r∧b=r then singletFlavorAmplitude (B (probePairIndex r)) i j else 0
theorem actual_probe_amplitude{N:ℕ}(B:RootPair (N+1)→FullScalarFrame)(a b:Fin N)(i j:Fin 5):
 probeAmp B a b i j=if a=b∧i=j then 1 else 0:=by
 unfold probeAmp
 by_cases H:a=b
 · subst b
   rw [sum_eq_single a]
   · simp [actual_singlet_flavor]
   · intro r _ h;simp [h,Ne.symm h]
   · intro E;exact (E (mem_univ a)).elim
 · simp [show ∀r:Fin N,¬(a=r∧b=r) from fun r E=>H (E.1.trans E.2.symm),H]
def probeSpectrum{N:ℕ}(g:ℝ)(x:Positions (N+1))(B:RootPair (N+1)→FullScalarFrame)(s:ℝ):ℝ:=
 ∑a:Fin N,∑b:Fin N,∑i:Fin 5,∑j:Fin 5,
  Complex.normSq (probeAmp B a b i j)*threshold (probeMass g x a) s
theorem actual_probe_spectrum{N:ℕ}(g:ℝ)(x:Positions (N+1))(B:RootPair (N+1)→FullScalarFrame)(s:ℝ):
 probeSpectrum g x B s=5*∑a:Fin N,threshold (probeMass g x a) s:=by
 unfold probeSpectrum
 rw [mul_sum]
 apply sum_congr rfl
 intro a _
 rw [sum_eq_single a]
 · simp only [actual_probe_amplitude,true_and,apply_ite Complex.normSq,Complex.normSq_one,Complex.normSq_zero,←sum_mul]
   have E:(∑i:Fin 5,∑j:Fin 5,if i=j then (1:ℝ) else 0)=5:=by simp
   rw [E]
 · intro b _ h;simp [actual_probe_amplitude,h.symm]
 · intro H;exact (H (mem_univ a)).elim
def probeInverseMoment{N:ℕ}(g:ℝ)(x:Positions (N+1))(B:RootPair (N+1)→FullScalarFrame):ℝ:=
 ∫s:ℝ,probeSpectrum g x B s/s^3
theorem actual_probe_mass_pos{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))
 (sep:∀a:Fin N,rootD x (probePairIndex a)≠0)(a:Fin N):0<probeMass g x a:=by
 unfold probeMass rootMass
 rw [physical_mass_exact gp]
 exact mul_pos gp (sqrt_pos.mpr (mass_pos (sep a)))
theorem actual_probe_inverse_moment{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))
 (sep:∀a:Fin N,rootD x (probePairIndex a)≠0)(B:RootPair (N+1)→FullScalarFrame):
 Integrable (fun s:ℝ=>probeSpectrum g x B s/s^3) ∧
 probeInverseMoment g x B=∑a:Fin N,1/(192*π^2*(probeMass g x a)^4):=by
 have A(a:Fin N):Integrable (inverseSpectralIntegrand (probeMass g x a)) ∧
  (∫s:ℝ,inverseSpectralIntegrand (probeMass g x a) s)=1/(960*π^2*(probeMass g x a)^4):=
  actual_inverse_spectral_moment (actual_probe_mass_pos gp x sep a)
 have E:(fun s:ℝ=>probeSpectrum g x B s/s^3)=
   fun s:ℝ=>∑a:Fin N,5*inverseSpectralIntegrand (probeMass g x a) s:=by
  funext s
  rw [actual_probe_spectrum,mul_sum,sum_div]
  apply sum_congr rfl;intro a _
  unfold inverseSpectralIntegrand
  ring
 refine ⟨?_,?_⟩
 · rw [E]
   exact integrable_finsetSum univ (fun a _=>(A a).1.const_mul _)
 · unfold probeInverseMoment
   rw [E,integral_finsetSum univ (fun a _=>(A a).1.const_mul _)]
   apply sum_congr rfl;intro a _
   rw [integral_const_mul,(A a).2]
   ring
#print axioms actual_probe_spectrum
#print axioms actual_probe_inverse_moment
end AdS5CFT4.Moduli.CoulombThreshold
