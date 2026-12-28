import AdS5CFT4.Moduli.CoulombThresholdFiniteRead
/-! The actual SO(6) singlet scalar trace ∑_I Tr X_I² has precisely
five physical scalar-pair polarizations per separated color root.
This removes the need for a common spectator axis. At Gaussian leading
order the massless Cartan constant can be retained independently. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce MultiPhoton Matrix Complex Real Finset
open scoped BigOperators
def singletTrace{N:ℕ}(d:Fin 6→Fin N→ℝ)(B:RootPair N→FullScalarFrame)
 (W:RootPair N→Fin 5→ℂ):ℂ:=
 ∑I:Fin 6,(trueFields d B W I*trueFields d B W I).trace
theorem actual_singlet_trace{N:ℕ}(d:Fin 6→Fin N→ℝ)(B:RootPair N→FullScalarFrame)
 (W:RootPair N→Fin 5→ℂ):
 singletTrace d B W=(∑I:Fin 6,∑a:Fin N,(d I a:ℂ)^2)+
   ∑I:Fin 6,∑r:RootPair N,(‖modeValue B W I r‖^2:ℝ):=by
 unfold singletTrace trueFields
 simp_rw [actual_scalar_trace,sum_add_distrib]
 rw [Complex.ofReal_sum]
def singletFlavorAmplitude(b:FullScalarFrame)(i j:Fin 5):ℂ:=
 ∑I:Fin 6,flavorAmplitude b (basisProbe I) i j
theorem actual_singlet_flavor(b:FullScalarFrame)(i j:Fin 5):
 singletFlavorAmplitude b i j=if i=j then 1 else 0:=by
 unfold singletFlavorAmplitude
 simp only [actual_flavor_coefficient,coefficient,probe_dot,←Complex.ofReal_mul,←Complex.ofReal_sum]
 have H:=mode_orthonormal b i j
 unfold dot at H
 rw [H]
 by_cases E:i=j <;>simp [E]
def singletAmp{N:ℕ}(B:RootPair N→FullScalarFrame)(a b:RootPair N)(i j:Fin 5):ℂ:=
 ∑I:Fin 6,rootPolarAmplitude B (basisProbe I) a b i j
theorem actual_singlet_amplitude{N:ℕ}(B:RootPair N→FullScalarFrame)(a b:RootPair N)(i j:Fin 5):
 singletAmp B a b i j=if a=b∧i=j then 1 else 0:=by
 unfold singletAmp
 by_cases E:a=b
 · subst b
   simp only [actual_polar_color,if_true,true_and]
   exact actual_singlet_flavor _ _ _
 · simp [actual_polar_color,E]
theorem actual_singlet_inclusive(b:FullScalarFrame):
 (∑i:Fin 5,∑j:Fin 5,Complex.normSq (singletFlavorAmplitude b i j))=5:=by
 simp_rw [actual_singlet_flavor,apply_ite Complex.normSq,Complex.normSq_one,Complex.normSq_zero]
 simp
def singletSpectrum{N:ℕ}(g:ℝ)(x:Positions N)(B:RootPair N→FullScalarFrame)(c s:ℝ):ℝ:=
 c+∑a:RootPair N,∑b:RootPair N,∑i:Fin 5,∑j:Fin 5,
  Complex.normSq (singletAmp B a b i j)*threshold (rootMass g x a) s
theorem actual_singlet_spectrum{N:ℕ}(g:ℝ)(x:Positions N)(B:RootPair N→FullScalarFrame)(c s:ℝ):
 singletSpectrum g x B c s=c+5*∑r:RootPair N,threshold (rootMass g x r) s:=by
 unfold singletSpectrum
 congr 1
 rw [mul_sum]
 apply sum_congr rfl;intro a _
 rw [sum_eq_single a]
 · simp only [actual_singlet_amplitude,true_and,if_true,apply_ite Complex.normSq,Complex.normSq_one,Complex.normSq_zero,←sum_mul]
   have E:(∑i:Fin 5,∑j:Fin 5,if i=j then (1:ℝ) else 0)=5:=by simp
   rw [E]
 · intro b _ h;simp [actual_singlet_amplitude,h.symm]
 · intro h;exact (h (mem_univ a)).elim
theorem actual_singlet_mass_multiset{N M:ℕ}{g h:ℝ}(gp:0<g)(hp:0<h)(x:Positions N)(y:Positions M)
 (sx:∀r:RootPair N,rootD x r≠0)(sy:∀r:RootPair M,rootD y r≠0)
 (B:RootPair N→FullScalarFrame)(C:RootPair M→FullScalarFrame)(c d:ℝ)
 (E:∀s>0,singletSpectrum g x B c s=singletSpectrum h y C d s):
 massMultiset (rootMass g x)=massMultiset (rootMass h y):=by
 have P(r:RootPair N):0<rootMass g x r:=by
  unfold rootMass
  rw [physical_mass_exact gp]
  exact mul_pos gp (sqrt_pos.mpr (mass_pos (sx r)))
 have Q(r:RootPair M):0<rootMass h y r:=by
  unfold rootMass
  rw [physical_mass_exact hp]
  exact mul_pos hp (sqrt_pos.mpr (mass_pos (sy r)))
 apply recover_mass_multiset _ _ P Q (c/5) (d/5)
 intro s HS
 have H:=E s HS
 rw [actual_singlet_spectrum,actual_singlet_spectrum] at H
 unfold spectrum
 linarith only [H]
#print axioms actual_singlet_flavor
#print axioms actual_singlet_spectrum
#print axioms actual_singlet_mass_multiset
end AdS5CFT4.Moduli.CoulombThreshold
