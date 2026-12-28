import AdS5CFT4.Moduli.CoulombThresholdMultiplicity
/-! Actual selected finite-color neutral Coulomb scalar pair
spectral dictionary. The independent massive trace coefficient,
vacuum two-particle amplitude, measured phase-space Jacobian and
analytic threshold detection are composed. The Gaussian no-interaction
and invariant free-field normalization inputs are explicit. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open MultiPhoton StaticForce Finset
open scoped BigOperators
def rootMass{N:ℕ}(g:ℝ)(x:Positions N)(r:RootPair N):ℝ:=physicalMass g x r.1.1 r.1.2
theorem actual_root_positive{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N)
 (sep:∀a b:Fin N,a≠b→point x a≠point x b)(r:RootPair N):0<rootMass g x r:=
 physical_root_mass_pos gp x (sep _ _ r.property.ne)
def actualPairSpectrum{N:ℕ}(g:ℝ)(x:Positions N)(c s:ℝ):ℝ:=
 c+∑a:RootPair N,∑b:RootPair N,Complex.normSq (operatorAmplitude a b)*threshold (rootMass g x a) s
theorem actual_spectral_color_read{N:ℕ}(g:ℝ)(x:Positions N)(c s:ℝ):
 actualPairSpectrum g x c s=spectrum (rootMass g x) c s:=by
 unfold actualPairSpectrum spectrum
 congr 1
 apply sum_congr rfl
 intro a _
 simp_rw [actual_color_amplitude,apply_ite Complex.normSq,Complex.normSq_one,Complex.normSq_zero,ite_mul,one_mul,zero_mul]
 simp [eq_comm]
theorem actual_physical_cusp{N:ℕ}(g:ℝ)(x:Positions N)(c:ℝ){S:ℝ}(HS:0<S):
 Filter.Tendsto (fun h:ℝ=>(actualPairSpectrum g x c (S+h)-actualPairSpectrum g x c S)/Real.sqrt h)
  (nhdsWithin 0 (Set.Ioi 0))
  (nhds ((multiplicity (rootMass g x) S:ℝ)/(16*Real.pi^2*Real.sqrt S))):=by
 simp_rw [actual_spectral_color_read]
 exact actual_spectral_cusp _ _ HS
theorem actual_observable_recovers_W_mass{N M:ℕ}{g h:ℝ}(gp:0<g)(hp:0<h)
 (x:Positions N)(y:Positions M)
 (sx:∀a b:Fin N,a≠b→point x a≠point x b)
 (sy:∀a b:Fin M,a≠b→point y a≠point y b)
 (c d:ℝ)(E:∀s>0,actualPairSpectrum g x c s=actualPairSpectrum h y d s):
 massMultiset (rootMass g x)=massMultiset (rootMass h y):=by
 apply recover_mass_multiset (rootMass g x) (rootMass h y)
    (actual_root_positive gp x sx) (actual_root_positive hp y sy) c d
 intro s hs
 simpa only [actual_spectral_color_read] using E s hs
#print axioms actual_spectral_color_read
#print axioms actual_observable_recovers_W_mass
end AdS5CFT4.Moduli.CoulombThreshold
