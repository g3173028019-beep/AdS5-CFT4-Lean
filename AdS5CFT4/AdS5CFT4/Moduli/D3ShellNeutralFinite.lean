import AdS5CFT4.Moduli.D3ShellNeutralHaar
/-! Bind the measured angular integrand to the actual two-colour
neutral quadratic singlet source and its five physical Gaussian
transverse-pair amplitudes. -/
noncomputable section
namespace AdS5CFT4.Moduli.ShellNeutral
open Real Finset MultiPhoton StaticForce
open AdS5CFT4.Moduli.Multi.Shell AdS5CFT4.Moduli.Multi.Shell.Mass CoulombThreshold
open scoped BigOperators

def twoRoot:RootPair 2:=⟨(0,1),by decide⟩

theorem twoRoot_unique(r:RootPair 2):r=twoRoot:=by
 obtain ⟨⟨i,j⟩,h⟩:=r
 change i.val<j.val at h
 have I:i=0:=by apply Fin.ext;omega
 have J:j=1:=by apply Fin.ext;omega
 subst i
 subst j
 rfl

def canonTwo(g v:ℝ)(u ω:FiveSphere):Positions 2:=fun i I=>shellPositions v u ω i I/g

theorem actual_two_root_mass {g:ℝ}(gp:0<g)(v:ℝ)(u ω:FiveSphere):
 CoulombThreshold.rootMass g (canonTwo g v u ω) twoRoot=wMass v u ω:=by
 unfold CoulombThreshold.rootMass physicalMass wMass
 have E:(fun i I=>g*canonTwo g v u ω i I)=shellPositions v u ω:=by
  funext i I
  unfold canonTwo
  field_simp [gp.ne']
 rw [E]
 rfl

theorem actual_two_neutral_spectrum {g:ℝ}(gp:0<g)(v a c:ℝ)(u ω:FiveSphere)
 (B:RootPair 2→FullScalarFrame):
 singletSpectrum g (canonTwo g v u ω) B c (4*a^2)-c =
    5*threshold (wMass v u ω) (4*a^2):=by
 rw [actual_singlet_spectrum]
 rw [sum_eq_single twoRoot]
 · rw [actual_two_root_mass gp]
   ring
 · intro r _ hr
   exact (hr (twoRoot_unique r)).elim
 · simp

#print axioms actual_two_root_mass
#print axioms actual_two_neutral_spectrum
end AdS5CFT4.Moduli.ShellNeutral
