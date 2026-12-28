import AdS5CFT4.Localization.TorusWilsonDuality
/-! The compact Wilson angles are genuinely 2π-periodic. Within
the free affine winding / plane-wave momentum modes, the integer
charge lattice follows from actual periodic functions rather than
just an assumed label. Full interacting Hilbert quantization and
completeness of a higher-sector spectrum are not claimed. -/
open Real Complex
noncomputable section
namespace AdS5CFT4.Localization.TorusReduction
open CircleWilsonHolonomy

theorem periodic_phase_iff(r:ℝ):
    Function.Periodic (fun t:ℝ↦phase (r*t)) (2*Real.pi) ↔ ∃n:ℤ,r=n:=by
  constructor
  · intro H
    have A:=H 0
    simp only [zero_add,mul_zero] at A
    obtain ⟨n,N⟩:=(phase_equal _ _).mp A
    refine ⟨n,?_⟩
    apply (mul_right_cancel₀ (show 2*Real.pi≠0 by positivity))
    linarith only [N]
  · rintro ⟨n,rfl⟩ t
    change phase ((n:ℝ)*(t+2*Real.pi))=phase ((n:ℝ)*t)
    rw [mul_add,phase_add,show (n:ℝ)*(2*Real.pi)=2*Real.pi*n by ring,phase_period,mul_one]

def windingMode(v w:V2)(z:ℝ):Fin 2→ℂ:=fun i↦phase (v i+w i*z)
theorem winding_mode_quantized(v w:V2):
    Function.Periodic (windingMode v w) (2*Real.pi)↔∃n:Z2,w=realZ n:=by
  constructor
  · intro H
    have E(i:Fin 2):∃n:ℤ,w i=n:=by
      apply (periodic_phase_iff _).mp
      intro t
      have A:=congrFun (H t) i
      change phase (v i+w i*(t+2*Real.pi))=phase (v i+w i*t) at A
      rw [phase_add,phase_add] at A
      exact mul_left_cancel₀ (phase_nonzero _) A
    choose n N using E
    exact ⟨n,funext N⟩
  · rintro ⟨n,rfl⟩ z
    funext i
    unfold windingMode
    rw [phase_add,phase_add]
    exact congrArg (fun q↦phase (v i)*q) ((periodic_phase_iff (realZ n i)).mpr ⟨n i,rfl⟩ z)

def planeWave(p v:V2):ℂ:=phase (dot p v)
def planeAlong(p v:V2)(i:Fin 2)(t:ℝ):ℂ:=planeWave p (Function.update v i t)

theorem plane_quantized(p:V2):
    (∀v:V2,∀i:Fin 2,Function.Periodic (planeAlong p v i) (2*Real.pi))↔
      ∃m:Z2,p=realZ m:=by
  constructor
  · intro H
    have E(i:Fin 2):∃m:ℤ,p i=m:=by
      apply (periodic_phase_iff _).mp
      intro t
      have A:=H 0 i t
      fin_cases i <;>simpa [planeAlong,planeWave,dot] using A
    choose m M using E
    exact ⟨m,funext M⟩
  · rintro ⟨m,rfl⟩ v i t
    unfold planeAlong planeWave dot
    fin_cases i
    · have A:phase (realZ m 0*(t+2*Real.pi))=phase (realZ m 0*t):=
        (periodic_phase_iff (realZ m 0)).mpr ⟨m 0,rfl⟩ t
      simp [phase_add,A]
    · have A:phase (realZ m 1*(t+2*Real.pi))=phase (realZ m 1*t):=
        (periodic_phase_iff (realZ m 1)).mpr ⟨m 1,rfl⟩ t
      simp [phase_add,A]

theorem plane_derivative(p v:V2)(i:Fin 2)(t:ℝ):
    HasDerivAt (planeAlong p v i) (Complex.I*(p i:ℂ)*planeAlong p v i t) t:=by
  have D:HasDerivAt (fun x:ℝ↦dot p (Function.update v i x)) (p i) t:=by
    fin_cases i
    · simpa [dot] using (((hasDerivAt_id' t).const_mul (p 0)).add_const (p 1*v 1))
    · simpa [dot] using (((hasDerivAt_id' t).const_mul (p 1)).const_add (p 0*v 0))
  unfold planeAlong planeWave phase
  simpa [mul_assoc,mul_comm,mul_left_comm] using ((D.ofReal_comp.const_mul Complex.I).cexp)

theorem momentum_eigenmode(m:Z2)(v:V2)(i:Fin 2)(t:ℝ):
    -Complex.I*deriv (planeAlong (realZ m) v i) t=(m i:ℂ)*planeAlong (realZ m) v i t:=by
  rw [(plane_derivative _ _ _ _).deriv,←mul_assoc,←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  simp [realZ]

#print axioms winding_mode_quantized
#print axioms plane_quantized
#print axioms momentum_eigenmode
end AdS5CFT4.Localization.TorusReduction
