import AdS5CFT4.Perturbative.PPWaveTranslation
import AdS5CFT4.Perturbative.ThreeBMNSpectrum
import AdS5CFT4.Perturbative.ThreeBMNCluster

/-! # Six real Fourier coordinates, three traveling quanta and level matching

Each of three distinct nonzero absolute Fourier modes contributes its canonical
cosine/sine pair. On their joint measured six-variable Bargmann space, summing
the vacuum-subtracted squared quadratures gives the three-string-quantum
energy; the sum of their actual Noether rotation charges gives zero for signed
momenta which sum to zero. No assignment of momentum to a standing wave.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.PPWave.ThreeFock
open Matrix MvPolynomial Complex Filter
open AdS5CFT4.Protected.Gaussian (inner self_pos)
open scoped Topology BigOperators
set_option linter.unusedSimpArgs false
abbrev Site := Fin 3 × Bool
abbrev States := MvPolynomial Site ℂ

def q (j : Site) (p : States) := X j*p+pderiv j p
def k (j : Site) (p : States) := C I*(X j*p-pderiv j p)
def osc (j : Site) (w : ℂ) (p : States) := C (w/4)*(k j (k j p)+q j (q j p))-C (w/2)*p
def euler (i : Fin 3) (p : States) := X (i,false)*pderiv (i,false) p+X (i,true)*pderiv (i,true) p
def rotateK (i : Fin 3) (p : States) := C I*(X (i,false)*pderiv (i,true) p-X (i,true)*pderiv (i,false) p)
def signC (m : ℤ) : ℂ := if m<0 then -1 else 1
def particle (j : Fin 3) (m : ℤ) : States := X (j,false)-C (I*signC m)*X (j,true)
def state (m : Fin 3 → ℤ) := particle 0 (m 0)*particle 1 (m 1)*particle 2 (m 2)
def energy (w : Fin 3 → ℝ) (p : States) := ∑ i,(osc (i,false) (w i) p+osc (i,true) (w i) p)
def momentum (m : Fin 3→ℤ) (p : States) := ∑ i,C ((m i).natAbs:ℂ)*rotateK i p

theorem normal (j : Site) (w : ℂ) (p : States) : osc j w p=C w*(X j*pderiv j p) := by
  have i₂ : (C I : States)^2= -1 := by rw [←map_pow,Complex.I_sq];simp
  have square : k j (k j p)+q j (q j p)=4*(X j*pderiv j p)+2*p := by
    simp only [k,q,pderiv_C_mul,pderiv_mul,pderiv_C,map_sub,map_add,pderiv_X_self,one_mul]
    ring_nf
    simp only [i₂];ring
  rw [osc,square]
  have h4 : (4:States)*C (w/4)=C w := by rw [←map_ofNat (C:ℂ→+*States) 4,←map_mul];congr 1;ring
  have h2 : (2:States)*C (w/4)=C (w/2) := by rw [←map_ofNat (C:ℂ→+*States) 2,←map_mul];congr 1;ring
  linear_combination (X j*pderiv j p)*h4+p*h2

theorem euler_mult (i : Fin 3) (p t : States) : euler i (p*t)=euler i p*t+p*euler i t := by
  simp [euler,pderiv_mul];ring
theorem rot_mult (i : Fin 3) (p t : States) : rotateK i (p*t)=rotateK i p*t+p*rotateK i t := by
  simp [rotateK,pderiv_mul];ring

theorem number_particle (i j : Fin 3) (m : ℤ) :
    euler i (particle j m)=if i=j then particle j m else 0 := by
  by_cases h : i=j
  · subst j
    simp [euler,particle,pderiv_C_mul];ring
  · simp [euler,particle,pderiv_C_mul,pderiv_X,Ne.symm h,h]

theorem momentum_particle (i j : Fin 3) (m : ℤ) :
    rotateK i (particle j m)=if i=j then C (signC m)*particle j m else 0 := by
  by_cases h : i=j
  · subst j
    have z : (C I : States)^2= -1 := by rw [←map_pow,Complex.I_sq];simp
    by_cases hm : m<0 <;> simp [rotateK,particle,pderiv_C_mul,signC,hm] <;>
      ring_nf <;> simp [z] <;> ring
  · simp [rotateK,particle,pderiv_C_mul,pderiv_X,Ne.symm h,h]

theorem mode_number (i : Fin 3) (m : Fin 3→ℤ) : euler i (state m)=state m := by
  fin_cases i <;> simp [state,euler_mult,number_particle]
theorem mode_momentum (i : Fin 3) (m : Fin 3→ℤ) : rotateK i (state m)=C (signC (m i))*state m := by
  fin_cases i <;> simp [state,rot_mult,momentum_particle] <;> ring

theorem exact_energy (w : Fin 3→ℝ) (m : Fin 3→ℤ) :
    energy w (state m)=C ((∑ i,w i : ℝ):ℂ)*state m := by
  have each (i : Fin 3) : osc (i,false) (w i) (state m)+osc (i,true) (w i) (state m)=C (w i:ℂ)*state m := by
    rw [normal,normal,←mul_add]
    change C (w i:ℂ)*euler i (state m)=_
    rw [mode_number]
  simp only [energy,each,←Finset.sum_mul,←map_sum,Complex.ofReal_sum]

theorem signed_abs (m : ℤ) : (m.natAbs:ℂ)*signC m=(m:ℂ) := by
  cases m <;> simp [signC]

theorem exact_momentum (m : Fin 3→ℤ) : momentum m (state m)=C ((∑ i,m i : ℤ):ℂ)*state m := by
  simp only [momentum,mode_momentum,←mul_assoc,←map_mul,signed_abs,←Finset.sum_mul,←map_sum,Int.cast_sum]

theorem actual_state_nonzero (m : Fin 3→ℤ) : state m≠0 := by
  intro h
  have e:=congrArg (MvPolynomial.eval (fun j : Site=>if j.2 then (0:ℂ) else 1)) h
  simp [state,particle] at e

def measured (w : Fin 3→ℝ) (m : Fin 3→ℤ) : ℝ := (inner (state m) (energy w (state m))).re/(inner (state m) (state m)).re
theorem measured_energy (w : Fin 3→ℝ) (m : Fin 3→ℤ) : measured w m=∑ i,w i := by
  rw [measured,exact_energy,gram_scalar_right,Complex.re_ofReal_mul]
  exact mul_div_cancel_right₀ _ (self_pos _ (actual_state_nonzero _)).ne'

end AdS5CFT4.Perturbative.PPWave.ThreeFock
#print axioms AdS5CFT4.Perturbative.PPWave.ThreeFock.measured_energy
#print axioms AdS5CFT4.Perturbative.PPWave.ThreeFock.exact_momentum
