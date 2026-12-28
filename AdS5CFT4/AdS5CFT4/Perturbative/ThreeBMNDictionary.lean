import AdS5CFT4.Perturbative.PPWaveThreeFock
import AdS5CFT4.Perturbative.PPWaveFourierCross

/-! # Measured gauge/string three-oscillator BMN dictionary

At distinct nonzero signed Fourier modes summing to zero, the physical
one-loop coefficient from the interacting finite-chain Bethe solution tends
to the first derivative of the measured, level-matched three-quantum string
energy on the independent free pp-wave background. -/
noncomputable section
namespace AdS5CFT4.Perturbative.PPWave.ThreeFock
open Complex Filter Matrix MvPolynomial
open ThreeMagnon ThreeMagnon.BMN3
open scoped Topology BigOperators
set_option linter.unusedSimpArgs false
def modes (a b : ℤ) : Fin 3→ℤ := ![a,b,-a-b]
def frequency (g : ℝ) (m : ℤ) : ℝ := Real.sqrt (1+g*(m:ℝ)^2)
def stringRead (a b : ℤ) (g : ℝ) := measured (fun i=>frequency g (modes a b i)) (modes a b)

theorem frequency_on_shell {g : ℝ} (m : ℤ) (hg : 0≤g) :
    ∀ t s,waveResidual g (standing m (frequency g m)) t s=0 :=
  (standing_frequency (by positivity) (Real.sqrt_nonneg _)).mpr rfl

theorem canonical_momentum_density (i : Fin 3) (m : ℕ) (p : States) :
    C ((m:ℂ)/2)*(q (i,true) (k (i,false) p)-q (i,false) (k (i,true) p))=
    C (m:ℂ)*rotateK i p := by
  simp only [q,k,rotateK,pderiv_C_mul,pderiv_C,pderiv_mul,map_sub,
    pderiv_X_of_ne,pderiv_comm (i,true) (i,false) p]
  have t : pderiv (i,true) (X (i,false) : States)=0 := by simp
  have f : pderiv (i,false) (X (i,true) : States)=0 := by simp
  simp only [t,f,pderiv_C,zero_mul,mul_zero,zero_add,add_zero]
  have hm : (2:States)*C ((m:ℂ)/2)=C (m:ℂ) := by
    rw [←map_ofNat (MvPolynomial.C : ℂ→+*States) 2,←map_mul];congr 1;ring
  linear_combination (C I*(X (i,false)*pderiv (i,true) p-X (i,true)*pderiv (i,false) p))*hm

theorem level_zero (a b : ℤ) : momentum (modes a b) (state (modes a b))=0 := by
  rw [exact_momentum]
  have e : (∑ i,modes a b i)=0 := by simp [modes,Fin.sum_univ_three]
  simp [e]

theorem frequency_first (m : ℤ) : HasDerivAt (fun g=>frequency g m) ((m:ℝ)^2/2) 0 := by
  have d : HasDerivAt (fun g : ℝ=>1+g*(m:ℝ)^2) ((m:ℝ)^2) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const ((m:ℝ)^2)).const_add 1
  simpa [frequency] using d.sqrt (by simp)

theorem measured_slope (a b : ℤ) :
    deriv (stringRead a b) 0=((a:ℝ)^2+(b:ℝ)^2+((-a-b:ℤ):ℝ)^2)/2 := by
  have E : stringRead a b=fun g=>frequency g a+frequency g b+frequency g (-a-b) := by
    funext g; simp [stringRead,measured_energy,Fin.sum_univ_three,modes]
  rw [E]
  convert ((frequency_first a).add (frequency_first b) |>.add (frequency_first (-a-b))).deriv using 1
  ring

theorem measured_dictionary (a b : ℤ) (h : a≠b ∧ b≠-a-b ∧ -a-b≠a)
    (_h₀ : a≠0 ∧ b≠0 ∧ -a-b≠0) :
    momentum (modes a b) (state (modes a b))=0 ∧
    ∃ f : ℕ→P,Tendsto f atTop (𝓝 (modePoint a b)) ∧
      (∀ᶠ n in atTop,solution n (f n) ∧
        readAt shiftX (diagZ 1 0 0) (actualBethe (n+1) (root n (f n).1)
          (root n (f n).2) (root n (third (f n))))≠0) ∧
      Tendsto (fun n=>actualCoefficient n (f n)) atTop (𝓝 (((deriv (stringRead a b) (0:ℝ)):ℝ):ℂ)) := by
  obtain ⟨f,F,Q,G⟩:=separated_three_BMN a b h
  refine ⟨level_zero a b,f,F,Q.and (cluster_nonzero ((distinct_iff a b).mpr h) F Q),?_⟩
  simpa [measured_slope] using G

end AdS5CFT4.Perturbative.PPWave.ThreeFock
#print axioms AdS5CFT4.Perturbative.PPWave.ThreeFock.measured_dictionary
