import AdS5CFT4.Perturbative.PPWaveFock
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Flat light-cone closed-string first oscillator pair from its actual action.
The background is the zero-mass (flat) member of the previously defined
Brinkmann bosonic metric. Derive both canonical null charges, the
Virasoro constraint relating p^- to the transverse Hamiltonian, and the
massless worldsheet wave frequency. Reuse the *measured* canonical
Bargmann traveling-pair oscillator realization, normal ordered above its
vacuum. The supersymmetric cancellation of all other vacuum energies,
first massive type-IIB multiplet identification and its mapping to a
curved-space Konishi state remain external quantum physics inputs. -/
noncomputable section
namespace AdS5CFT4.Perturbative.PPWave.Flat
open Real Complex MeasureTheory MvPolynomial
open scoped Interval
def flatDensity (α:ℝ) (u d:Tangent):ℝ:=(2*π*α)⁻¹*pullback 1 0 u d
theorem flat_pullback (α κ a b:ℝ) (V D:Trans):
    flatDensity α ⟨κ,a,V⟩ ⟨0,b,D⟩=
      (2*π*α)⁻¹*(-κ*a+(dot V V-dot D D)/2):=by
  unfold flatDensity pullback metric dot
  simp <;>ring_nf <;>simp
theorem canonical_plus (α κ a b:ℝ) (V D:Trans):
    HasDerivAt (fun x:ℝ=>flatDensity α ⟨κ,x,V⟩ ⟨0,b,D⟩) (-(2*π*α)⁻¹*κ) a:=by
  have E:(fun x:ℝ=>flatDensity α ⟨κ,x,V⟩ ⟨0,b,D⟩)=fun x=>(2*π*α)⁻¹*((-κ)*x+(dot V V-dot D D)/2):=by
    funext x;rw [flat_pullback] <;>ring
  rw [E]
  convert ((hasDerivAt_const_mul (-κ)).add_const ((dot V V-dot D D)/2)).const_mul ((2*π*α)⁻¹) using 1 <;>ring
theorem canonical_minus (α κ a b:ℝ) (V D:Trans):
    HasDerivAt (fun x:ℝ=>flatDensity α ⟨x,a,V⟩ ⟨0,b,D⟩) (-(2*π*α)⁻¹*a) κ:=by
  have E:(fun x:ℝ=>flatDensity α ⟨x,a,V⟩ ⟨0,b,D⟩)=fun x=>(2*π*α)⁻¹*((-a)*x+(dot V V-dot D D)/2):=by
    funext x;rw [flat_pullback] <;>ring
  rw [E]
  convert ((hasDerivAt_const_mul (-a)).add_const ((dot V V-dot D D)/2)).const_mul ((2*π*α)⁻¹) using 1 <;>ring
def Pplus (α κ:ℝ) (V D:ℝ→Trans) (a b:ℝ→ℝ):ℝ:=
    ∫ σ in 0..2*π,-deriv (fun x=>flatDensity α ⟨κ,x,V σ⟩ ⟨0,b σ,D σ⟩) (a σ)
theorem Pplus_actual {α:ℝ} (A:0<α) (κ:ℝ) (V D:ℝ→Trans) (a b:ℝ→ℝ):
    Pplus α κ V D a b=κ/α:=by
  unfold Pplus
  simp_rw [(canonical_plus ..).deriv]
  simp only [neg_mul,neg_neg,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp [A.ne',pi_ne_zero]
theorem virasoro_constraints (κ a b:ℝ) (V D:Trans):
    (metric 0 ⟨κ,a,V⟩ ⟨κ,a,V⟩ + metric 0 ⟨0,b,D⟩ ⟨0,b,D⟩=0) ↔
        2*κ*a=dot V V+dot D D:=by
  unfold metric dot
  simp
  constructor <;>intro H <;>linear_combination -H
theorem virasoro_momentum (κ a b:ℝ) (V D:Trans):
    metric 0 ⟨κ,a,V⟩ ⟨0,b,D⟩=0↔κ*b=dot V D:=by
  unfold metric dot
  simp
  constructor <;>intro H <;>linear_combination -H
theorem actual_minus_density {α κ:ℝ} (A:0<α) (K:0<κ) (a b:ℝ) (V D:Trans)
    (H:metric 0 ⟨κ,a,V⟩ ⟨κ,a,V⟩+metric 0 ⟨0,b,D⟩ ⟨0,b,D⟩=0):
    -deriv (fun x=>flatDensity α ⟨x,a,V⟩ ⟨0,b,D⟩) κ=(dot V V+dot D D)/(4*π*α*κ):=by
  rw [(canonical_minus ..).deriv,←(virasoro_constraints κ a b V D).mp H]
  field_simp [A.ne',K.ne',pi_ne_zero] <;>ring
/-- Relative gradient in actual x⁺ time: v is the derivative with respect
to x⁺, not conformal worldsheet τ. -/
theorem flat_lighttime {κ:ℝ} (K:0<κ) (α a b:ℝ) (V D:Trans):
    flatDensity α ⟨κ,a,fun i=>κ*V i⟩ ⟨0,b,D⟩=
      (2*π*α)⁻¹*(-κ*a+κ^2*(dot V V-(1/κ^2)*dot D D)/2):=by
  rw [flat_pullback]
  have E:dot (fun i=>κ*V i) (fun i=>κ*V i)=κ^2*dot V V:=by
    unfold dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [E]
  apply congrArg (fun x:ℝ=>(2*π*α)⁻¹*x)
  field_simp [K.ne'] <;>ring
def flatWaveResidual (κ:ℝ) (Y:ℝ→ℝ→ℝ) (t σ:ℝ):ℝ:=
    deriv (deriv (fun x=>Y x σ)) t-(1/κ^2)*deriv (deriv (Y t)) σ
theorem flat_mode_residual (κ m w t σ:ℝ):
    flatWaveResidual κ (standing m w) t σ=(m^2/κ^2-w^2)*standing m w t σ:=by
  have E:flatWaveResidual κ (standing m w) t σ=
      waveResidual (1/κ^2) (standing m w) t σ-standing m w t σ:=by
    unfold flatWaveResidual waveResidual;ring
  rw [E,standing_residual]
  ring
theorem flat_frequency {κ:ℝ} (K:0<κ) (m:ℕ) (M:0<m) {w:ℝ} (W:0≤w)
    (H:∀t σ,flatWaveResidual κ (standing m w) t σ=0):
    w=(m:ℝ)/κ:=by
  have E:=H 0 0
  rw [flat_mode_residual] at E
  simp [standing] at E
  have H':w^2=((m:ℝ)/κ)^2:=by rw [div_pow];linarith
  have L:0≤(m:ℝ)/κ:=by positivity
  exact (le_antisymm ((sq_le_sq₀ W L).mp H'.le) ((sq_le_sq₀ L W).mp H'.ge))
/-- For zero transverse center momentum, the Minkowski mass shell is
M²=2p⁺p⁻. The p⁻ operator is the actual normal-ordered paired oscillator
Hamiltonian in x⁺ time. -/
def massSquared (p w:ℝ) (ψ:Fock):Fock:=C ((2*p:ℝ):ℂ)*pairedH w ψ
theorem flat_pair_mass {α κ p w:ℝ} (A:0<α) (K:0<κ) (W:0≤w)
    (m:ℕ) (M:0<m) (V D:ℝ→Trans) (a b:ℝ→ℝ)
    (HP:Pplus α κ V D a b=p)
    (HE:∀t σ,flatWaveResidual κ (standing m w) t σ=0):
    massSquared p w pairVector=C ((4*(m:ℝ)/α:ℝ):ℂ)*pairVector ∧
      level m pairVector=0 ∧ AdS5CFT4.Protected.Gaussian.inner pairVector pairVector=1:=by
  have P:=Pplus_actual A κ V D a b
  rw [HP] at P
  have F:=flat_frequency K m M W HE
  refine ⟨?_,level_match m,norm_pair⟩
  unfold massSquared
  rw [pair_energy,P,F,←mul_assoc,←map_mul]
  apply congrArg (fun x:ℂ=>C x*pairVector)
  push_cast
  field_simp [A.ne',K.ne',Complex.ofReal_ne_zero.mpr A.ne',Complex.ofReal_ne_zero.mpr K.ne'] <;>ring
theorem first_massive_radius {α L T:ℝ} (A:0<α) (R:0<L) (H:T=L^2/α):
    L*Real.sqrt (4/α)=2*Real.sqrt T:=by
  have TP:0<T:=by rw [H];positivity
  rw [←sq_eq_sq₀ (by positivity) (by positivity)]
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by rw [H];positivity),H]
  ring
end AdS5CFT4.Perturbative.PPWave.Flat
#print axioms AdS5CFT4.Perturbative.PPWave.Flat.actual_minus_density
#print axioms AdS5CFT4.Perturbative.PPWave.Flat.flat_pair_mass
#print axioms AdS5CFT4.Perturbative.PPWave.Flat.first_massive_radius
