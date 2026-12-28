import AdS5CFT4.SUSY.RadialMatrixRitzConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Actual maximin generalized Rayleigh value for a
finite source space. Under a genuine independent overlap
condition with the first k+1 states, both rigorous bounds
hold for the kth variational energy at finite radius,
and its error is controlled by the true next visible gap.
This uses the physical matrix read, not a fitted
finite-dimensional Hamiltonian. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialMatrix
open Real Finset Filter Set
open scoped Topology BigOperators

def trialRatios {m:ℕ}(d:Spectrum m)(t h:ℝ)(U:Submodule ℝ (Fin m→ℝ)):Set ℝ:=
  {r|∃x:Fin m→ℝ,x∈U∧x≠0∧r=rayleigh d t h x}

def trialMin {m:ℕ}(d:Spectrum m)(t h:ℝ)(U:Submodule ℝ (Fin m→ℝ)):ℝ:=
  sInf (trialRatios d t h U)

def trialValues {m:ℕ}(d:Spectrum m)(t h:ℝ)(k:ℕ):Set ℝ:=
  {r|∃U:Submodule ℝ (Fin m→ℝ),k<Module.finrank ℝ U ∧ r=trialMin d t h U}

def ritzValue {m:ℕ}(d:Spectrum m)(t h:ℝ)(k:ℕ):ℝ:=sSup (trialValues d t h k)

lemma trialRatios_below {m:ℕ}(d:Spectrum m)(S:separates d)(U:Submodule ℝ (Fin m→ℝ))
    {t h:ℝ}(T:0≤t)(H:0<h):BddBelow (trialRatios d t h U):=by
  refine ⟨0,?_⟩
  rintro r ⟨x,xU,X,rfl⟩
  exact (rayleigh_pos d S x X T H).le

lemma trialMin_upper {m:ℕ}(d:Spectrum m)(S:separates d)
    (k:ℕ)(U:Submodule ℝ (Fin m→ℝ))(D:k<Module.finrank ℝ U){t h:ℝ}(T:0≤t)(H:0<h):
    trialMin d t h U≤exp (-h*d.energy k):=by
  obtain ⟨x,xU,X,W⟩:=actual_excited_Ritz_cap d S k U D T H
  exact (csInf_le (trialRatios_below d S U T H) ⟨x,xU,X,rfl⟩).trans W

lemma trialValues_above {m:ℕ}(d:Spectrum m)(S:separates d)(k:ℕ)
    {t h:ℝ}(T:0≤t)(H:0<h):BddAbove (trialValues d t h k):=by
  refine ⟨exp (-h*d.energy k),?_⟩
  rintro r ⟨U,D,rfl⟩
  exact trialMin_upper d S k U D T H

lemma actual_trial_rayleigh {m k:ℕ}(d:Spectrum m)(B:(Fin k→ℝ)→ₗ[ℝ](Fin m→ℝ))
    (x:Fin k→ℝ){t h:ℝ}(T:0≤t)(H:0<h):
    rayleigh d t h (B x)=rayleigh (trialSpectrum d B) t h x:=by
  rw [rayleigh_read d _ T H,rayleigh_read (trialSpectrum d B) _ T H,
    actual_pullback_read,actual_pullback_read]

theorem actual_ritz_bounds {m k:ℕ}(d:Spectrum m)(S:separates d)
    (B:(Fin (k+1)→ℝ)→ₗ[ℝ](Fin m→ℝ))(A:lowRightInverse d B)
    {t h:ℝ}(T:0≤t)(H:0<h):
    exp (-h*d.energy k)/(1+tailFactor (trialSpectrum d B) t)≤ritzValue d t h k ∧
      ritzValue d t h k≤exp (-h*d.energy k):=by
  let U:=LinearMap.range B
  have D:Module.finrank ℝ U=k+1:=by
    have J:=LinearEquiv.finrank_eq (LinearEquiv.ofInjective B (low_trial_injective d B A))
    simpa [U] using J.symm
  have D0:k<Module.finrank ℝ U:=by omega
  have E:trialMin d t h U∈trialValues d t h k:=⟨U,D0,rfl⟩
  constructor
  · apply le_trans _ (le_csSup (trialValues_above d S k T H) E)
    unfold trialMin
    have N:(trialRatios d t h U).Nonempty:=by
      obtain ⟨x,xU,X,_⟩:=actual_excited_Ritz_cap d S k U D0 T H
      exact ⟨rayleigh d t h x,x,xU,X,rfl⟩
    apply le_csInf N
    rintro r ⟨x,xU,X,rfl⟩
    obtain ⟨y,Y⟩:=xU
    subst x
    have N:y≠0:=by intro Z;apply X;rw [Z,map_zero]
    rw [actual_trial_rayleigh d B y T H]
    have L:lowAligned (trialSpectrum d B):=low_trial_row d B A
    exact actual_aligned_trial_lower (trialSpectrum d B) L y N T H
  · apply csSup_le ⟨_,E⟩
    rintro r ⟨U',D',rfl⟩
    exact trialMin_upper d S k U' D' T H

def ritzEnergy {m:ℕ}(d:Spectrum m)(t h:ℝ)(k:ℕ):ℝ:= -log (ritzValue d t h k)/h

theorem actual_ritz_energy_error {m k:ℕ}(d:Spectrum m)(S:separates d)
    (B:(Fin (k+1)→ℝ)→ₗ[ℝ](Fin m→ℝ))(A:lowRightInverse d B)
    {t h:ℝ}(T:0≤t)(H:0<h):
    0≤ritzEnergy d t h k-d.energy k ∧
      ritzEnergy d t h k-d.energy k≤log (1+tailFactor (trialSpectrum d B) t)/h:=by
  obtain ⟨L,U⟩:=actual_ritz_bounds d S B A T H
  have C:0≤tailFactor (trialSpectrum d B) t:=mul_nonneg
    (tsum_nonneg fun n=>rowNorm_nonneg _ _) (exp_pos _).le
  have Q:0<1+tailFactor (trialSpectrum d B) t:=by linarith
  have V:0<ritzValue d t h k:=(div_pos (exp_pos _) Q).trans_le L
  have J:=log_le_log V U
  rw [log_exp] at J
  have K:=log_le_log (div_pos (exp_pos _) Q) L
  rw [log_div (exp_pos _).ne' Q.ne',log_exp] at K
  unfold ritzEnergy
  constructor
  · rw [sub_nonneg,le_div_iff₀ H]
    linarith
  · have E: -log (ritzValue d t h k)/h-d.energy k=
        (-log (ritzValue d t h k)-d.energy k*h)/h:=by field_simp [H.ne']
    rw [E,div_le_div_iff_of_pos_right H]
    linarith

#print axioms actual_ritz_bounds
#print axioms actual_ritz_energy_error
end AdS5CFT4.SUSY.RadialMatrix
