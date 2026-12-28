import AdS5CFT4.Perturbative.GiantMagnonFluctPhase
/-! # Physical GS spin-frame limits and second component.
The restored spin connection contributes a momentum-independent
phase at the two asymptotes; this does not change the continuum
spectral density. Both GS components have the same phase derivative.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Fluct
open Complex Real Filter
open scoped Topology

theorem chi_plus : Tendsto chi atTop (𝓝 0) := by
  unfold chi
  have D:=(continuous_arctan.continuousAt.tendsto (x:=0)).comp tendsto_exp_neg_atTop_nhds_zero
  simpa [Function.comp_def] using D
theorem chi_minus : Tendsto chi atBot (𝓝 (Real.pi/2)) := by
  unfold chi
  have D:=((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop (G:=ℝ))))
  exact D

theorem spin_plus (s : ℂ) : Tendsto (spinPhase s) atTop (𝓝 1) := by
  have D : Tendsto (fun x=>(chi x:ℂ)) atTop (𝓝 0):=tendsto_ofReal_iff.mpr chi_plus
  have J:=Complex.continuous_exp.continuousAt.tendsto.comp (D.const_mul (I*s))
  unfold spinPhase
  simpa [Function.comp_def] using J
theorem spin_minus (s : ℂ) : Tendsto (spinPhase s) atBot (𝓝 (Complex.exp (I*s*(Real.pi/2:ℝ)))) := by
  have D : Tendsto (fun x=>(chi x:ℂ)) atBot (𝓝 ((Real.pi/2:ℝ):ℂ)):=tendsto_ofReal_iff.mpr chi_minus
  have J:=Complex.continuous_exp.continuousAt.tendsto.comp (D.const_mul (I*s))
  unfold spinPhase
  exact J

def restored (s : ℂ) (k : ℝ) (u : ℝ) := spinPhase s u*fermProfile k u

theorem actual_restored_profile (s : ℂ) (k u : ℝ) :
    physicalPhi s k (omega k) u=restored s k u*plane k u := by
  unfold physicalPhi restored;rw [actual_phi_profile];ring

theorem restored_plus (s : ℂ) (k : ℝ) :
    Tendsto (restored s k) atTop (𝓝 (((omega k:ℂ)+k+I)/(2*(omega k:ℂ)))) := by
  unfold restored
  simpa [one_mul] using (spin_plus s).mul (ferm_plus k)
theorem restored_minus (s : ℂ) (k : ℝ) :
    Tendsto (restored s k) atBot
      (𝓝 (Complex.exp (I*s*(Real.pi/2:ℝ))*(((omega k:ℂ)+k-I)/(2*(omega k:ℂ))))) := 
  (spin_minus s).mul (ferm_minus k)

theorem restored_ratio (s : ℂ) (k : ℝ) :
    (((omega k:ℂ)+k+I)/(2*(omega k:ℂ)))/
      (Complex.exp (I*s*(Real.pi/2:ℝ))*(((omega k:ℂ)+k-I)/(2*(omega k:ℂ))))=
    Complex.exp (-I*s*(Real.pi/2:ℝ))*Famp k := by
  have O:(omega k:ℂ)≠0:=by exact_mod_cast (omega_pos k).ne'
  have N:(omega k:ℂ)+(k:ℂ)-I≠0:=by exact_mod_cast minus_ne (omega k+k)
  rw [show -I*s*(Real.pi/2:ℝ)= -(I*s*(Real.pi/2:ℝ)) by ring,Complex.exp_neg]
  unfold Famp
  field_simp [O,N,Complex.exp_ne_zero] <;>ring

def psiProfile (k : ℝ) (u : ℝ) : ℂ :=
  ((omega k:ℂ)-k-I*W u)/(2*(omega k:ℂ))
theorem actual_psi_profile (k u : ℝ) :
    psi k (omega k) u=psiProfile k u*plane k u := by
  unfold psi fermH fermG psiProfile
  have O:(omega k:ℂ)≠0:=by exact_mod_cast (omega_pos k).ne'
  field_simp [O];ring

theorem psi_plus (k : ℝ) : Tendsto (psiProfile k) atTop
    (𝓝 (((omega k:ℂ)-k-I)/(2*(omega k:ℂ)))) := by
  unfold psiProfile
  simpa using ((tendsto_const_nhds (x:=(omega k:ℂ)-(k:ℂ))).sub
    (far_W.1.const_mul I)).div_const (2*(omega k:ℂ))
theorem psi_minus (k : ℝ) : Tendsto (psiProfile k) atBot
    (𝓝 (((omega k:ℂ)-k+I)/(2*(omega k:ℂ)))) := by
  unfold psiProfile
  simpa using ((tendsto_const_nhds (x:=(omega k:ℂ)-(k:ℂ))).sub
    (far_W.2.const_mul I)).div_const (2*(omega k:ℂ))

theorem psi_ratio (k : ℝ) :
    ((omega k:ℂ)-k-I)/((omega k:ℂ)-k+I)= -Famp k := by
  have N:(omega k:ℂ)+(k:ℂ)-I≠0:=by exact_mod_cast minus_ne (omega k+k)
  have P:(omega k:ℂ)-(k:ℂ)+I≠0:=by exact_mod_cast plus_ne (omega k-k)
  unfold Famp
  field_simp [N,P]
  linear_combination 2*shell k+2*Complex.I_sq

end AdS5CFT4.Perturbative.GiantMagnon.Fluct
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Fluct.restored_ratio
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Fluct.psi_ratio
