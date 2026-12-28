import AdS5CFT4.Localization.CuspLadderDarbouxEnergy
/-! The normalized kernel at the lowest negative level has exactly
one real line of wave functions. The already proved true weighted
Hardy gap supplies this without an assumed Sturm–Liouville theorem. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.LadderSpectrum
open AdS5CFT4.Perturbative.CuspLadder
open AdS5CFT4.Localization.LadderFinite

def Wave.asTrial{v E:ℝ}(F:Wave v E)(X:F.Nonzero):Trial where
  f:=F.f
  v:=F.f1
  jet:=F.jet
  norm_L1:=F.mass_L1
  kinetic_L1:=F.grad_L1
  norm_pos:=wave_mass_pos F X

lemma nu_inverse(v:ℝ)(V:0 < v):nu (4*v*(v+1))=v:=by
  unfold nu
  rw [show 1+4*v*(v+1)=(2*v+1)^2 by ring,sqrt_sq (by positivity)]
  ring

lemma eigen_rayleigh(κ E:ℝ)(K:0 < κ)(F:Wave (nu κ) E)(X:F.Nonzero):
    rayleigh κ 0 (F.asTrial X)=E:=by
  have H:=actual_wave_energy F
  simp_rw [actual_well_parameter κ _ K.le,shape_scale κ 0,mul_assoc,integral_const_mul] at H
  unfold rayleigh kinetic potential trialNorm Wave.asTrial
  simp only
  have M:0 < (∫x,F.f x^2):=wave_mass_pos F X
  field_simp [M.ne']
  linarith only [H]

theorem negative_ground_line(v:ℝ)(V:0 < v)(F:Wave v (-(v^2/4)))(X:F.Nonzero):
    ∀ x,F.f x=F.f 0*ground v x:=by
  let κ:=4*v*(v+1)
  have K:0 < κ:=by dsimp [κ];positivity
  have E:nu κ=v:=nu_inverse v V
  let W:=F.asTrial X
  have R:rayleigh κ 0 W= -(v^2/4):=by
    -- The physical ν parameter is obtained from the actual potential.
    have Q:∀ x,well v x=kernel κ 0 (x,0):=by
      intro x
      rw [←E,actual_well_parameter κ x K.le]
    have J:=actual_wave_energy F
    simp_rw [Q,shape_scale κ 0,mul_assoc,integral_const_mul] at J
    unfold rayleigh kinetic potential trialNorm W Wave.asTrial
    simp only
    have M:0 < (∫x,F.f x^2):=wave_mass_pos F X
    field_simp [M.ne']
    linarith only [J]
  have T:=actual_zero_spectral_stability κ K W
  rw [actual_zero_energy κ K,E,R,neg_div,sub_self,zero_mul,mul_zero] at T
  have J:0 ≤ (∫x,(difference v W x)^2):=integral_nonneg (fun x=>sq_nonneg _)
  have Z:(∫x,(difference v W x)^2)=0:=le_antisymm T J
  intro x
  by_contra H
  have C:Continuous (difference v W):=(wave_cont F).sub ((ground_cont v).const_mul _)
  have S:Function.support (fun y=>(difference v W y)^2)=Function.support (difference v W):=by
    ext y;simp [Function.support]
  have N:Function.support (difference v W) ≠ ∅:=by
    intro H0
    have A:x∈Function.support (difference v W):=by
      change F.f x-F.f 0*ground v x≠0
      exact sub_ne_zero.mpr H
    rw [H0] at A
    exact A
  have A:0 < volume (Function.support (difference v W)):=
    (isOpen_ne_fun C continuous_const).measure_pos (μ:=volume) (Set.ne_empty_iff_nonempty.mp N)
  have B:0 < (∫x,(difference v W x)^2):=
    (integral_pos_iff_support_of_nonneg (fun y=>sq_nonneg _) (difference_L1 v V W)).mpr (by rwa [S])
  linarith only [B,Z]

#print axioms negative_ground_line
end AdS5CFT4.Localization.LadderSpectrum
