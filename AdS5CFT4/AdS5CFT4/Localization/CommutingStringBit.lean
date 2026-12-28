import AdS5CFT4.Localization.CommutingOscillator
import AdS5CFT4.Localization.CommutingShellEnergy
import AdS5CFT4.Perturbative.MagnonCentralCharacter
/-! # Actual equatorial chord and independent spectral comparisons
Two six-dimensional eigenvalues on the selected commuting-gas shell
have angular separation p on a great circle. Their squared physical
chord fixes the transverse oscillator frequency. The independent
short central-character magnon representation (not assumed by the
oscillator proof) yields the same frequency once g_int=√λ/(4Real.pi).
The matching of p with spin-chain momentum and neglect of off-diagonal
backreaction are input; no interacting finite-N or full planar eigenstate
is constructed. A BMN-ordered limit agrees with the independent
closed-string standing mode solution.
-/
open Real Filter Set Finset
open scoped Topology ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.CommutingStringBit
open Moduli CommutingShellEnergy CommutingCylinder CommutingOscillator
open AdS5CFT4.Perturbative

def equator(R p:ℝ):RealSix:=fun i↦if i=0 then R*cos p else if i=1 then R*sin p else 0
def chord(R p:ℝ):RealSix:=fun i↦equator R p i-equator R 0 i
theorem true_radius(R p:ℝ):massSq (equator R p)=R^2:=by
  simp [massSq,equator,Fin.sum_univ_succ]
  nlinarith only [congrArg (fun x:ℝ ↦R^2*x) (sin_sq_add_cos_sq p)]
theorem true_chord(R p:ℝ):massSq (chord R p)=4*R^2*sin (p/2)^2:=by
  simp [massSq,chord,equator,Fin.sum_univ_succ]
  have H:1-cos p=2*sin (p/2)^2:=by
    rw [show p=2*(p/2) by ring,cos_two_mul];simp
    linarith [sin_sq_add_cos_sq (p/2)]
  nlinarith only [congrArg (fun x:ℝ↦R^2*x) (sin_sq_add_cos_sq p),congrArg (fun x:ℝ↦R^2*x) H]

def shellR(n:ℝ):ℝ:=sqrt n*radius
theorem shell_chord{n:ℝ}(N:0≤n)(p:ℝ):massSq (chord (shellR n) p)=2*n*sin (p/2)^2:=by
  rw [true_chord,shellR,unscaled_radius N,sq_sqrt (by positivity)];ring
theorem physical_omega{n:ℝ}(N:0≤n)(g p:ℝ):
    omega g (chord (shellR n) p)=sqrt (1+(g^2*n)/Real.pi^2*sin (p/2)^2):=by
  unfold omega omegaSq
  rw [shell_chord N,volume3_eq]
  congr 1
  ring

def integrabilityCoupling(lam:ℝ):ℝ:=sqrt lam/(4*Real.pi)
theorem independent_magnon{n:ℝ}(N:0≤n)(g p:ℝ):
    omega g (chord (shellR n) p)=MagnonRep.energy (integrabilityCoupling (g^2*n)) p:=by
  rw [physical_omega N,MagnonRep.energy,integrabilityCoupling,div_pow,sq_sqrt (by positivity)]
  congr 1;ring
theorem short_character{n:ℝ}(N:0≤n)(g p:ℝ){a b:ℂ}
    (unit:a*conj a-b*conj b=1)
    (momentum:a*b=MagnonRep.charge (integrabilityCoupling (g^2*n)) p):
    Complex.normSq a+Complex.normSq b=omega g (chord (shellR n) p):=by
  rw [MagnonRep.short_energy unit momentum,independent_magnon N]

def bmnFrequency(τ m J:ℝ):ℝ:=sqrt (1+(τ*J^2)/Real.pi^2*sin (Real.pi*m/J)^2)
theorem bmnshell{n τ J:ℝ}(N:0≤n)(g m:ℝ)(L:g^2*n=τ*J^2):
    omega g (chord (shellR n) (2*Real.pi*m/J))=bmnFrequency τ m J:=by
  have E:2*Real.pi*m/J/2=Real.pi*m/J:=by ring
  rw [physical_omega N,L,bmnFrequency,E]
theorem finite_momentum_limit(m:ℝ):
    Tendsto (fun J:ℝ ↦J*sin (Real.pi*m/J)/Real.pi) atTop (𝓝 m):=by
  by_cases M:m=0
  · simp [M]
  · have I:Tendsto (fun J:ℝ↦Real.pi*m/J) atTop (𝓝 0):=by
      simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (Real.pi*m)
    have H:Tendsto (fun J:ℝ↦Real.pi*m/J) atTop (𝓝[≠] 0):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨I,?_⟩
      filter_upwards [eventually_gt_atTop (0:ℝ)] with J P
      exact div_ne_zero (mul_ne_zero pi_pos.ne' M) P.ne'
    have D:= (tendsto_sin_div_nhdsNE_zero.comp H).const_mul m
    rw [mul_one] at D
    apply D.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with J P
    dsimp only [Function.comp_def]
    field_simp [P.ne',pi_pos.ne',M]
    <;>ring

theorem actual_BMN_limit(τ m:ℝ):
    Tendsto (bmnFrequency τ m) atTop (𝓝 (sqrt (1+τ*m^2))):=by
  have H:=continuous_sqrt.continuousAt.tendsto.comp (((finite_momentum_limit m).pow 2).const_mul τ |>.const_add 1)
  apply H.congr'
  filter_upwards with J
  simp only [Function.comp_def,bmnFrequency]
  congr 1;ring
theorem ppwave_limit{τ:ℝ}(T:0≤τ)(m:ℝ):
    ∃ w:ℝ,0≤w∧Tendsto (bmnFrequency τ m) atTop (𝓝 w)∧
      ∀t σ,PPWave.waveResidual τ (PPWave.standing m w) t σ=0:=by
  refine ⟨sqrt (1+τ*m^2),sqrt_nonneg _,actual_BMN_limit τ m,?_⟩
  exact (PPWave.standing_frequency (by positivity) (sqrt_nonneg _)).mpr rfl

#print axioms true_chord
#print axioms independent_magnon
#print axioms actual_BMN_limit
#print axioms ppwave_limit
end AdS5CFT4.Localization.CommutingStringBit
