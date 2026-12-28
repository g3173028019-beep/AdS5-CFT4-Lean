import AdS5CFT4.Localization.WallCoulombBarnes
import AdS5CFT4.Localization.WallHiggsWick
/-! Independent massless T[SU(2)] topological mirror test,
actual neutral charge-return wavefunction insertion vs both
literal repeated highest-weight Higgs Wick sums. The chosen
order/dictionary has a sign −1 between one pair of root
generators. This is an all-p correlator test, not an assumed
self-mirror operator algebra or the complete physical duality. -/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Localization.WallCoulomb
open WallHiggs (h twoPoint)
open BoundaryMatter

def vacuum:Wave:=fun _ _=>1
def actualDensity(ℓ:ℝ)(p:ℕ)(σ:ℝ):ℂ:=(h σ:ℂ)^2*
  (((X ℓ)^[p]) (((Y ℓ)^[p]) vacuum) (σ:ℂ) 0)
def neutralMoment(ℓ:ℝ)(p:ℕ):ℂ:=(∫σ,actualDensity ℓ p σ)/(∫σ:ℝ,(h σ:ℂ)^2)

theorem genuine_density(ℓ:ℝ)(p:ℕ)(σ:ℝ):
    actualDensity ℓ p σ=pureKernel p σ/(ℓ:ℂ)^(2*p):=by
  unfold actualDensity
  rw [neutral_pair]
  unfold u vacuum pureKernel
  push_cast
  ring

theorem density_L1(ℓ:ℝ)(p:ℕ):Integrable (actualDensity ℓ p):=by
  simp_rw [show actualDensity ℓ p=fun σ=>pureKernel p σ/(ℓ:ℂ)^(2*p) from funext (genuine_density ℓ p)]
  exact (actual_L1 p).div_const _

theorem vacuum_integral:(∫σ:ℝ,(h σ:ℂ)^2)=((1/(2*π):ℝ):ℂ):=by
  simpa [pureKernel,rise] using actualIntegral 0

theorem actual_moment{ℓ:ℝ}(L:0<ℓ)(p:ℕ):neutralMoment ℓ p=
    ((p.factorial:ℝ)^4/(((2*p+1:ℕ).factorial:ℝ)*ℓ^(2*p)):ℝ):=by
  unfold neutralMoment
  simp_rw [genuine_density]
  rw [integral_div,actualIntegral,vacuum_integral]
  push_cast
  field_simp [show (ℓ:ℂ)≠0 by exact_mod_cast L.ne',show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero]
  <;>ring

theorem gamma_zero(p:ℕ):gammaWeight (2+2*p) 0=
    (p.factorial:ℝ)^2/(2*π*((2*p+1:ℕ).factorial:ℝ)):=by
  unfold gammaWeight freq
  rw [show (2+2*p:ℕ)=(2*p+1)+1 by omega]
  rw [show ((↑(2*p+1+1:ℕ):ℂ)/2+(0:ℝ)*Complex.I)=(p:ℂ)+1 by push_cast;ring]
  rw [Complex.Gamma_nat_eq_factorial]
  rw [show ((2*p+1+1:ℕ):ℝ)=((2*p+1:ℕ):ℝ)+1 by push_cast;ring,
    Real.Gamma_nat_eq_factorial]
  simp [Complex.norm_natCast]

theorem ratio_zero(p:ℕ):WallHiggs.ratio 2 0 p=(p.factorial:ℝ)^2/((2*p+1:ℕ).factorial:ℝ):=by
  have H:=WallHiggs.measured_ratio (by decide:0<(2:ℕ)) 0 p
  rw [gamma_zero] at H
  have G:gammaWeight 2 0=1/(2*π):=by simpa using gamma_zero 0
  rw [G] at H
  have F:(((2*p+1:ℕ).factorial):ℝ)≠0:=by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp [pi_ne_zero,F] at H ⊢
  linarith

theorem mirror_all_charge{ℓ:ℝ}(L:0<ℓ){δ:ℝ}(D:δ≠0)(p:ℕ):
    twoPoint 2 0 ℓ δ p=(-1:ℂ)^p*neutralMoment ℓ p:=by
  rw [WallHiggs.measured_twoPoint L (by decide) 0 D p,ratio_zero,actual_moment L,WallHiggs.amplitude]
  push_cast
  ring

#print axioms density_L1
#print axioms actual_moment
#print axioms mirror_all_charge
end AdS5CFT4.Localization.WallCoulomb
