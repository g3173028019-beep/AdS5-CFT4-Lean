import AdS5CFT4.SUSY.DOParameterSeed
/-! Actual ordinary 4d long conformal block derivative with
respect to the exchanged scaling dimension. The two half
weights h=(Δ+ℓ)/2, g=(Δ−ℓ−2)/2 each differentiate with
factor 1/2, and the signed antisymmetrization is retained.
The selected chamber is Δ>ℓ+2, equal external shifts s≥0,
and fixed separated nonzero cross-ratios of modulus <1. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Complex Blocks

def highReal(Δ:ℝ)(l:ℕ):ℝ:=(Δ+l)/2
def lowReal(Δ:ℝ)(l:ℕ):ℝ:=(Δ-l-2)/2
lemma highReal_cast(Δ:ℝ)(l:ℕ):(highReal Δ l:ℂ)=high (Δ:ℂ) (l:ℂ):=by
  simp [highReal,high]
lemma lowReal_cast(Δ:ℝ)(l:ℕ):(lowReal Δ l:ℂ)=low (Δ:ℂ) (l:ℂ):=by
  simp [lowReal,low]

def highSeedSlope(Δ s:ℝ)(l:ℕ)(z:ℂ):ℂ:=(1/2:ℝ) • seedParameterDerivative (highReal Δ l) s z
def lowSeedSlope(Δ s:ℝ)(l:ℕ)(z:ℂ):ℂ:=(1/2:ℝ) • seedParameterDerivative (lowReal Δ l) s z

theorem actual_high_seed_dimension(Δ s:ℝ)(l:ℕ)(H:(l:ℝ)+2<Δ)(hs:0≤s){z:ℂ}
    (Z0:z≠0)(Z:‖z‖<1):
    HasDerivAt (fun t:ℝ=>seed s s (high (t:ℂ) l) z) (highSeedSlope Δ s l z) Δ:=by
  have A:HasDerivAt (fun t:ℝ=>highReal t l) (1/2:ℝ) Δ:=by
    unfold highReal
    exact ((hasDerivAt_id Δ).add_const (l:ℝ)).div_const 2
  have hh:0<highReal Δ l:=by unfold highReal;linarith [Nat.cast_nonneg (α:=ℝ) l]
  have D:=(actual_seed_parameter_derivative (highReal Δ l) s hh hs Z0 Z).scomp Δ A
  simpa only [Function.comp_def,highReal_cast,highSeedSlope] using D

theorem actual_low_seed_dimension(Δ s:ℝ)(l:ℕ)(H:(l:ℝ)+2<Δ)(hs:0≤s){z:ℂ}
    (Z0:z≠0)(Z:‖z‖<1):
    HasDerivAt (fun t:ℝ=>seed s s (low (t:ℂ) l) z) (lowSeedSlope Δ s l z) Δ:=by
  have A:HasDerivAt (fun t:ℝ=>lowReal t l) (1/2:ℝ) Δ:=by
    unfold lowReal
    exact (((hasDerivAt_id Δ).sub_const (l:ℝ)).sub_const 2).div_const 2
  have hh:0<lowReal Δ l:=by unfold lowReal;linarith
  have D:=(actual_seed_parameter_derivative (lowReal Δ l) s hh hs Z0 Z).scomp Δ A
  simpa only [Function.comp_def,lowReal_cast,lowSeedSlope] using D

def DOParameterDerivative(Δ s:ℝ)(l:ℕ)(z y:ℂ):ℂ:=
  pref z y*(highSeedSlope Δ s l z*seed s s (low (Δ:ℂ) l) y+
    seed s s (high (Δ:ℂ) l) z*lowSeedSlope Δ s l y-
    lowSeedSlope Δ s l z*seed s s (high (Δ:ℂ) l) y-
    seed s s (low (Δ:ℂ) l) z*highSeedSlope Δ s l y)

theorem actual_DO_dimension_derivative(Δ s:ℝ)(l:ℕ)(H:(l:ℝ)+2<Δ)(hs:0≤s)
    {z y:ℂ}(Z0:z≠0)(Y0:y≠0)(Z:‖z‖<1)(Y:‖y‖<1):
    HasDerivAt (fun t:ℝ=>dolanOsborn s s (t:ℂ) l z y) (DOParameterDerivative Δ s l z y) Δ:=by
  have A:=actual_high_seed_dimension Δ s l H hs Z0 Z
  have B:=actual_low_seed_dimension Δ s l H hs Y0 Y
  have C:=actual_low_seed_dimension Δ s l H hs Z0 Z
  have D:=actual_high_seed_dimension Δ s l H hs Y0 Y
  have J:=((A.mul B).sub (C.mul D)).const_mul (pref z y)
  unfold dolanOsborn block alternating DOParameterDerivative
  convert J using 1
  ring

#print axioms actual_DO_dimension_derivative
end AdS5CFT4.SUSY.MarginalSpin
