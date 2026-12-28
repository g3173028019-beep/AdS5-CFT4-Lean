import AdS5CFT4.Localization.MassRadialTwoLoop
/-! # Check the two independently obtained radial coefficients against
the published spectral-depth recursion. PPR arXiv:2209.06639 Eq.(6.8)
and (6.10), divided by the depth-one overlap with R₂=d/2, yield the
scalar recurrence below at even p=2n. We do not use it to derive the
Cartan answer. Its exact values at the first two perturbative poles
s=2 and s=3 agree with the actual normalized matrix coefficients.
-/
noncomputable section
open Real
namespace AdS5CFT4.Localization.MassLocal

def spectralFactor(d z:ℝ):ℕ→ℝ
  | 0=>0
  | 1=>1
  | n+2=>
    (((2*(n:ℝ)+3)*d+4*(n+1:ℕ)^2-2*z*(1-z))*spectralFactor d z (n+1)-
      (n+1:ℕ)*(d+2*(n:ℝ))*spectralFactor d z n+d)/
      ((n+2:ℕ)*(d+2*(n:ℝ)+2))

theorem spectral_two{d:ℝ}(D:0<d)(n:ℕ):spectralFactor d 2 n=n:=by
  induction n using Nat.twoStepInduction with
  | zero=>rfl
  | one=>rfl
  | more n H J=>
    rw [spectralFactor,H,J]
    push_cast
    have A:d+2*(n:ℝ)+2≠0:=by positivity
    field_simp [A]
    ring

def relativeDepth(d:ℝ)(n:ℕ):ℝ:=(n:ℝ)*(d+2*n)/(d+2)

theorem spectral_three{d:ℝ}(D:0<d)(n:ℕ):spectralFactor d 3 n=relativeDepth d n:=by
  induction n using Nat.twoStepInduction with
  | zero=>simp [spectralFactor,relativeDepth]
  | one=>
    have A:d+2≠0:=by positivity
    simp [spectralFactor,relativeDepth,A]
  | more n H J=>
    rw [spectralFactor,H,J]
    unfold relativeDepth
    push_cast
    have A:d+2*(n:ℝ)+2≠0:=by positivity
    have B:d+2≠0:=by positivity
    field_simp [A,B]
    ring

theorem finite_rank_spectral_three{N:ℕ}(N2:2≤N)(n:ℕ):
    spectralFactor (ChiralQuadratic.d N) 3 n=relative2 N n:=by
  have H:(2:ℝ)≤N:=by exact_mod_cast N2
  have D:0<ChiralQuadratic.d N:=by unfold ChiralQuadratic.d;nlinarith
  rw [spectral_three D]
  unfold relativeDepth relative2 ChiralQuadratic.d
  ring

#print axioms spectral_two
#print axioms spectral_three
#print axioms finite_rank_spectral_three
end AdS5CFT4.Localization.MassLocal
