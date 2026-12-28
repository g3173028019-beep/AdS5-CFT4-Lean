import AdS5CFT4.Localization.EqualDefectLongReadout
/-! Independent rank-two and singlet checks of the same lowest-twist
superprimary readout. The additional relative coefficients are taken
from the original 2011.04678v3 ancestor notebook (same hash as
LongReadout), not inferred from Eq.(3.36) or the measured limits.
The actual representation selection and perturbative block/OPE
interpretation remain physical inputs. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.UnequalDefect.Equal

def etaHat41(Δ s k:ℝ):ℝ:=(1+k+s-Δ)*(k-s-Δ)/((-1+k-s-Δ)*(k+s-Δ))
def etaHat5(Δ s k:ℝ):ℝ:= -((k-s-Δ)*(3+k+s+Δ))/((1-k+s+Δ)*(4+k+s+Δ))
def canonicalEtaR2(s:ℕ):ℝ:=4*etaHat41 ((s:ℝ)+2) s 0
def primaryWeight(s:ℕ):ℝ:= -(2*(s:ℝ)+3)/(2*((s:ℝ)+1))

/-- Old ĥ₂ equals 4× the actual R rank-two polynomial. -/
theorem R2_normalization {σ:ℝ}(H:σ≠0):
    (-2*σ)^2*(1+((-3:ℝ)*(-2)/(-6))*(2/σ)+
        ((-3)*(-2)*(-2)*(-1))/((-6)*(-5)*2)*(2/σ)^2)=4*h2 σ:=by
  unfold h2
  field_simp [H]
  ring

theorem etaR2_same(s:ℕ):canonicalEtaR2 s=canonicalEta s:=by
  unfold canonicalEtaR2 etaHat41
  rw [canonical_eta_value]
  have A: -1+0-(s:ℝ)-(s+2)= -(2*(s:ℝ)+3):=by ring
  have B:0+(s:ℝ)-(s+2)= -2:=by ring
  rw [A,B]
  field_simp [show 2*(s:ℝ)+3≠0 by positivity]
  ring

/-- The only R-rank-two descendant of a permitted long k=0 has level
two and unchanged transverse spin; twist four therefore uniquely
comes from primary twist two and radial descendant number zero. -/
theorem R2_unique_twist_four {τ level n:ℕ}{shift:ℤ}(T:1≤τ)(L:level=2)(P:shift=0)
    (E:(τ:ℤ)+level+2*(n:ℤ)-shift=4):τ=2 ∧ n=0:=by
  subst level;subst shift;omega

theorem R2_independent_weight {s:ℕ}(S:1<s)(q:ℝ)
    (Q:Tendsto (fun r:ℝ=>spinProject s (fun x=>chan2 r x-reg2 r x)/(r^(s+4)*log r))
      (𝓝[>] (0:ℝ)) (𝓝 (canonicalEtaR2 s*q))):
    q=primaryWeight s:=by
  have E:=tendsto_nhds_unique (measured_log_limits S).1 Q
  rw [etaR2_same,canonical_eta_value] at E
  unfold primaryWeight
  have A:2*(s:ℝ)+3≠0:=by positivity
  have B:2*((s:ℝ)+1)≠0:=by positivity
  field_simp [A] at E
  field_simp [B]
  linear_combination -E/2

def R0Desc(level:ℕ)(shift:ℤ):Prop:=
  (level=0∧shift=0)∨(level=2∧(shift=(-2)∨shift=0∨shift=2))∨(level=4∧shift=0)
theorem R0_unique_twist_two {τ level n:ℕ}{shift:ℤ}(T:1≤τ)(D:R0Desc level shift)
    (E:(τ:ℤ)+level+2*(n:ℤ)-shift=2):
    τ=2 ∧ n=0 ∧ ((level=0∧shift=0)∨(level=2∧shift=2)):=by
  rcases D with ⟨L,P⟩|⟨L,P⟩|⟨L,P⟩
  · subst level;subst shift;omega
  · rcases P with P|P|P <;> subst level <;> subst shift <;> omega
  · subst level;subst shift;omega

/-- At spin j+2 the actual singlet logarithm is fed by the spin
j+2 primary and the same-twist spin j upper level-two descendant. -/
theorem singlet_consistency(j:ℕ):
    primaryWeight (j+2)+etaHat5 ((j:ℝ)+2) j 0*primaryWeight j= -2:=by
  unfold primaryWeight etaHat5
  push_cast
  have A:1-0+(j:ℝ)+(j+2)=2*j+3:=by ring
  have B:4+0+(j:ℝ)+(j+2)=2*j+6:=by ring
  rw [A,B]
  have C:2*(j:ℝ)+3≠0:=by positivity
  have D:2*(j:ℝ)+6≠0:=by positivity
  have E:2*((j:ℝ)+1)≠0:=by positivity
  have F:2*((j:ℝ)+2+1)≠0:=by positivity
  field_simp [C,D,E,F]
  ring

theorem measured_singlet_same(j:ℕ):
    Tendsto (fun r:ℝ=>spinProject (j+2) (fun x=>chan0 r x-reg0 r x)/(r^(j+2+2)*log r))
      (𝓝[>] (0:ℝ)) (𝓝 (primaryWeight (j+2)+etaHat5 ((j:ℝ)+2) j 0*primaryWeight j)):=by
  rw [singlet_consistency]
  exact (measured_log_limits (show 1<j+2 by omega)).2.2

#print axioms etaR2_same
#print axioms R2_independent_weight
#print axioms measured_singlet_same
end AdS5CFT4.Localization.UnequalDefect.Equal
