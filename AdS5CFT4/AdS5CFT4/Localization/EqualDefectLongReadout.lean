import AdS5CFT4.Localization.EqualDefectSpinOne
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! # Lowest-twist unprotected long-superprimary weighted coefficient
Inputs: 2011.04678 Eq.(2.18),(A.7),(A.10) allow long primary R-rank
zero and its four R-rank-one descendants. Original author's v3
anc/notebook.nb, SHA256 1b5d503f25ca71d939a7b59ecd8cfc492c3957cd7f8c1017ed8a936f33e0267d,
contains the relative coefficient η̂_2,1 = −1+1/(1−k+s+Δ).
We use that exact published superblock coefficient, not a fitted
value from 2108.13432 Eq.(3.36). Integer baseline twist and valid
perturbative defect block expansion/readout remain physical inputs.
The actual measured logarithm and its angular normalization have
already been proved independently. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.UnequalDefect.Equal

def R1Desc(level:ℕ)(shift:ℤ):Prop:=
  (level=1∨level=3) ∧ (shift=1∨shift=(-1))

/-- Of the actual R=1 long descendants, only the upper-spin level-one
descendant can land at twist two, provided the integer primary twist
is at least one. Higher radial descendants increment twist by two. -/
theorem unique_twist_two {τ level n:ℕ}{shift:ℤ}(T:1≤τ)(D:R1Desc level shift)
    (E:(τ:ℤ)+level+2*(n:ℤ)-shift=2):
    τ=2 ∧ level=1 ∧ shift=1 ∧ n=0:=by
  rcases D with ⟨L,P⟩
  rcases L with L|L <;> rcases P with P|P <;> subst level <;> subst shift <;> omega

def etaHat21 (Δ s k:ℝ):ℝ:=-1+1/(1-k+s+Δ)
def canonicalEta(s:ℕ):ℝ:= -2*etaHat21 ((s:ℝ)+2) s 0

/-- The R-polynomial convention in Eq.(A.7) of the older paper is
(-2σ)^K times the terminating Gauss series, rather than σ^K.
For K=1 this gives exactly −2 times our σ−1. -/
theorem R1_normalization {σ:ℝ}(H:σ≠0):
    (-2*σ)*(1+((-2:ℝ)*(-1)/(-4))*(2/σ))=(-2)*h1 σ:=by
  unfold h1
  field_simp [H]
  ring

theorem canonical_eta_value(s:ℕ):
    canonicalEta s=4*((s:ℝ)+1)/(2*(s:ℝ)+3):=by
  unfold canonicalEta etaHat21
  have E:1-0+(s:ℝ)+(s+2)=2*(s:ℝ)+3:=by ring
  rw [E]
  field_simp [show 2*(s:ℝ)+3≠0 by positivity]
  ring

/-- Actual leading radial logarithm induced by a moving dimension;
derivative of the coefficient of the radial series affects only
its analytic prefactor at this leading radial power. -/
theorem actual_radial_log_jet {r:ℝ}(R:0<r)(Δ γ:ℝ):
    HasDerivAt (fun t:ℝ ↦exp ((Δ+t*γ)*log r))
      (γ*r^Δ*log r) 0:=by
  have I:HasDerivAt (fun t:ℝ=>t) 1 0:=hasDerivAt_id _
  have J:=(((I.mul_const γ).const_add Δ).mul_const (log r)).exp
  convert J using 1
  · simp only [zero_mul,add_zero,one_mul,Real.rpow_def_of_pos R]
    ring_nf

/-- q is the sum of b²γ over all degenerate twist-two long primaries
of spin s, in the common √λ/N² units. The hypothesis is precisely
the physical radial-log readout with the source relative descendant
coefficient; not an assumption of its numerical value. -/
theorem lowest_long_weight(s:ℕ)(q:ℝ)
    (Q:Tendsto (fun r:ℝ=>spinProject (s+1) (fun x=>chan1 r x-reg1 r x)/
      (r^(s+1+2)*log r)) (𝓝[>] (0:ℝ)) (𝓝 (canonicalEta s*q))):
    q= -(2*(s:ℝ)+3)/(2*((s:ℝ)+1)):=by
  have H:=all_positive_spin_one_limit (show 0<s+1 by omega)
  have E:=tendsto_nhds_unique H Q
  rw [canonical_eta_value] at E
  have A:2*(s:ℝ)+3≠0:=by positivity
  have B:2*((s:ℝ)+1)≠0:=by positivity
  field_simp [A] at E
  field_simp [B]
  linear_combination -E/2

theorem nonzero_unprotected_negative(s:ℕ)(w γ:ℕ→ℝ)
    (W:∀i,0≤w i)(S:Summable (fun i=>w i*γ i))
    (Q:Tendsto (fun r:ℝ=>spinProject (s+1) (fun x=>chan1 r x-reg1 r x)/
      (r^(s+1+2)*log r)) (𝓝[>] (0:ℝ)) (𝓝 (canonicalEta s*(∑'i,w i*γ i)))):
    ∃i,0<w i ∧ γ i<0:=by
  have V:=lowest_long_weight s (∑'i,w i*γ i) Q
  have N:(∑'i,w i*γ i)<0:=by
    rw [V]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  by_contra! H
  have P:0≤∑' i,w i*γ i:=tsum_nonneg (fun i=>by
    rcases eq_or_lt_of_le (W i) with E|E
    · rw [←E,zero_mul]
    · exact mul_nonneg (W i) (H i E))
  exact (not_lt_of_ge P) N

#print axioms unique_twist_two
#print axioms actual_radial_log_jet
#print axioms lowest_long_weight
#print axioms nonzero_unprotected_negative
end AdS5CFT4.Localization.UnequalDefect.Equal
