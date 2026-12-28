import AdS5CFT4.Protected.HighSpinLongSecondDivergence
import Mathlib.Tactic.FieldSimp

/-! Selected weakly-broken current and AdS spin-s mass read.
The Fronsdal/Fierz-Pauli mass parameter at spin s≥1 (relative to
the massless AdS curvature shift) satisfies m²L²=(Δ+s−2)(Δ−s−2)
as an independent free higher-spin representation input. No
interacting higher-spin bulk action or all-sector mixing is assumed.
Compare the actual ordinary double-divergence coefficient, with
the Thomas source normalization removed by s^4. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.Long
open Filter
open scoped Topology
def ordinaryDivNorm(s Δ:ℝ):ℝ:=
  2*(Δ-s-2)*(2*s*Δ-s^2-2*s+1)/s^2
lemma ordinaryDivNorm_read(s γ:ℝ):ordinaryDivNorm s (s+2+γ)=
    2*γ*((s+1)^2+2*s*γ)/s^2:=by unfold ordinaryDivNorm;ring
theorem ordinaryDivNorm_positive(s γ:ℝ)(hs:0<s)(hg:0<γ):
    0<ordinaryDivNorm s (s+2+γ):=by rw [ordinaryDivNorm_read];positivity
theorem ordinaryDivNorm_short(s:ℝ):ordinaryDivNorm s (s+2)=0:=by unfold ordinaryDivNorm;ring
/-- The coefficient of the real-coordinate double Thomas divergence
is normalized by s² at each insertion, precisely the ordinary
divergence on the unique symmetric-traceless rank-s tensor. -/
theorem actual_ordinary_divergence(x:R4)(h:0<qR x)(z w:Vec)(k:ℕ)(Δ:ℝ)(hz:b x z=0)(hw:b x w=0):
    -(∑i:Fin 4,deriv (fun t=>secondField (step x i t) z w k Δ i) 0)/(k+2:ℂ)^4=
      (ordinaryDivNorm (k+2:ℝ) Δ:ℂ)*weight x (Δ+1)*H x z w^(k+1):=by
  rw [actual_double_divergence x h z w k Δ hz hw]
  unfold secondResult gapCoeff ordinaryDivNorm
  push_cast
  have S:(k+2:ℂ)≠0:=by
    have R:(0:ℝ)<(k+2:ℝ):=by positivity
    exact_mod_cast R.ne'
  field_simp [S] <;>ring
def adsMassSq(s Δ:ℝ):ℝ:=(Δ+s-2)*(Δ-s-2)
theorem massive_read(s γ:ℝ):adsMassSq s (s+2+γ)=γ*(2*s+γ):=by unfold adsMassSq;ring
theorem mass_short(s:ℝ):adsMassSq s (s+2)=0:=by unfold adsMassSq;ring
theorem mass_long(s γ:ℝ)(hs:0<s)(hg:0<γ):0<adsMassSq s (s+2+γ):=by rw [massive_read];positivity
theorem relative_breaking(s γ:ℝ)(hs:0<s)(hg:0<γ):
    ordinaryDivNorm s (s+2+γ)/adsMassSq s (s+2+γ)=
      2*((s+1)^2+2*s*γ)/(s^2*(2*s+γ)):=by
  rw [ordinaryDivNorm_read,massive_read]
  field_simp [hs.ne',hg.ne',show 0<2*s+γ by positivity] <;>ring
#print axioms actual_ordinary_divergence
#print axioms massive_read
#print axioms relative_breaking
end AdS5CFT4.Protected.HighSpin.Long
