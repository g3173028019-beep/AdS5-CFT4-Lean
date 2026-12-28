import AdS5CFT4.Perturbative.HHLMarginalIntegral
/-! # Real four-dimensional one-loop quartic face with its physical units
κ is the coefficient of the stripped matrix propagator, paired with
−Tr[Φ,Φ]²/(4κ). In the Minahan–Zarembo convention Tr(TᵃTᵇ)=δᵃᵇ/2
and kinetic Tr(∂Φ)²/gYM², κ=gYM²/2. Form the ratio of the four actual
propagators to the two tree lines, not a model radial residue. The same
conformal ratio cutoff regulates both ends; half the two-point logarithm
is the anomalous dimension. No gauge or fermion loop is evaluated here. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SO6
open AdS5CFT4.Protected.Witten AdS5CFT4.Perturbative.HHL Real MeasureTheory Set
set_option linter.unusedSimpArgs false
def prop (κ:ℝ) (a b:E4):=κ/(4*π^2*dist b a^2)
def bubble (κ L:ℝ) (a b y:E4):=
  if dist y b/dist y a∈Ioc (exp (-L)) (exp L)
  then (prop κ a y)^2*(prop κ b y)^2/(prop κ a b)^2 else 0
theorem bubble_separated {κ:ℝ} (K:0<κ) (L:ℝ) {a b y:E4} (h:b≠a) (A:y≠a) (B:y≠b):
    bubble κ L a b y=κ^2/(16*π^4)*split (exp (-L)) (exp L) a b y:=by
  unfold bubble split;split_ifs
  · unfold prop cftShape
    field_simp [K.ne',pi_ne_zero,(dist_pos.mpr h).ne',(dist_pos.mpr A).ne',(dist_pos.mpr B).ne'] <;>ring
  · simp
theorem bubble_full {κ L:ℝ} (K:0<κ) (l:0≤L) {a b:E4} (h:b≠a):
    (∫y:E4,bubble κ L a b y)=κ^2*L/(4*π^2):=by
  calc _=∫y:E4,κ^2/(16*π^4)*split (exp (-L)) (exp L) a b y:=by
          apply integral_congr_ae;filter_upwards [volume.ae_ne a,volume.ae_ne b] with y A B;exact bubble_separated K L h A B
       _=_:=by rw [integral_const_mul,symmetric_log h l];field_simp [pi_ne_zero];ring
/-- Bare propagator convention g denotes gYM² (not gYM). The sign here
is the positive counterterm / anomalous dimension, opposite to expansion
of exp(−S) in the bare two-point correlator. -/
theorem scalar_link_log (N:ℕ) {g L:ℝ} (G:0<g) (l:0≤L) {a b:E4} (h:b≠a):
    (N:ℝ)/(g/2)*(∫y:E4,bubble (g/2) L a b y)=2*L*(g*N/(16*π^2)):=by
  rw [bubble_full (by positivity) l h];field_simp [G.ne',pi_ne_zero] <;>ring
end AdS5CFT4.Perturbative.SO6
#print axioms AdS5CFT4.Perturbative.SO6.scalar_link_log
