import AdS5CFT4.Perturbative.HHLMarginalIntegral

/-! # Recover the CFT marginal diagonal OPE coefficient, with contact freedom

The physical input is that the integrated marginal insertion reproduces
the logarithmic coupling derivative of a normalized heavy two-point
function up to terms sublinear in the UV logarithm.  Do not assume the
desired coefficient. Unknown scale-independent operator normalizations
are allowed to vary smoothly with the coupling. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HHL
open AdS5CFT4.Protected.Witten MeasureTheory Set Real Filter
open scoped Topology

def logTwo (offset Δ:ℝ→ℝ) (L lam:ℝ):=offset lam-2*Δ lam*L
def integratedOPE (a b:E4) (C L:ℝ):=∫y:E4,C*split (exp (-L)) (exp L) a b y
def wardError (a b:E4) (offset Δ:ℝ→ℝ) (lam C L:ℝ):=
  (lam*deriv (logTwo offset Δ L) lam-integratedOPE a b C L)/L

theorem ward_slope {a b:E4} (B:b≠a) {offset Δ:ℝ→ℝ} {lam C O D:ℝ}
    (N:HasDerivAt offset O lam) (G:HasDerivAt Δ D lam) :
    Tendsto (wardError a b offset Δ lam C) atTop (𝓝 (-2*lam*D-4*π^2*C)):=by
  have I (L:ℝ) (h:0≤L):integratedOPE a b C L=C*(4*π^2*L):=by
    unfold integratedOPE;rw [integral_const_mul,symmetric_log B h]
  have J (L:ℝ):deriv (logTwo offset Δ L) lam=O-2*D*L:=(N.sub ((G.const_mul 2).mul_const L)).deriv
  have U:Tendsto (fun L:ℝ=>(lam*O)*L⁻¹+(-2*lam*D-4*π^2*C)) atTop (𝓝 (-2*lam*D-4*π^2*C)):=by
    simpa using (tendsto_inv_atTop_zero.const_mul (lam*O)).add_const (-2*lam*D-4*π^2*C)
  apply U.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with L h
  unfold wardError;rw [I L h.le,J];field_simp [h.ne'];ring

theorem marginal_diagonal_iff {a b:E4} (B:b≠a) {offset Δ:ℝ→ℝ} {lam C O D:ℝ}
    (N:HasDerivAt offset O lam) (G:HasDerivAt Δ D lam) :
    Tendsto (wardError a b offset Δ lam C) atTop (𝓝 0) ↔
    C= -(lam*D)/(2*π^2):=by
  have U:=ward_slope (C:=C) B N G
  constructor
  · intro H;have T:=tendsto_nhds_unique U H
    field_simp [pi_ne_zero];linarith
  · intro K;convert U using 2
    rw [K];field_simp [pi_ne_zero];ring

end AdS5CFT4.Perturbative.HHL
#print axioms AdS5CFT4.Perturbative.HHL.marginal_diagonal_iff
