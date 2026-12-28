import AdS5CFT4.Perturbative.HHLWorldsheet
import AdS5CFT4.Perturbative.HHLMarginalWard
import AdS5CFT4.Protected.ScalarPoissonEquation

/-! # A non-BPS local heavy–heavy–Lagrangian structure constant

The physical vertex input is the leading, zero-KK dilaton coupling of the
Einstein-frame string: vary exp(φ/2) multiplying the actual Polyakov density;
a normalized boundary source induces the checked 4d Dirichlet propagator.
The Euclidean normalized insertion carries the minus sign of exp(−S).
No fixed-charge derivative or final OPE coefficient enters the vertex. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HHL
open AdS5CFT4.Protected.Witten Real Filter MeasureTheory CircularString
open scoped Interval Topology
set_option linter.unusedSimpArgs false

def cart (x:Vec):E4:=WithLp.toLp 2 x
theorem cart_sq (x y:Vec) : dist (cart x) (cart y)^2=squareDistance x y:=by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq];rfl

def bulkPull (r κ:ℝ) (c v y:Vec) (τ:ℝ):=
  boundaryPeak 4 (height r κ τ) (cart (position c v κ τ)) (cart y)
theorem massless_pull (r κ:ℝ) (c v y:Vec) (τ:ℝ):
    bulkPull r κ c v y τ=(6/π^2)*pull r κ c v y τ:=by
  unfold bulkPull boundaryPeak scalarBulkKernel pull
  simp only [sub_self,rpow_zero,one_mul,cart_sq]
  rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,rpow_natCast,div_eq_mul_inv,source_prefactor (by norm_num)]
  norm_num;ring
theorem normalized_massless {z:ℝ} (hz:0<z) (x y:E4):
    kleinGordon 4 z x y=0 ∧ (∫u:E4,boundaryPeak 4 z x u)=1:=
  ⟨by rw [true_bulk_equation hz];ring,boundaryPeak_integral (by norm_num) hz x⟩

def sigmaTrace (r κ ω m:ℝ) (c v:Vec) (τ σ:ℝ):=
  adsKinetic r κ c v τ+(induced ω m τ σ tV tV+induced ω m τ σ sV sV).re
def localAction (lam r κ ω m:ℝ) (c v:Vec) (τ σ φ:ℝ):=
  (sqrt lam/(4*π))*exp (φ/2)*sigmaTrace r κ ω m c v τ σ
def vertex (lam r κ ω m:ℝ) (c v y:Vec):=
  -(∫τ:ℝ,∫σ in (0:ℝ)..2*π,deriv (localAction lam r κ ω m c v τ σ) 0*bulkPull r κ c v y τ)
def coupling (lam κ m:ℝ):= -(sqrt lam*m^2)/(4*π^2*κ)

theorem action_variation (lam κ ω m:ℝ) {r:ℝ} (R:0<r) (c v:Vec) (V:normSq v=r^2)
    (G:κ^2=ω^2+m^2) (τ σ:ℝ):
    deriv (localAction lam r κ ω m c v τ σ) 0=sqrt lam*m^2/(4*π):=by
  have D:=((((hasDerivAt_id (0:ℝ)).div_const 2).exp.const_mul (sqrt lam/(4*π))).mul_const (sigmaTrace r κ ω m c v τ σ)).deriv
  change deriv (localAction lam r κ ω m c v τ σ) 0=_ at D
  rw [D,sigmaTrace,speed R κ c v V,(wick_metric ω m τ σ).1,(wick_metric ω m τ σ).2.1]
  norm_num [Complex.add_re,←Complex.ofReal_pow];rw [G];ring

theorem shape_sites {r:ℝ} (c v y:Vec) (V:normSq v=r^2):
    cftShape (cart (heavy c v 1)) (cart (heavy c v (-1))) (cart y)=
    (2*r)^4/(squareDistance (heavy c v 1) y^2*squareDistance (heavy c v (-1)) y^2):=by
  have G:squareDistance (heavy c v (-1)) (heavy c v 1)=4*normSq v:=by
    unfold squareDistance heavy normSq;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
  unfold cftShape
  simp only [show ∀x:ℝ,x^4=(x^2)^2 by intro;ring,dist_comm (cart y),cart_sq,G,V]
  ring
theorem circular_vertex {r κ:ℝ} (R:0<r) (K:0<κ) (lam ω m:ℝ) (c v y:Vec) (V:normSq v=r^2)
    (A:0<squareDistance (heavy c v 1) y) (B:0<squareDistance (heavy c v (-1)) y)
    (G:pullback κ ω m 0 0 1 0 1 0+pullback κ ω m 0 0 0 1 0 1=0):
    vertex lam r κ ω m c v y=coupling lam κ m*cftShape (cart (heavy c v 1)) (cart (heavy c v (-1))) (cart y):=by
  have E:κ^2=ω^2+m^2:=(virasoro κ ω m 0 0).2.mp G
  have F (τ:ℝ) : (∫σ in (0:ℝ)..2*π,deriv (localAction lam r κ ω m c v τ σ) 0*bulkPull r κ c v y τ)=
      ((sqrt lam*m^2)/2*(6/π^2))*pull r κ c v y τ:=by
    simp_rw [action_variation lam κ ω m R c v V E,massless_pull,intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul];field_simp [pi_ne_zero];ring
  unfold vertex;simp_rw [F];rw [integral_const_mul,(pull_shape R K c v y V A B).2,shape_sites c v y V];unfold coupling
  ring

end AdS5CFT4.Perturbative.HHL
#print axioms AdS5CFT4.Perturbative.HHL.circular_vertex
