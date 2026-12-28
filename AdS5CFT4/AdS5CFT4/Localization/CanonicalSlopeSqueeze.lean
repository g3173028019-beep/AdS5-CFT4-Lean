import AdS5CFT4.Localization.CanonicalD5Response
/-! # Ordered actual exterior Wilson derivative from genuine value limits
All finite-source convexity and differentiability are proved for
the literal exterior Gaussian-Weyl character. Given the fixed-rank
value limits and their strong-source limit (proved independently
in CanonicalD5Bridge), two actual secant slopes squeeze its finite
derivative in the same ordered sense. The math is independently
checked without restoring the historical 25-module planar closure.
-/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.CanonicalSlopeSqueeze
open CanonicalD5Response
theorem derivative_ordered (k:ℕ→ℕ)(F:ℝ→ℝ)(c:ℝ)
    (fixed:∀ b:ℝ,0<b → Tendsto (fun N ↦sourceRate N (k N) b/b) atTop (𝓝 (F b)))
    (strong:Tendsto F atTop (𝓝 c))
    {ε:ℝ}(E:0<ε):
    ∀ᶠb:ℝ in atTop,∀ᶠN:ℕ in atTop,|deriv (sourceRate N (k N)) b-c|<ε:=by
  have H:=strong
  obtain ⟨R,HR⟩:=Metric.tendsto_atTop.1 H (ε/8) (by positivity)
  filter_upwards [eventually_gt_atTop (max 0 (2*R))] with b B
  have B0:0<b:=(le_max_left _ _).trans_lt B
  have BR:2*R<b:=(le_max_right _ _).trans_lt B
  have L1:|F (b/2)-c|<ε/8:=by
    simpa [Real.dist_eq] using HR (b/2) (by linarith)
  have L2:|F b-c|<ε/8:=by
    simpa [Real.dist_eq] using HR b (by linarith)
  have L3:|F (2*b)-c|<ε/8:=by
    simpa [Real.dist_eq] using HR (2*b) (by linarith)
  have J1:∀ᶠN:ℕ in atTop,|sourceRate N (k N) (b/2)/(b/2)-F (b/2)|<ε/8:=by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.1 (fixed (b/2) (by positivity)) (ε/8) (by positivity)
  have J2:∀ᶠN:ℕ in atTop,|sourceRate N (k N) b/b-F b|<ε/8:=by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.1 (fixed b B0) (ε/8) (by positivity)
  have J3:∀ᶠN:ℕ in atTop,|sourceRate N (k N) (2*b)/(2*b)-F (2*b)|<ε/8:=by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.1 (fixed (2*b) (by positivity)) (ε/8) (by positivity)
  filter_upwards [J1,J2,J3] with N P1 P2 P3
  let f:=sourceRate N (k N)
  have C:ConvexOn ℝ univ f:=sourceRate_convex N (k N)
  have D:DifferentiableAt ℝ f b:=sourceRate_diff N (k N) b
  have SL:=C.slope_le_deriv (mem_univ (b/2)) (mem_univ b) (show b/2<b by linarith) D
  have SR:=C.deriv_le_slope (mem_univ b) (mem_univ (2*b)) (show b<2*b by linarith) D
  rw [slope_def_field,show (f b-f (b/2))/(b-b/2)=2*(f b/b)-f (b/2)/(b/2) by field_simp [B0.ne'] <;>ring] at SL
  rw [slope_def_field,show (f (2*b)-f b)/(2*b-b)=2*(f (2*b)/(2*b))-f b/b by field_simp [B0.ne'] <;>ring] at SR
  change |f (b/2)/(b/2)-F (b/2)|<ε/8 at P1
  change |f b/b-F b|<ε/8 at P2
  change |f (2*b)/(2*b)-F (2*b)|<ε/8 at P3
  change |deriv f b-c|<ε
  rw [abs_lt] at P1 P2 P3 L1 L2 L3 ⊢
  constructor <;>linarith [P1.1,P1.2,P2.1,P2.2,P3.1,P3.2,L1.1,L1.2,L2.1,L2.2,L3.1,L3.2]
def responseScale(N k:ℕ)(b:ℝ):ℝ:=deriv (sourceRate N k) b/(4*π^2)
theorem normalized_ordered (k:ℕ→ℕ)(F:ℝ→ℝ)(c:ℝ)
    (fixed:∀ b:ℝ,0<b → Tendsto (fun N ↦sourceRate N (k N) b/b) atTop (𝓝 (F b)))
    (strong:Tendsto F atTop (𝓝 c)){ε:ℝ}(E:0<ε):
    ∀ᶠb:ℝ in atTop,∀ᶠN:ℕ in atTop,|responseScale N (k N) b-c/(4*π^2)|<ε:=by
  filter_upwards [derivative_ordered k F c fixed strong (ε:=ε*(4*π^2)) (by positivity)] with b H
  filter_upwards [H] with N P
  unfold responseScale
  rw [←sub_div,abs_div,abs_of_pos (by positivity : 0<4*π^2),div_lt_iff₀ (by positivity)]
  exact P
#print axioms derivative_ordered
#print axioms normalized_ordered
end AdS5CFT4.Localization.CanonicalSlopeSqueeze
