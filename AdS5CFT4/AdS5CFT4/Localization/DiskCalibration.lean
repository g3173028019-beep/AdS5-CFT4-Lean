import AdS5CFT4.Localization.WilsonDisk

/-! # Global minimality of the circular string cap in a graph class
We vary the logarithmic polar radius, and independently the two remaining
transverse AdS coordinates, as functions of both surface coordinates.
The area uses the actual five-dimensional tangent Gram determinant.
Parallel projection contracts every two-area even when the tangents are
not orthogonal. This proves a global comparison, not just stationarity.
No claim about arbitrary immersed worldsheets/topology is made. -/
open Real Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.WilsonDisk
open AdS4CFT3.AnnularRT

def lift (p : UpperCoord) (x y : ℝ) : Point := ![p.x,p.y,x,y,p.z]

theorem lift_metric (p u v : UpperCoord) (x y a b c d : ℝ) :
    metric (lift p x y) (lift u a b) (lift v c d) =
      (dot3 u v+a*c+b*d)/p.z^2 := by
  simp [metric,lift,dot3,Fin.sum_univ_succ]; ring

/-- The seven exterior minors involving one of the two transverse coordinates. -/
private def transverseGram (u v : UpperCoord) (a b c d : ℝ) :=
  (u.x*c-v.x*a)^2+(u.y*c-v.y*a)^2+(u.z*c-v.z*a)^2+
  (u.x*d-v.x*b)^2+(u.y*d-v.y*b)^2+(u.z*d-v.z*b)^2+(a*d-b*c)^2

theorem projection_contraction (p u v : UpperCoord) (x y a b c d : ℝ) :
    areaGram p u v ≤ areaElement (lift p x y) (lift u a b) (lift v c d) := by
  unfold areaGram areaElement
  simp only [hyperMetric,lift_metric]
  apply sqrt_le_sqrt
  have id : (dot3 u u+a^2+b^2)*(dot3 v v+c^2+d^2)-(dot3 u v+a*c+b*d)^2 =
    dot3 u u*dot3 v v - (dot3 u v)^2 + transverseGram u v a b c d := by
    unfold transverseGram dot3;ring
  have h : 0 ≤ transverseGram u v a b c d := by unfold transverseGram; positivity
  simp only [div_mul_div_comm,div_pow,← sq,← sub_div]
  rw [id]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right h) (sq_nonneg _)

/-- u=log of the projected Euclidean radius; x₃,x₄ are unconstrained real graph functions. -/
structure WorldGraph where
  u : ℝ → ℝ → ℝ
  x : ℝ → ℝ → ℝ
  y : ℝ → ℝ → ℝ

def worldPoint (g : WorldGraph) (t θ : ℝ) : Point :=
  lift (polarPoint t (g.u t θ) θ) (g.x t θ) (g.y t θ)
def velocityT (g : WorldGraph) (t θ : ℝ) : Point :=
  fun i ↦ deriv (fun s ↦ worldPoint g s θ i) t
def velocityAngle (g : WorldGraph) (t θ : ℝ) : Point :=
  fun i ↦ deriv (fun s ↦ worldPoint g t s i) θ
def worldDensity (g : WorldGraph) (t θ : ℝ) :=
  areaElement (worldPoint g t θ) (velocityT g t θ) (velocityAngle g t θ)
def worldArea (g : WorldGraph) (c : ℝ) :=
  ∫ t in c..1, ∫ θ in (0:ℝ)..(2*π), worldDensity g t θ

/-- Interior graph derivatives; radial polar coordinates are singular on the cap axis. -/
structure RegularAt (g : WorldGraph) (t θ : ℝ) : Prop where
  ut : DifferentiableAt ℝ (fun s ↦ g.u s θ) t
  ua : DifferentiableAt ℝ (g.u t) θ
  xt : DifferentiableAt ℝ (fun s ↦ g.x s θ) t
  xa : DifferentiableAt ℝ (g.x t) θ
  yt : DifferentiableAt ℝ (fun s ↦ g.y s θ) t
  ya : DifferentiableAt ℝ (g.y t) θ

theorem world_tangentT {g : WorldGraph} {t θ : ℝ} (ht : t∈Ioo (0:ℝ) 1) (h : RegularAt g t θ) :
    velocityT g t θ =
     lift (polarTangent t (g.u t θ) θ 1 (deriv (fun s ↦ g.u s θ) t) 0)
       (deriv (fun s ↦ g.x s θ) t) (deriv (fun s ↦ g.y s θ) t) := by
  have H := true_polar_tangent (t := fun s : ℝ ↦ s) (u := fun s ↦ g.u s θ)
    (φ := fun _ ↦ θ) ht (hasDerivAt_id' t) h.ut.hasDerivAt (hasDerivAt_const t θ)
  funext i
  fin_cases i <;> first | exact H.x.deriv | exact H.y.deriv | exact H.z.deriv | rfl

theorem world_tangentAngle {g : WorldGraph} {t θ : ℝ} (ht : t∈Ioo (0:ℝ) 1) (h : RegularAt g t θ) :
    velocityAngle g t θ = lift (polarTangent t (g.u t θ) θ 0 (deriv (g.u t) θ) 1)
       (deriv (g.x t) θ) (deriv (g.y t) θ) := by
  have H := true_polar_tangent (t := fun _ : ℝ ↦ t) (u := g.u t) (φ := fun s ↦ s) ht
    (hasDerivAt_const θ t) h.ua.hasDerivAt (hasDerivAt_id' θ)
  funext i
  fin_cases i <;> first | exact H.x.deriv | exact H.y.deriv | exact H.z.deriv | rfl

theorem world_density_lower {g : WorldGraph} {t θ : ℝ} (ht : t∈Ioo (0:ℝ) 1)
    (h : RegularAt g t θ) : 1/t^2 ≤ worldDensity g t θ := by
  rw [worldDensity,world_tangentT ht h,world_tangentAngle ht h]
  refine le_trans ?_ (projection_contraction _ _ _ _ _ _ _ _ _)
  rw [true_angle_area ht]
  refine le_trans ?_ (angular_fiber_lower ht _ _ _ _)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc (1:ℝ) = √(1^2) := by norm_num
       _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (ang_pos ht).le (sq_nonneg _)))

def circularGraph (R : ℝ) : WorldGraph := ⟨fun _ _ ↦ log R,fun _ _ ↦ 0,fun _ _ ↦ 0⟩

theorem circular_point {R : ℝ} (hR : 0<R) (t θ : ℝ) :
    worldPoint (circularGraph R) t θ = body R (R*t) θ := by
  have h : hemisphereR R (R*t) = R*sqrt (1-t^2) := by
    unfold hemisphereR
    rw [show R^2-(R*t)^2=R^2*(1-t^2) by ring,Real.sqrt_mul (sq_nonneg _),sqrt_sq hR.le]
  simp [worldPoint,circularGraph,body,polarPoint,rho,ang,depth,exp_log hR,h,embed,lift]

theorem circular_density (R : ℝ) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) (θ : ℝ) :
    worldDensity (circularGraph R) t θ = 1/t^2 := by
  have reg : RegularAt (circularGraph R) t θ := by constructor <;> exact differentiableAt_const _
  rw [worldDensity,world_tangentT ht reg,world_tangentAngle ht reg]
  simp only [circularGraph,worldPoint,deriv_const']
  change areaElement (embed _) (embed _) (embed _) = _
  rw [embedded_area,true_angle_area ht];simp [angleCost,angularGram]

private theorem capSlice (R : ℝ) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    (∫ θ in (0:ℝ)..(2*π), worldDensity (circularGraph R) t θ) = 2*π*(1/t^2) := by
  simp only [circular_density R ht,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

private theorem slice_integrable {c : ℝ} (hc : 0<c) (hle : c≤1) :
    IntervalIntegrable (fun t : ℝ ↦ 2*π*(1/t^2)) volume c 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hle]
  exact continuousOn_const.mul (continuousOn_const.div (continuous_id.continuousOn.pow 2)
    fun t ht ↦ (show t^2≠0 from pow_ne_zero 2 (hc.trans_le ht.1).ne'))

theorem circular_area {c : ℝ} (hc : 0<c) (hle : c≤1) (R : ℝ) :
    worldArea (circularGraph R) c = 2*π*(1/c-1) := by
  have h := hemisphere_regulated (b := 1) hc hle
  rw [←h,← intervalIntegral.integral_const_mul]
  unfold worldArea
  simp only [intervalIntegral.integral_of_le hle,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  change (∫ θ in (0:ℝ)..(2*π), worldDensity (circularGraph R) t θ) = 2*π*hemisphereArea 1 t
  rw [capSlice R ⟨hc.trans ht.1,ht.2⟩,hemisphere_pullback ⟨hc.trans ht.1,ht.2⟩]

/-- Competitors have a common *physical* boundary circle and a closed axis,
are periodic, and have finite true induced area. No rotational symmetry or
confinement to the H³ plane is required. A finite-cutoff parametrization. -/
structure SpanningGraph (g : WorldGraph) (R c : ℝ) : Prop where
  continuous : ContinuousOn (fun p : ℝ×ℝ ↦ worldPoint g p.1 p.2) (Icc c 1 ×ˢ (univ : Set ℝ))
  rim : ∀ θ, worldPoint g c θ = body R (R*c) θ
  axis : ∀ θ, worldPoint g 1 θ = worldPoint g 1 0
  periodic : ∀ t ∈ Icc c 1, ∀ θ, worldPoint g t (θ+2*π) = worldPoint g t θ
  regular : ∀ t ∈ Ioo c 1, ∀ θ, RegularAt g t θ
  inner : ∀ t ∈ Ioo c 1, IntervalIntegrable (worldDensity g t) volume 0 (2*π)
  outer : IntervalIntegrable (fun t ↦ ∫ θ in (0:ℝ)..(2*π), worldDensity g t θ) volume c 1

theorem circular_spans {R c : ℝ} (hR : 0<R) (hc : 0<c) (hle : c≤1) :
    SpanningGraph (circularGraph R) R c := by
  constructor
  · simp only [circular_point hR]
    apply Continuous.continuousOn
    unfold body embed cylindricalPoint hemisphereR
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  · exact fun θ ↦ circular_point hR _ _
  · intro θ
    simp [circular_point hR,body,hemisphereR,cylindricalPoint]
  · intro t _ θ
    simp [circular_point hR,body,cylindricalPoint]
  · intro t _ θ; constructor <;> exact differentiableAt_const _
  · intro t ht
    simpa only [funext (circular_density R (t := t) ⟨hc.trans ht.1,ht.2⟩)] using
      (intervalIntegrable_const (a := 0) (b := 2*π) (μ := volume) (c := 1/t^2))
  · apply (slice_integrable hc hle).congr_uIoo
    rw [uIoo_of_le hle]
    exact fun t ht ↦ (capSlice R ⟨hc.trans ht.1,ht.2⟩).symm

/-- The circular disk genuinely attains the global minimum over all the
specified two-angle-dependent, transversely moving AdS₅ graph competitors. -/
theorem circular_minimizes {R c : ℝ} (hR : 0<R) (hc : 0<c) (hle : c≤1) :
    SpanningGraph (circularGraph R) R c ∧
    (∀ g : WorldGraph, SpanningGraph g R c →
      worldArea (circularGraph R) c ≤ worldArea g c) := by
  refine ⟨circular_spans hR hc hle,?_⟩
  intro g G
  apply intervalIntegral.integral_mono_on_of_le_Ioo hle (circular_spans hR hc hle).outer G.outer
  intro t ht
  apply intervalIntegral.integral_mono_on (by positivity) ((circular_spans hR hc hle).inner t ht) (G.inner t ht)
  intro θ _
  rw [circular_density R ⟨hc.trans ht.1,ht.2⟩]
  exact world_density_lower ⟨hc.trans ht.1,ht.2⟩ (G.regular t ht θ)

/-- In physical cutoff coordinates the truncated disk's area is not simply
an extremal ansatz: it is the infimum in this fixed-contour graph class. -/
theorem cutoff_disk_minimizes {R ε : ℝ} (hε : 0<ε) (hle : ε≤R)
    (g : WorldGraph) (G : SpanningGraph g R (ε/R)) :
    cutoffArea R ε ≤ worldArea g (ε/R) := by
  have hR := hε.trans_le hle
  have hc := div_pos hε hR
  have hc' : ε/R ≤ 1 := (div_le_one hR).mpr hle
  have H := (circular_minimizes hR hc hc').2 g G
  rw [circular_area hc hc',one_div_div] at H
  simpa only [cutoff_area_exact hε hle] using H

#print axioms cutoff_disk_minimizes
end AdS5CFT4.Localization.WilsonDisk
