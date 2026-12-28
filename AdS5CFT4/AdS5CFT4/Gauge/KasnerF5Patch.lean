import AdS5CFT4.Gauge.KasnerUplift
/-! Actual original coordinate patch of the Kasner metric and its
oriented orthonormal frame. The real product differential F5 is now
checked closed and has the original external/internal frame coefficients.
No claim that a separately expanded coordinate Ricci expression has
also been verified; the measured external Cartan curvature is bound
to this same metric and original frame. -/
noncomputable section
namespace AdS5CFT4.Gauge.Kasner
open Real Matrix Filter Set
open scoped Topology BigOperators
open AdS5CFT4.Gauge.IIBProduct
open AdS5CFT4.Moduli.IIB
open AdS5CFT4.Moduli.IIB.RR
set_option maxRecDepth 3000
def extMetric(L:ℝ)(p:Fin 3→ℝ)(x:X):M:=fun i j=>Kasner.metric L p (x 0) (x 4) (index i) (index j)
def extDomain:Set X:={x|0<x 0∧0<x 4}
theorem ext_open:IsOpen extDomain:=by
  unfold extDomain
  exact (isOpen_lt (continuous_const : Continuous (fun _ : X => (0:ℝ))) ((continuous_apply (0:Fin 5) : Continuous (fun x:X=>x 0)))).inter (isOpen_lt (continuous_const : Continuous (fun _ : X => (0:ℝ))) ((continuous_apply (4:Fin 5) : Continuous (fun x:X=>x 4))))
theorem ext_diagonal(L:ℝ)(p:Fin 3→ℝ)(x:X):
    extMetric L p x=Matrix.diagonal (fun i=>Kasner.sign (index i)*scale L p (x 0) (x 4) (index i)^2):=by
  ext i j
  by_cases h:i=j
  · subst j;simp [extMetric,Kasner.metric]
  · have H:index i≠index j:=fun E=>h (index_inj E)
    simp [extMetric,Kasner.metric,h,H]
theorem ext_nonsingular {L:ℝ}(lp:0<L)(p:Fin 3→ℝ)(x:X)(hx:x∈extDomain):
    (extMetric L p x).det≠0:=by
  rw [ext_diagonal,Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have S:Kasner.sign (index i)≠0:=by
    intro H
    have E:=sign_sq (index i)
    rw [H,zero_pow (by decide)] at E
    norm_num at E
  exact mul_ne_zero S (pow_ne_zero _ (scale_pos lp hx.2 p (x 0) (index i)).ne')
def extPatch(L:ℝ)(lp:0<L)(p:Fin 3→ℝ):Patch where
  g:=extMetric L p
  U:=extDomain
  openU:=ext_open
  nonsingular:=fun x hx=>ext_nonsingular lp p x hx
def frameMatrix(L:ℝ)(p:Fin 3→ℝ)(x:X):M:=
  Matrix.diagonal (fun i=>Kasner.frame L p (x 0) (x 4) (index i))
theorem ext_frame_orient {L:ℝ}(lp:0<L)(p:Fin 3→ℝ)(x:X)(hx:x∈extDomain):
    0<(frameMatrix L p x).det:=by
  unfold frameMatrix
  rw [Matrix.det_diagonal]
  apply Finset.prod_pos
  intro i _
  unfold Kasner.frame
  positivity [scale_pos lp hx.2 p (x 0) (index i)]
theorem ext_isometry {L:ℝ}(lp:0<L)(p:Fin 3→ℝ)(x:X)(hx:x∈extDomain):
    pull (frameMatrix L p x) (extMetric L p x)=flat5:=by
  unfold pull frameMatrix
  rw [Matrix.diagonal_transpose,ext_diagonal,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases H:i=j
  · subst j
    have S:scale L p (x 0) (x 4) (index i)≠0:=(scale_pos lp hx.2 p (x 0) (index i)).ne'
    simp [Kasner.frame,←frame_signature]
    field_simp [S]
  · simp [Matrix.diagonal_apply_ne _ H,flat5,H]
def oriented(L:ℝ)(lp:0<L)(p:Fin 3→ℝ)(x:X)(hx:x∈extDomain):OrientedFrame ((extPatch L lp p).g x) flat5 where
  E:=frameMatrix L p x
  orient:=ext_frame_orient lp p x hx
  isometry:=ext_isometry lp p x hx
theorem original_metric_differentiable {L:ℝ}(lp:0<L)(p:Fin 3→ℝ)(x:X)(hx:x∈extDomain)(i j:Fin 5):
    DifferentiableAt ℝ (fun y=>extMetric L p y i j) x:=by
  have tp:0<x 0:=hx.1
  have zp:0<x 4:=hx.2
  unfold extMetric Kasner.metric
  by_cases h:index i=index j
  · simp only [if_pos h]
    fin_cases i <;>simp [index,Kasner.scale,expScale,Kasner.sign,τ,r,space] <;>
      fun_prop (disch := first | exact tp.ne' | exact zp.ne' | positivity)
  · simp [h]
theorem actual_closed_selfdual {L:ℝ}(lp:0<L)(p:Fin 3→ℝ)(x:X)(hx:x∈extDomain)(y:X):
    extDeriv (actualF5 (extPatch L lp p) (Round.patch L lp) (4/L)) (x,y)=0 ∧
    HodgePair (F5 (4/L)) (F5 (4/L)) ∧
    actualF5 (extPatch L lp p) (Round.patch L lp) (4/L) (x,y)
      (leftVec (oriented L lp p x hx).E)= -(4/L) ∧
    actualF5 (extPatch L lp p) (Round.patch L lp) (4/L) (x,y)
      (rightVec (Round.internalFrame L lp y).E)=4/L:=by
  refine ⟨actual_F5_closed _ _ _ hx (by trivial)
    (fun i j=>original_metric_differentiable lp p x hx i j)
    (Round.round_field_differentiable lp y) _,star_selfdual _,
    actual_F5_on_left _ _ _ _ _,actual_F5_on_right _ _ _ _ _⟩
#print axioms actual_closed_selfdual
end AdS5CFT4.Gauge.Kasner
