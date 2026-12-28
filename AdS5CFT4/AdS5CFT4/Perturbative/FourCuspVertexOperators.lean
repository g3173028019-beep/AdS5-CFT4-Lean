import AdS5CFT4.Perturbative.FourCuspDiskSources
import AdS5CFT4.Perturbative.FourCuspContour

/-! # Four classical boundary vertex sources in the original X variables

After extracting the common Euclidean i and the overall 1/(2πα'), each
of the four outward canonical translation fluxes on a compactified arc
converges distributionally to a *single* point source. Its residue is the
actual null gluon momentum. This realizes the classical source equation
of the plane-wave vertex; it does not evaluate polarization, determinants
or a quantum vertex operator. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Tdual
open Real Set MeasureTheory Filter
open scoped Interval Topology
set_option linter.unusedSimpArgs false

def sourceU (a b e R t : ℝ) (i : Fin 4) :=
  R*(deriv (fun s=>chi a b s (R*t) i) (R*e)/z a b (R*e) (R*t)^2)
def sourceV (a b e R t : ℝ) (i : Fin 4) :=
  R*(deriv (fun s=>chi a b (R*t) s i) (R*e)/z a b (R*t) (R*e)^2)

theorem edge_deltas {a b e : ℝ} (A : 0<a) (B : |b|<1) (E : e=1∨e= -1) (i : Fin 4)
    (f df : ℝ→ℝ) (d : ∀x,HasDerivAt f (df x) x) (c : Continuous df) :
    Tendsto (fun R=>∫t in (-1:ℝ)..1,f t * sourceU a b e R t i) atTop
      (𝓝 (f 0*(edgeX a b e 1 i-edgeX a b e (-1) i))) ∧
    Tendsto (fun R=>∫t in (-1:ℝ)..1,f t * (-sourceV a b e R t i)) atTop
      (𝓝 (f 0*(edgeX a b 1 e i-edgeX a b (-1) e i))) :=by
  obtain ⟨M,HM⟩:=uniform_y A B i
  have E0 : e≠0:=by rcases E with rfl|rfl <;>norm_num
  have ES : (if 0<e then (1:ℝ) else -1)=e:=by rcases E with rfl|rfl <;>norm_num
  have I (R t : ℝ) : HasDerivAt (fun s=>R*s) R t:=by simpa using (hasDerivAt_id t).const_mul R
  have U (R t : ℝ) : sourceU a b e R t i=R*(a*WV b (R*e) i/D b (R*e) (R*t)^2):=by
    rw [sourceU,(original_canonical_flux A B _ _ _).1,(yv B _ _ _ _).deriv]
  have V (R t : ℝ) : -sourceV a b e R t i=R*(a*WU b (R*e) i/D b (R*t) (R*e)^2):=by
    rw [sourceV,(original_canonical_flux A B _ _ _).2,(yu B _ _ _ _).deriv];ring
  simp_rw [U,V]
  constructor
  · apply boundary_delta (fun R t=>y a b (R*e) (R*t) i) _ f df _ _ M _ _ d c (fun R t=>HM _ _)
    · intro x X;simpa only [ES,if_neg X.not_gt] using directional_corner A B E0 X.ne i
    · intro x X;simpa only [ES,if_pos X] using directional_corner A B E0 X.ne' i
    · intro R t;apply ((yv B a (R*e) (R*t) i).comp t (I R t)).congr_deriv;ring
    · intro R;apply continuous_const.mul
      apply Continuous.div continuous_const (show Continuous (fun t=>D b (R*e) (R*t)^2) by unfold D;fun_prop)
      intro t;exact pow_ne_zero _ (positive B _ _).ne'
  · apply boundary_delta (fun R t=>y a b (R*t) (R*e) i) _ f df _ _ M _ _ d c (fun R t=>HM _ _)
    · intro x X;simpa only [ES,if_neg X.not_gt] using directional_corner A B X.ne E0 i
    · intro x X;simpa only [ES,if_pos X] using directional_corner A B X.ne' E0 i
    · intro R t;apply ((yu B a (R*t) (R*e) i).comp t (I R t)).congr_deriv;ring
    · intro R;apply continuous_const.mul
      apply Continuous.div continuous_const (show Continuous (fun t=>D b (R*t) (R*e)^2) by unfold D;fun_prop)
      intro t;exact pow_ne_zero _ (positive B _ _).ne'

end AdS5CFT4.Perturbative.FourCusp.Tdual
#print axioms AdS5CFT4.Perturbative.FourCusp.Tdual.edge_deltas
