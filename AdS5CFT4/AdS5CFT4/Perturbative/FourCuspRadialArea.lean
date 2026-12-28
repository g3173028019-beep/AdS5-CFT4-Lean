import AdS5CFT4.Perturbative.FourCuspCutoffCorner
import AdS5CFT4.Perturbative.FourCuspContour
import AdS5CFT4.Perturbative.NullCuspArea

/-! # Radially cut Nambu–Goto area, without replacing the cutoff by a box

In p=u+v, q=u−v the proper worldsheet measure is ½ dp dq. There are four
congruent open quadrants (axes have zero area). Reflect each quadrant into
the actual corner loss constructed above. This yields the complete finite
shape as a limit with one universal additive constant. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Radial
open Real Set MeasureTheory Filter Penrose NullCusp CircularString
open scoped Topology
set_option linter.unusedSimpArgs false

def dplus (a b : ℝ) :=log (4*a/(1+b))
def dminus (a b : ℝ) :=log (4*a/(1-b))
def raw (d e r x y : ℝ) := exp (x-(r+d))+exp (-(x+(r+d)))+exp (y-(r+e))+exp (-(y+(r+e)))
def quadrant (d e r : ℝ) : Set (ℝ×ℝ) :={z | 0<z.1 ∧ 0<z.2 ∧ raw d e r z.1 z.2≤1}
def refl (d e r : ℝ) (z : ℝ×ℝ) : ℝ×ℝ := (r+d-z.1,r+e-z.2)
def area (d e r : ℝ) :=2*V.real (quadrant d e r)

theorem offset_exp {a b : ℝ} (A : 0<a) (B : |b|<1) :
    exp (dplus a b)=4*a/(1+b) ∧ exp (dminus a b)=4*a/(1-b) :=by
  have x : 0<1+b:=by linarith [(abs_lt.mp B).1]
  have y : 0<1-b:=by linarith [(abs_lt.mp B).2]
  exact ⟨exp_log (by positivity),exp_log (by positivity)⟩

theorem raw_adS {a b : ℝ} (A : 0<a) (B : |b|<1) (r u v : ℝ) :
    raw (dplus a b) (dminus a b) r (u+v) (u-v)=exp (-r)*(point a b u v).P:=by
  obtain ⟨P,M⟩:=offset_exp A B
  have p : 1+b≠0:=by linarith [(abs_lt.mp B).1]
  have m : 1-b≠0:=by linarith [(abs_lt.mp B).2]
  change _=exp (-r)*((cosh u*cosh v+b*(sinh u*sinh v))/a)
  simp only [raw,exp_sub,exp_neg,exp_add,P,M,Real.cosh_eq,Real.sinh_eq]
  field_simp [A.ne',p,m,Real.exp_ne_zero];ring

theorem actual_cut {a b : ℝ} (A : 0<a) (B : |b|<1) (r u v : ℝ) :
    exp (-r)≤backZ (point a b u v) ↔ raw (dplus a b) (dminus a b) r (u+v) (u-v)≤1:=by
  rw [raw_adS A B,backZ,le_div_iff₀ (cutoff A B u v).1]

theorem eta_mix4 (a b c d : ℝ) (u v w z : Four) :
    eta (mix a b u v) (mix c d w z)=a*c*eta u w+a*d*eta u z+b*c*eta v w+b*d*eta v z:=by simp [eta,mix];ring
theorem eta_comm (u v : Four) : eta u v=eta v u:=by unfold eta;ring

def reparamVel (a b p q m n : ℝ) :=
  let z:=continued ((p+q)/2) ((p-q)/2)
  boost a b (mix ((m+n)/2) ((m-n)/2) (du z) (dv z))

theorem combination_jet {U W : ℝ→ℝ} {s u w : ℝ} (A : HasDerivAt U u s) (B : HasDerivAt W w s) (i : Fin 4) :
    HasDerivAt (fun t=>continued (U t) (W t) i)
    (mix u w (du (continued (U s) (W s))) (dv (continued (U s) (W s))) i) s:=by
  fin_cases i
  · apply (A.cosh.mul B.cosh).congr_deriv;simp [mix,du,dv,continued];ring
  · apply (A.sinh.mul B.sinh).congr_deriv;simp [mix,du,dv,continued];ring
  · apply (A.cosh.mul B.sinh).congr_deriv;simp [mix,du,dv,continued];ring
  · apply (A.sinh.mul B.cosh).congr_deriv;simp [mix,du,dv,continued];ring

theorem reparam_metric {a : ℝ} (A : a≠0) (b p q m n k l : ℝ) :
    amb (reparamVel a b p q m n) (reparamVel a b p q k l)=(m*k+n*l)/2:=by
  let z:=continued ((p+q)/2) ((p-q)/2)
  have ⟨_,D,E,C⟩:=induced A b ((p+q)/2) ((p-q)/2)
  change amb (boost a b (du z)) (boost a b (du z))=1 at D
  change amb (boost a b (dv z)) (boost a b (dv z))=1 at E
  change amb (boost a b (du z)) (boost a b (dv z))=0 at C
  simp only [isometry A] at D E C
  have R : eta (dv z) (du z)=0:=(eta_comm _ _).trans C
  unfold reparamVel;rw [isometry A,eta_mix4];change _*_*eta (du z) (du z)+_*_*eta (du z) (dv z)+_*_*eta (dv z) (du z)+_*_*eta (dv z) (dv z)=_
  rw [D,E,C,R];ring

theorem euclidean_area_density {a : ℝ} (A : a≠0) (b p q : ℝ) :
    density (reparamVel a b p q 1 0) (reparamVel a b p q 0 1)=1/2:=by
  simp only [density,reparam_metric A];norm_num
theorem sign_grids (d e r x y : ℝ) : raw d e r (-x) y=raw d e r x y ∧ raw d e r x (-y)=raw d e r x y:=by
  simp only [raw];constructor <;>ring_nf

theorem reflected (d e r x y : ℝ) :
    fourExp d e r (r+d-x) (r+e-y)=raw d e r x y:=by
  simp only [fourExp,raw];ring_nf

theorem quadrant_refl (d e r : ℝ) : quadrant d e r=refl d e r ⁻¹' (box d e r \ loss d e r) :=by
  ext ⟨x,y⟩;change (0<x ∧ 0<y ∧ raw d e r x y≤1) ↔ _
  have X (Q : raw d e r x y≤1) : x<r+d:=by
    have E : exp (x-(r+d))<1:=by unfold raw at Q;linarith [exp_pos (-(x+(r+d))),exp_pos (y-(r+e)),exp_pos (-(y+(r+e)))]
    linarith [exp_lt_one_iff.mp E]
  have Y (Q : raw d e r x y≤1) : y<r+e:=by
    have E : exp (y-(r+e))<1:=by unfold raw at Q;linarith [exp_pos (-(x+(r+d))),exp_pos (x-(r+d)),exp_pos (-(y+(r+e)))]
    linarith [exp_lt_one_iff.mp E]
  change _ ↔ ((0<r+d-x ∧ r+d-x<r+d) ∧ (0<r+e-y ∧ r+e-y<r+e)) ∧
    ¬(((0<r+d-x ∧ r+d-x<r+d) ∧ (0<r+e-y ∧ r+e-y<r+e)) ∧ 1<fourExp d e r (r+d-x) (r+e-y))
  rw [reflected];constructor
  · rintro ⟨a,b,q⟩;have A:=X q;have B:=Y q;refine ⟨⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩,fun n=>not_lt_of_ge q n.2⟩
  · rintro ⟨⟨⟨f,g⟩,i,j⟩,n⟩;refine ⟨by linarith,by linarith,le_of_not_gt ?_⟩;exact fun z=>n ⟨⟨⟨f,g⟩,i,j⟩,z⟩

set_option maxHeartbeats 500000 in
theorem quadratic_area {d e r : ℝ} (D : 0≤r+d) (E : 0≤r+e) :
    area d e r=2*((r+d)*(r+e)-V.real (loss d e r)) :=by
  have B : MeasurableSet (box d e r):=measurableSet_Ioo.prod measurableSet_Ioo
  have Q : V (box d e r)≠⊤:=by
    rw [box,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo];finiteness
  have M : MeasurePreserving (refl d e r) V V:= (Measure.measurePreserving_sub_left (volume : Measure ℝ) (r+d)).prod ((Measure.measurePreserving_sub_left (volume : Measure ℝ) (r+e)))
  have K : V (quadrant d e r)=V (box d e r \ loss d e r):=by
    rw [quadrant_refl,←Measure.map_apply M.measurable (B.diff (loss_ms _ _ _)),M.map_eq]
  have P : V.real (box d e r)=(r+d)*(r+e):=by
    rw [measureReal_def,box,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo,ENNReal.toReal_mul]
    simp [D,E]
  unfold area;rw [show V.real (quadrant d e r)=V.real (box d e r \ loss d e r) from congrArg ENNReal.toReal K,
    measureReal_sdiff (show loss d e r⊆box d e r from fun _ k=>k.1) (loss_ms d e r) Q,P]

theorem physical_remainder (d e : ℝ) : Tendsto (fun r=>area d e r-((r+d)^2+(r+e)^2)) atTop (𝓝 (-(d-e)^2-2*V.real core)) :=by
  have H:=(true_corner_limit d e).const_mul 2 |>.const_sub (-(d-e)^2)
  apply H.congr';filter_upwards [eventually_ge_atTop (max (-d) (-e))] with r q
  have D : 0≤r+d:=by linarith [(le_max_left (-d) (-e)).trans q]
  have E : 0≤r+e:=by linarith [(le_max_right (-d) (-e)).trans q]
  rw [quadratic_area D E];ring

end AdS5CFT4.Perturbative.FourCusp.Radial
#print axioms AdS5CFT4.Perturbative.FourCusp.Radial.physical_remainder
