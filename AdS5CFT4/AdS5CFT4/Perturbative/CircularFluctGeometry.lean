import AdS5CFT4.Perturbative.CircularStringGeometry

/-! # Angular chart and actual bosonic action at_ the equal-spin closed string

Use an angular chart of the actual S³⊂S⁵: ψ, α=(φ₁+φ₂)/2,
β=(φ₁−φ₂)/2. The chart contains the two-plane background already constructed
from its six-dimensional embedding. The conformal-gauge bosonic Polyakov
kinetic action is the classical sigma-model input; its three local EL
equations and linear Virasoro conditions will follow by differentiation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CircularFluct
open Real Penrose CircularString

def chart (p a b : ℝ) : Four :=
  ![cos p*cos (a+b),cos p*sin (a+b),sin p*cos (a-b),sin p*sin (a-b)]

def tangent (p a b x y z : ℝ) : Four :=
  ![-sin p*x*cos (a+b)-cos p*(y+z)*sin (a+b),
    -sin p*x*sin (a+b)+cos p*(y+z)*cos (a+b),
    cos p*x*cos (a-b)-sin p*(y-z)*sin (a-b),
    cos p*x*sin (a-b)+sin p*(y-z)*cos (a-b)]

theorem chart_derivative (p a b x y z e : ℝ) (j : Fin 4) :
  HasDerivAt (fun u=>chart (p+u*x) (a+u*y) (b+u*z) j)
    (tangent (p+e*x) (a+e*y) (b+e*z) x y z j) e := by
  have X : HasDerivAt (fun u:ℝ=>p+u*x) x e := by simpa using ((hasDerivAt_id e).mul_const x).const_add p
  have Y : HasDerivAt (fun u:ℝ=>a+u*y) y e := by simpa using ((hasDerivAt_id e).mul_const y).const_add a
  have Z : HasDerivAt (fun u:ℝ=>b+u*z) z e := by simpa using ((hasDerivAt_id e).mul_const z).const_add b
  fin_cases j
  · convert X.cos.mul (Y.add Z).cos using 1
    · funext u; rfl
    · simp [tangent,Pi.add_apply]; ring
  · convert X.cos.mul (Y.add Z).sin using 1
    · funext u; rfl
    · simp [tangent,Pi.add_apply]; ring
  · convert X.sin.mul (Y.sub Z).cos using 1
    · funext u; rfl
    · simp [tangent,Pi.sub_apply]; ring
  · convert X.sin.mul (Y.sub Z).sin using 1
    · funext u; rfl
    · simp [tangent,Pi.sub_apply]; ring

theorem original (ω m t s : ℝ) : chart (π/4) (ω*t) (m*s)=X ω m t s := by
  have h : Real.sqrt 2/2=rad := by
    have A:=Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
    have B:=rad_sq
    have C:=Real.sqrt_nonneg 2
    have D:0≤rad:=Real.sqrt_nonneg _
    apply eq_of_sub_eq_zero
    have H:(Real.sqrt 2/2-rad)*(Real.sqrt 2/2+rad)=0:=by nlinarith
    rcases mul_eq_zero.mp H with H|H
    · exact H
    · linarith
  funext j
  fin_cases j <;> simp [chart,X,alpha,beta,angle,inPlane,wave,Real.cos_pi_div_four,Real.sin_pi_div_four,h] <;> ring_nf <;> simp

def metric (p x y z v w h : ℝ) : ℝ :=
  x*v+y*w+z*h+cos (2*p)*(y*h+z*w)

theorem true_metric (p a b x y z v w h : ℝ) :
    d4 (tangent p a b x y z) (tangent p a b v w h)=metric p x y z v w h := by
  simp [d4,Fin.sum_univ_four,tangent]
  calc
    _ = sin p^2*x*v + cos p^2*(y+z)*(w+h)+cos p^2*x*v+sin p^2*(y-z)*(w-h) := by
      linear_combination (sin p^2*x*v+cos p^2*(y+z)*(w+h))*(Real.sin_sq_add_cos_sq (a+b))+
        (cos p^2*x*v+sin p^2*(y-z)*(w-h))*(Real.sin_sq_add_cos_sq (a-b))
    _ = _ := by
      unfold metric
      rw [Real.cos_two_mul]
      linear_combination (x*v+(y-z)*(w-h))*Real.sin_sq_add_cos_sq p

/-- Half the sphere kinetic difference. The time term is constant on the
chosen global-time gauge, so it does not enter these angular variations. -/
def lag (p rt at_ bt rs as_ bs : ℝ) :=
  (metric p rt at_ bt rt at_ bt-metric p rs as_ bs rs as_ bs)/2

theorem lag_p_deriv (p rt at_ bt rs as_ bs : ℝ) :
  HasDerivAt (fun q=>lag q rt at_ bt rs as_ bs)
    (-2*sin (2*p)*(at_*bt-as_*bs)) p := by
  have H : HasDerivAt (fun q:ℝ=>cos (2*q)) (-sin (2*p)*2) p :=
    by simpa using ((hasDerivAt_id p).const_mul 2).cos
  convert (H.const_mul (at_*bt-as_*bs)).const_add
    ((rt^2+at_^2+bt^2-rs^2-as_^2-bs^2)/2) using 1 <;> (try funext q) <;> simp [lag,metric] <;> ring

/-- The literal velocity momenta; the minus on the spatial momentum is
retained, rather than imposing a Euclidean sign. -/
theorem lag_momenta (p rt at_ bt rs as_ bs : ℝ) :
    HasDerivAt (fun q=>lag p q at_ bt rs as_ bs) rt rt ∧
    HasDerivAt (fun q=>lag p rt q bt rs as_ bs) (at_+cos (2*p)*bt) at_ ∧
    HasDerivAt (fun q=>lag p rt at_ q rs as_ bs) (bt+cos (2*p)*at_) bt ∧
    HasDerivAt (fun q=>lag p rt at_ bt q as_ bs) (-rs) rs ∧
    HasDerivAt (fun q=>lag p rt at_ bt rs q bs) (-(as_+cos (2*p)*bs)) as_ ∧
    HasDerivAt (fun q=>lag p rt at_ bt rs as_ q) (-(bs+cos (2*p)*as_)) bs := by
  have H (x C D : ℝ) : HasDerivAt (fun q:ℝ=>q^2/2+C*q+D) (x+C) x := by
    convert ((((hasDerivAt_id x).pow 2).div_const 2).add ((hasDerivAt_id x).const_mul C)).add_const D using 1 <;> first | (funext q; simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,id_eq] <;> ring) | (simp <;> ring)
  have HM (x C D : ℝ) : HasDerivAt (fun q:ℝ=> -(q^2/2+C*q)+D) (-(x+C)) x := by
    convert (H x C 0).neg.add_const D using 1 <;> first | (funext q; simp only [Pi.neg_apply,Pi.add_apply]; ring) | ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · convert H rt 0 ((at_^2+bt^2-rs^2-as_^2-bs^2)/2+cos (2*p)*(at_*bt-as_*bs)) using 1 <;> (try funext q) <;> simp [lag,metric] <;> ring
  · convert H at_ (cos (2*p)*bt) ((rt^2+bt^2-rs^2-as_^2-bs^2)/2-cos (2*p)*as_*bs) using 1 <;> (try funext q) <;> simp [lag,metric] <;> ring
  · convert H bt (cos (2*p)*at_) ((rt^2+at_^2-rs^2-as_^2-bs^2)/2-cos (2*p)*as_*bs) using 1 <;> (try funext q) <;> simp [lag,metric] <;> ring
  · convert HM rs 0 ((rt^2+at_^2+bt^2-as_^2-bs^2)/2+cos (2*p)*(at_*bt-as_*bs)) using 1 <;> (try funext q) <;> simp [lag,metric] <;> ring
  · convert HM as_ (cos (2*p)*bs) ((rt^2+at_^2+bt^2-rs^2-bs^2)/2+cos (2*p)*at_*bt) using 1 <;> (try funext q) <;> simp [lag,metric] <;> ring
  · convert HM bs (cos (2*p)*as_) ((rt^2+at_^2+bt^2-rs^2-as_^2)/2+cos (2*p)*at_*bt) using 1 <;> (try funext q) <;> simp [lag,metric] <;> ring

/-- Derivative of the actual conserved angle current along either worldsheet
coordinate, for arbitrary genuine first and second derivatives. -/
theorem momentum_derivative {p a b : ℝ→ℝ} {x pd ad bd : ℝ}
    (P : HasDerivAt p pd x) (A : HasDerivAt a ad x) (B : HasDerivAt b bd x) :
    HasDerivAt (fun s=>a s+cos (2*p s)*b s)
      (ad-2*sin (2*p x)*pd*b x+cos (2*p x)*bd) x := by
  convert A.add (((P.const_mul 2).cos).mul B) using 1 <;> ring

end AdS5CFT4.Perturbative.CircularFluct
#print axioms AdS5CFT4.Perturbative.CircularFluct.true_metric
#print axioms AdS5CFT4.Perturbative.CircularFluct.lag_momenta
