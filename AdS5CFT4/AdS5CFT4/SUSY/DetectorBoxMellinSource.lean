import AdS5CFT4.SUSY.DetectorDirichletThree
import AdS5CFT4.SUSY.DetectorMellinKernel

/-! # From the positive conformal box graph to the two-detector Mellin input
After sending one external point to infinity the unit-index 4d scalar
box has three Schwinger parameters. Its first/second Symanzik forms
in the affine chart (x,y,1) are 1+x+y and x+Uxy+Vy. The scale, both
log parameter coordinates and both Mellin transforms are integrated,
including absolute Fubini on the open fundamental tube. No continuation
in external kinematics, Wightman ordering or loop color factor is inferred
from this Euclidean identity. -/
open Real MeasureTheory Filter Set
noncomputable section
namespace AdS5CFT4.SUSY.DetectorBox
open DetectorDirichlet
abbrev Plane:=ℝ×ℝ
def first (x y:ℝ):=1+x+y
def second (U V x y:ℝ):=x+U*x*y+V*y
def schwinger (U V x y ρ:ℝ):=exp (-ρ*(second U V x y/first x y))/(first x y)^2
def graph (p w:Plane):=exp p.1/(DetectorDirichlet.norm p.2 p.1*DetectorDirichlet.norm (w.2+p.1) (w.1+p.1-p.2))
def box (w:Plane):=∫p:Plane,graph p w
def e (a b:ℂ)(w:Plane):=Complex.exp (a*w.2+b*w.1)
def row (a b:ℂ)(p w:Plane):=e a b w*(graph p w:ℂ)
def move (p:Plane):Plane:=(p.2-p.1,-p.1)
theorem first_pos {x y:ℝ}(hx:0<x)(hy:0<y):0<first x y:=by unfold first;positivity
theorem second_pos {U V x y:ℝ}(hu:0<U)(hv:0<V)(hx:0<x)(hy:0<y):0<second U V x y:=by unfold second;positivity

theorem scale {U V x y:ℝ}(hu:0<U)(hv:0<V)(hx:0<x)(hy:0<y):
    (∫ρ in Ioi (0:ℝ),schwinger U V x y ρ)=1/(first x y*second U V x y):=by
  have f:=first_pos hx hy;have q:=second_pos hu hv hx hy
  have H:=div_pos q f
  unfold schwinger;rw [integral_div];simp_rw [show ∀ρ:ℝ, -ρ*(second U V x y/first x y)=(-(second U V x y/first x y))*ρ by intro ρ;ring]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr H)];simp;field_simp [f.ne',q.ne'] <;>ring

theorem projective (p w:Plane):graph p w=
    exp p.2*exp p.1/(first (exp p.2) (exp p.1)*second (exp w.2) (exp w.1) (exp p.2) (exp p.1)):=by
  have Q:second (exp w.2) (exp w.1) (exp p.2) (exp p.1)=exp p.2*(DetectorDirichlet.norm (w.2+p.1) (w.1+p.1-p.2)):=by
    unfold second DetectorDirichlet.norm;rw [exp_sub,exp_add,exp_add];field_simp <;>ring
  rw [Q];unfold graph;change _=exp p.2*exp p.1/(DetectorDirichlet.norm p.2 p.1*(exp p.2*_));field_simp [(Zpos ..).ne',exp_ne_zero] <;>ring

theorem factor (a b:ℂ)(p w:Plane):
    row a b p (move p+w)=ds b (1-a-b) p.2 p.1*ds a b w.2 w.1:=by
  have G:graph p (move p+w)=exp p.1/(DetectorDirichlet.norm p.2 p.1*DetectorDirichlet.norm w.2 w.1):=by
    unfold graph move;simp only [Prod.snd_add,Prod.fst_add]
    rw [show -p.1+w.2+p.1=w.2 by ring,show p.2-p.1+w.1+p.1-p.2=w.1 by ring]
  unfold row;rw [G];unfold e ds move;push_cast
  rw [←Complex.ofReal_exp]
  simp only [Complex.ofReal_exp];rw [mul_div_assoc',←Complex.exp_add]
  rw [div_mul_div_comm,←Complex.exp_add];congr 2;simp only [Prod.snd_add,Prod.fst_add];push_cast;ring

theorem continuous_row (a b:ℂ):Continuous (fun z:Plane×Plane↦row a b z.1 z.2):=by
  have G:Continuous (fun z:Plane×Plane↦graph z.1 z.2):=by
    unfold graph DetectorDirichlet.norm;fun_prop (disch:=intro w; positivity)
  exact (by unfold e;fun_prop : Continuous fun z:Plane×Plane↦e a b z.2).mul (Complex.continuous_ofReal.comp G)

theorem outer_par {a b:ℂ}(p:0<a.re):0<(1-b-(1-a-b)).re:=by rwa [show 1-b-(1-a-b)=a by ring]

theorem slice (a b:ℂ)(ha:0<a.re)(hb:0<b.re)(hc:0<(1-a-b).re)(p:Plane):
    (∫w:Plane,row a b p w)=ds b (1-a-b) p.2 p.1*triple a b:=by
  rw [←integral_add_left_eq_self (move p) (μ:=volume) (f:=fun w:Plane↦row a b p w)]
  simp_rw [factor];rw [integral_const_mul,dirichlet ha hb hc]

theorem row_norm (a b:ℂ)(p:Plane):
    (∫w:Plane,‖row a b p w‖)=‖ds b (1-a-b) p.2 p.1‖*(∫w:Plane,‖ds a b w.2 w.1‖):=by
  rw [←integral_add_left_eq_self (move p) (μ:=volume) (f:=fun w:Plane↦‖row a b p w‖)]
  simp_rw [factor,norm_mul];rw [integral_const_mul]

theorem integrability {a b:ℂ}(ha:0<a.re)(hb:0<b.re)(hc:0<(1-a-b).re):
    Integrable (fun z:Plane×Plane↦row a b z.1 z.2):=by
  have I:=joint_int ha hb hc
  apply (integrable_prod_iff (continuous_row a b).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun p↦?_,?_⟩
  · have U:Integrable (fun w:Plane↦row a b p (move p+w)):=by
      simp_rw [factor];exact I.const_mul _
    exact ((measurePreserving_add_left (volume:Measure Plane) (move p)).integrable_comp
      (((continuous_row a b).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)).mp U
  · apply ((joint_int hb hc (outer_par ha)).norm.mul_const _).congr
    exact Eventually.of_forall fun p↦(row_norm a b p).symm

theorem box_mellin {a b:ℂ}(ha:0<a.re)(hb:0<b.re)(hc:0<(1-a-b).re):
    (∫w:Plane,e a b w*(box w:ℂ))=(triple a b)^2:=by
  have E(w:Plane):e a b w*(box w:ℂ)=∫p:Plane,row a b p w:=by
    unfold row box;rw [integral_const_mul,integral_complex_ofReal]
  simp_rw [E];rw [←integral_integral_swap (integrability ha hb hc)]
  simp_rw [slice a b ha hb hc];rw [integral_mul_const,dirichlet hb hc (outer_par ha)]
  unfold triple;rw [show 1-b-(1-a-b)=a by ring];ring

theorem weak_input (t x:ℝ):Detector.weak (Detector.a x) (Detector.b t x)=
    -(1/4:ℂ)*(∫w:Plane,e (Detector.a x) (Detector.b t x) w*(box w:ℂ)):=by
  rw [box_mellin];rfl
  · rw [Detector.a_re];norm_num
  · rw [Detector.b_re];norm_num
  · simp [Complex.sub_re,Detector.a_re,Detector.b_re];norm_num

#print axioms scale
#print axioms integrability
#print axioms weak_input
end AdS5CFT4.SUSY.DetectorBox
