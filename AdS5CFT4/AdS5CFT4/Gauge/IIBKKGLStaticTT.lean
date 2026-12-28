import AdS5CFT4.Gauge.IIBLinearConnection
import AdS5CFT4.Gauge.IIBLinearNormalRicci
import Mathlib.Analysis.Calculus.Deriv.Shift
/-! Actual divergence and trace of a mixed-index diagonal tensor on
a static spherical warped product. These are the unsolved TT
constraints for the static GL ansatz, not the full spectral
boundary problem. The radial coordinate may not be eliminated by
division at the exceptional point f'/2f=1/r. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBLinear.GL.Static
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.IIBLinear

variable {ι:Type*}[Fintype ι][DecidableEq ι]
def diagField(d:Coord ι→ι→ℝ)(x:Coord ι):Mat ι:=Matrix.diagonal (d x)

def diagPart(d:Coord ι→ι→ℝ)(x:Coord ι)(b a:ι):ℝ:=
  deriv (fun t=>d (shift x b t) a) 0

theorem diag_metric_derivative(d:Coord ι→ι→ℝ)(x:Coord ι)(b i j:ι):
    metricPart (diagField d) x b i j=if i=j then diagPart d x b i else 0:=by
  unfold metricPart diagField diagPart
  by_cases h:i=j <;>simp [Matrix.diagonal_apply,h]

theorem diag_inv(d:Coord ι→ι→ℝ)(x:Coord ι)(hn:∀a,d x a≠0):
    (diagField d x)⁻¹=Matrix.diagonal (fun a=>(d x a)⁻¹):=by
  apply Matrix.inv_eq_right_inv
  rw [diagField,Matrix.diagonal_mul_diagonal]
  ext i j;by_cases h:i=j <;>simp [Matrix.diagonal_apply,Matrix.one_apply,h,hn]

theorem actual_diag_gamma(d:Coord ι→ι→ℝ)(x:Coord ι)(hn:∀a,d x a≠0)(a b:ι):
    actualGamma (diagField d) x a a b=diagPart d x b a/(2*d x a):=by
  unfold actualGamma gamma low
  rw [diag_inv d x hn]
  simp only [diag_metric_derivative,Matrix.diagonal_apply]
  have K:(fun l:ι=>(if a=l then (d x a)⁻¹ else 0)*
       (((if l=b then diagPart d x a l else 0)+(if l=a then diagPart d x b l else 0)-
        (if a=b then diagPart d x l a else 0))/2))=fun l=>
       if a=l then (d x a)⁻¹*
       (((if l=b then diagPart d x a l else 0)+(if l=a then diagPart d x b l else 0)-
        (if a=b then diagPart d x l a else 0))/2) else 0:=by
    funext l;by_cases h:a=l <;>simp [h]
  rw [K]
  simp [show (∀ l:ι,l=a ↔ a=l) from fun l=>eq_comm]
  field_simp [hn] <;>ring

def mixedDivergence(g T:Coord ι→Mat ι)(x:Coord ι)(b:ι):ℝ:=
  ∑a:ι,(metricPart T x a a b+
    ∑p:ι,(actualGamma g x a a p*T x p b-actualGamma g x p a b*T x a p))

theorem true_diagonal_divergence(d U:Coord ι→ι→ℝ)(x:Coord ι)(hn:∀a,d x a≠0)(b:ι):
    mixedDivergence (diagField d) (diagField U) x b=diagPart U x b b+
      ∑a:ι,diagPart d x b a/(2*d x a)*(U x b-U x a):=by
  have K(a:ι):(∑p:ι,(actualGamma (diagField d) x a a p*diagField U x p b-
     actualGamma (diagField d) x p a b*diagField U x a p))=
     actualGamma (diagField d) x a a b*(U x b-U x a):=by
    unfold diagField
    simp [Matrix.diagonal_apply,Finset.sum_sub_distrib,mul_ite,Finset.sum_ite_eq',eq_comm,mul_sub]
  unfold mixedDivergence
  simp_rw [K,actual_diag_gamma d x hn,diag_metric_derivative]
  simp [Finset.sum_add_distrib,Finset.sum_ite_eq',eq_comm]

abbrev Ix:=Fin 5
def staticMetric (f:ℝ→ℝ)(A:Fin 3→Coord Ix→ℝ)(x:Coord Ix)(i:Ix):ℝ:=
  ![f (x 1),(f (x 1))⁻¹,(x 1)^2*A 0 x,(x 1)^2*A 1 x,(x 1)^2*A 2 x] i
def staticTensor (T R S:ℝ→ℝ)(x:Coord Ix)(i:Ix):ℝ:=
  ![T (x 1),R (x 1),S (x 1),S (x 1),S (x 1)] i

theorem true_static_trace(T R S:ℝ→ℝ)(x:Coord Ix):
    (diagField (staticTensor T R S) x).trace=T (x 1)+R (x 1)+3*S (x 1):=by
  simp [Matrix.trace,Matrix.diag,diagField,staticTensor,Fin.sum_univ_succ]
  ring

theorem angular_radialGamma {f:ℝ→ℝ}{A:Fin 3→Coord Ix→ℝ}{x:Coord Ix}
    (rpos:0<x 1)(a:Fin 3)(ha:A a x≠0)
    (independent:∀t:ℝ,A a (shift x 1 t)=A a x):
    diagPart (staticMetric f A) x 1 a.succ.succ/
      (2*staticMetric f A x a.succ.succ)=1/(x 1):=by
  have E(t:ℝ):staticMetric f A (shift x 1 t) a.succ.succ=(x 1+t)^2*A a x:=by
    have G:staticMetric f A (shift x 1 t) a.succ.succ=
        ((shift x 1 t) 1)^2*A a (shift x 1 t):=by fin_cases a <;>rfl
    rw [G,independent];simp [shift]
  unfold diagPart
  simp_rw [E]
  have D:=(((hasDerivAt_id' (0:ℝ)).const_add (x 1)).pow 2).mul_const (A a x)
  have J:HasDerivAt (fun t:ℝ=>(x 1+t)^2*A a x) (2*x 1*A a x) 0:=by simpa using D
  rw [J.deriv]
  fin_cases a <;>simp [staticMetric] <;>norm_num at ha ⊢ <;>field_simp [rpos.ne',ha] <;>ring

theorem static_radial_divergence {f T R S:ℝ→ℝ}{A:Fin 3→Coord Ix→ℝ}
    {x:Coord Ix}{fp:ℝ}(rp:0<x 1)(f0:f (x 1)≠0)
    (fd:HasDerivAt f fp (x 1))(hn:∀a,staticMetric f A x a≠0)
    (A0:∀a,A a x≠0)(Aind:∀a t,A a (shift x 1 t)=A a x):
    mixedDivergence (diagField (staticMetric f A)) (diagField (staticTensor T R S)) x 1=
      deriv R (x 1)+fp/(2*f (x 1))*(R (x 1)-T (x 1))+
        3/(x 1)*(R (x 1)-S (x 1)):=by
  rw [true_diagonal_divergence _ _ _ hn]
  have D:diagPart (staticMetric f A) x 1 0=fp:=by
    unfold diagPart
    change deriv (fun t=>f (x 1+(if (1:Ix)=1 then t else 0))) 0=fp
    simp only [if_true]
    have D':HasDerivAt f fp (x 1+0):=by simpa using fd
    exact (D'.comp_const_add (x 1) 0).deriv
  have Q:diagPart (staticTensor T R S) x 1 1=deriv R (x 1):=by
    unfold diagPart
    change deriv (fun t=>R (x 1+(if (1:Ix)=1 then t else 0))) 0=_
    simp only [if_true]
    rw [deriv_comp_const_add];simp
  rw [Q]
  rw [Fin.sum_univ_succ]
  simp only [D,staticTensor,staticMetric,Matrix.cons_val_zero]
  rw [Fin.sum_univ_succ]
  simp only [staticTensor,staticMetric,Matrix.cons_val_succ,Matrix.cons_val_zero,sub_self,mul_zero,zero_add]
  have H:=fun a:Fin 3=>angular_radialGamma (f:=f) (A:=A) rp a (A0 a) (Aind a)
  -- Expand only the three angular terms using the genuine radial Christoffel ratios.
  simp only [Fin.sum_univ_succ]
  norm_num [staticTensor,staticMetric]
  have H0:diagPart (staticMetric f A) x 1 2/(2*((x 1)^2*A 0 x))=1/(x 1):=H 0
  have H1:diagPart (staticMetric f A) x 1 3/(2*((x 1)^2*A 1 x))=1/(x 1):=H 1
  have H2:diagPart (staticMetric f A) x 1 4/(2*((x 1)^2*A 2 x))=1/(x 1):=H 2
  rw [H0,H1,H2]
  ring

#print axioms true_diagonal_divergence
#print axioms true_static_trace
#print axioms static_radial_divergence
end AdS5CFT4.Gauge.IIBLinear.GL.Static
