import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
/-! SO(2)-invariant longitudinal truncation of the five-dimensional
STU metric, with two translation-invariant transverse directions.
At an arbitrary normal-coordinate Lorentzian base event, the metric
is ds5²=e^(−4B)g3+e^(2B)(dy²+dw²). We derive the actual warp
connection from the metric and its coordinate jets, not a guessed
1D master field. The base metric has zero first jet at this event. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULong
open Real Finset
open scoped BigOperators
abbrev X:=Fin 5
abbrev N:=Fin 3
abbrev V:=N→ℝ
def ext (i:N):X:=Fin.castLE (by decide:3≤5) i
def η(i:X):ℝ:=if i=0 then -1 else 1
def w(i:X):ℝ:=if i.val<3 then -4 else 2
def grad(b:V)(i:X):ℝ:=if h:i.val<3 then b ⟨i.val,h⟩ else 0
def δ(i j:X):ℝ:=if i=j then 1 else 0
def metric(B:ℝ)(i j:X):ℝ:=δ i j*η i*exp (w i*B)
def inverse(B:ℝ)(i j:X):ℝ:=δ i j*η i*exp (-(w i*B))
def metricD(B:ℝ)(b:V)(a i j:X):ℝ:=metric B i j*w i*grad b a
def Γ(B:ℝ)(b:V)(i j k:X):ℝ:=
  (∑l:X,inverse B i l*(metricD B b j l k+metricD B b k l j-metricD B b l j k))/2
theorem metric_actual_jet{B:ℝ}{d:V}{x:ℝ}{Bf:ℝ→ℝ}(a i j:X)
    (J:HasDerivAt Bf (grad d a) x)(H:Bf x=B):
    HasDerivAt (fun t=>metric (Bf t) i j) (metricD B d a i j) x:=by
  unfold metricD metric
  apply (((J.const_mul (w i)).exp).const_mul (δ i j*η i)).congr_deriv
  rw [H];ring
theorem inverse_actual_jet{B:ℝ}{d:V}{x:ℝ}{Bf:ℝ→ℝ}(a i j:X)
    (J:HasDerivAt Bf (grad d a) x)(H:Bf x=B):
    HasDerivAt (fun t=>inverse (Bf t) i j) (-inverse B i j*w i*grad d a) x:=by
  unfold inverse
  apply ((((J.const_mul (w i)).neg).exp).const_mul (δ i j*η i)).congr_deriv
  simp only [Pi.neg_apply,H];ring
theorem true_inv(B:ℝ)(i j:X):(∑k:X,metric B i k*inverse B k j)=δ i j:=by
  rw [Finset.sum_eq_single i]
  · by_cases h:i=j
    · subst j;have H:η i*η i=1:=by unfold η;split <;>norm_num
      unfold metric inverse δ
      simp only [if_true,one_mul]
      rw [show η i*exp (w i*B)*(η i*exp (-(w i*B)))=(η i*η i)*exp (w i*B+ -(w i*B)) by rw [exp_add];ring,H,add_neg_cancel,exp_zero,one_mul]
    · simp [metric,inverse,δ,h]
  · intro k hk hn
    have h:i≠k:=Ne.symm hn
    simp [metric,δ,h]
  · simp
def gamma(B:ℝ)(b:V)(i j k:X):ℝ:=
  if i.val<3 then
    if j.val<3 then
      if k.val<3 then -2*(δ i j*grad b k+δ i k*grad b j-δ j k*η i*η j*grad b i) else 0
    else if k.val<3 then 0 else -exp (6*B)*δ j k*η i*grad b i
  else
    if j.val<3 then if k.val<3 then 0 else δ i k*grad b j
    else if k.val<3 then δ i j*grad b k else 0
theorem Γsum(B:ℝ)(b:V)(i j k:X):
    Γ B b i j k=inverse B i i*(metricD B b j i k+metricD B b k i j-metricD B b i j k)/2:=by
  unfold Γ
  rw [Finset.sum_eq_single i]
  · intro l hl hn
    have h:i≠l:=Ne.symm hn
    simp [inverse,δ,h]
  · simp
theorem gamma_read(B:ℝ)(b:V)(i j k:X):Γ B b i j k=gamma B b i j k:=by
  rw [Γsum]
  have E:η i*η i=1:=by unfold η;split <;>norm_num
  have A:inverse B i i*metric B i k=δ i k:=by
    unfold inverse metric δ;by_cases h:i=k
    · subst k;simp only [ite_true,one_mul];rw [show η i*exp (-(w i*B))*(η i*exp (w i*B))=(η i*η i)*exp (-(w i*B)+w i*B) by rw [exp_add];ring,E,neg_add_cancel,exp_zero,one_mul]
    · simp [h]
  have C:inverse B i i*metric B j k=δ j k*η i*η j*exp ((w j-w i)*B):=by
    unfold inverse metric
    simp only [δ,ite_true,one_mul]
    rw [show (w j-w i)*B= -(w i*B)+w j*B by ring,exp_add]
    ring
  unfold metricD
  rw [show inverse B i i*(metric B i k*w i*grad b j+metric B i j*w i*grad b k-metric B j k*w j*grad b i)=
    (inverse B i i*metric B i k)*w i*grad b j+(inverse B i i*metric B i j)*w i*grad b k-
    (inverse B i i*metric B j k)*w j*grad b i by ring,A]
  have A2:inverse B i i*metric B i j=δ i j:=by
    unfold inverse metric δ;by_cases h:i=j
    · subst j;simp only [ite_true,one_mul];rw [show η i*exp (-(w i*B))*(η i*exp (w i*B))=(η i*η i)*exp (-(w i*B)+w i*B) by rw [exp_add];ring,E,neg_add_cancel,exp_zero,one_mul]
    · simp [h]
  rw [A2,C]
  unfold gamma
  by_cases hij:i=j
  · subst j
    by_cases hik:i=k
    · subst k
      by_cases hi:i.val<3
      · simp [δ,w,hi,←exp_add,E] <;> ring
      · simp [δ,w,grad,hi]
    · by_cases hi:i.val<3 <;>by_cases hk:k.val<3 <;>
        simp [δ,w,hik,Ne.symm hik,hi,hk,grad,←exp_add,E] <;>ring
  · by_cases hik:i=k
    · subst k
      by_cases hi:i.val<3 <;>by_cases hj:j.val<3 <;>
        simp [δ,w,hij,Ne.symm hij,hi,hj,grad,←exp_add,E] <;>ring
    · by_cases hjk:j=k
      · subst k
        by_cases hi:i.val<3 <;>by_cases hj:j.val<3 <;>
          simp [δ,w,hij,Ne.symm hij,hi,hj,grad,←exp_add,E] <;>try ring
        have jn:j≠0:=by intro Z;subst j;exact hj (by decide)
        simp [η,jn]
      · simp [δ,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk]
        <;>split <;>split <;>simp_all
#print axioms metric_actual_jet
#print axioms gamma_read
end AdS5CFT4.Gauge.STULong
