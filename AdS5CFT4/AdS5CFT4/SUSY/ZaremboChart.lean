import AdS5CFT4.SUSY.ZaremboCalibration
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
/-! Pull back the actual calibration by a two-coordinate sheet.
The induced metric uses true coordinate derivatives. The local
primitive of dX∧dY is X·dY; its curl is the calibrated area form
on a pseudo-holomorphic conformal sheet. Smoothness and equality
of the mixed derivatives are explicit local assumptions; a global
Stokes/regulated-worldsheet existence theorem is not asserted. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.ZaremboCalibration
abbrev Chart:=ℝ→ℝ→W
def t1(c:Chart)(s t:ℝ):W:=
 (fun j=>deriv (fun a=>(c a t).1 j) s,
  fun j=>deriv (fun a=>(c a t).2.1 j) s,
  fun j=>deriv (fun a=>(c a t).2.2 j) s)
def t2(c:Chart)(s t:ℝ):W:=
 (fun j=>deriv (fun b=>(c s b).1 j) t,
  fun j=>deriv (fun b=>(c s b).2.1 j) t,
  fun j=>deriv (fun b=>(c s b).2.2 j) t)
def coef(R:ℝ)(c:Chart)(s t:ℝ):ℝ:=warp R (c s t)
def induced(R:ℝ)(c:Chart)(s t:ℝ):Fin 2→Fin 2→ℝ:=fun i j=>
 metric (coef R c s t) (if i=0 then t1 c s t else t2 c s t)
   (if j=0 then t1 c s t else t2 c s t)
def area(R:ℝ)(c:Chart)(s t:ℝ):ℝ:=
 Real.sqrt (induced R c s t 0 0*induced R c s t 1 1-induced R c s t 0 1*induced R c s t 1 0)
def pull(c:Chart)(s t:ℝ):ℝ:=omega (t1 c s t) (t2 c s t)
def alpha1(c:Chart)(s t:ℝ):ℝ:=dot (c s t).1 (t1 c s t).2.1
def alpha2(c:Chart)(s t:ℝ):ℝ:=dot (c s t).1 (t2 c s t).2.1
lemma area_read(R:ℝ)(c:Chart)(s t:ℝ):
 area R c s t=ng (coef R c s t) (t1 c s t) (t2 c s t):=by
 unfold area induced ng gramDet
 norm_num
 rw [metric_comm _ (t2 c s t) (t1 c s t),pow_two]
theorem actual_sheet(R:ℝ)(c:Chart)(s t:ℝ)(hR:R≠0)
 (hr:0<dot (c s t).2.1 (c s t).2.1+dot (c s t).2.2 (c s t).2.2)
 (hc:induced R c s t 0 0=induced R c s t 1 1)
 (ho:induced R c s t 0 1=0):
 pull c s t≤area R c s t ∧
 (area R c s t=pull c s t↔
    t1 c s t=J (coef R c s t) (t2 c s t) ∧ (t2 c s t).2.2=0):=by
 have hA:0<coef R c s t:=warp_pos R (c s t) hR hr
 have H:metric (coef R c s t) (t1 c s t) (t1 c s t)=metric (coef R c s t) (t2 c s t) (t2 c s t):=by
  simpa [induced] using hc
 have O:metric (coef R c s t) (t1 c s t) (t2 c s t)=0:=by simpa [induced] using ho
 rw [area_read,pull]
 exact ⟨true_bound hA _ _ H O,saturation hA _ _ H O⟩

lemma alpha2_jet(c:Chart)(s t:ℝ)(M:X4)
 (hx:∀j,DifferentiableAt ℝ (fun a=>(c a t).1 j) s)
 (hxy:∀j,HasDerivAt (fun a=>(t2 c a t).2.1 j) (M j) s):
 HasDerivAt (fun a=>alpha2 c a t)
  (dot (t1 c s t).1 (t2 c s t).2.1+dot (c s t).1 M) s:=by
 have E(j:Fin 4):HasDerivAt (fun a=>(c a t).1 j*(t2 c a t).2.1 j)
    ((t1 c s t).1 j*(t2 c s t).2.1 j+(c s t).1 j*M j) s:=
   (hx j).hasDerivAt.mul (hxy j)
 have H:=HasDerivAt.fun_sum (u:=(Finset.univ:Finset (Fin 4))) (fun j _=>E j)
 convert H using 1
 · rfl
 · simp [dot,Finset.sum_add_distrib]
lemma alpha1_jet(c:Chart)(s t:ℝ)(M:X4)
 (hx:∀j,DifferentiableAt ℝ (fun b=>(c s b).1 j) t)
 (hxy:∀j,HasDerivAt (fun b=>(t1 c s b).2.1 j) (M j) t):
 HasDerivAt (fun b=>alpha1 c s b)
  (dot (t2 c s t).1 (t1 c s t).2.1+dot (c s t).1 M) t:=by
 have E(j:Fin 4):HasDerivAt (fun b=>(c s b).1 j*(t1 c s b).2.1 j)
    ((t2 c s t).1 j*(t1 c s t).2.1 j+(c s t).1 j*M j) t:=
   (hx j).hasDerivAt.mul (hxy j)
 have H:=HasDerivAt.fun_sum (u:=(Finset.univ:Finset (Fin 4))) (fun j _=>E j)
 convert H using 1
 · rfl
 · simp [dot,Finset.sum_add_distrib]
theorem actual_primitive(c:Chart)(s t:ℝ)(M:X4)
 (hx1:∀j,DifferentiableAt ℝ (fun a=>(c a t).1 j) s)
 (hx2:∀j,DifferentiableAt ℝ (fun b=>(c s b).1 j) t)
 (h12:∀j,HasDerivAt (fun a=>(t2 c a t).2.1 j) (M j) s)
 (h21:∀j,HasDerivAt (fun b=>(t1 c s b).2.1 j) (M j) t):
 deriv (fun a=>alpha2 c a t) s-deriv (fun b=>alpha1 c s b) t=pull c s t:=by
 rw [(alpha2_jet c s t M hx1 h12).deriv,(alpha1_jet c s t M hx2 h21).deriv,pull,omega,
     dot_comm (t2 c s t).1 (t1 c s t).2.1]
 ring
#print axioms actual_sheet
#print axioms actual_primitive
end AdS5CFT4.SUSY.ZaremboCalibration
