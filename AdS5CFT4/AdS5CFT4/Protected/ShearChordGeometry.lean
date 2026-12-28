import AdS5CFT4.Protected.ShearChordFunction
import AdS5CFT4.Gauge.ShearPlaneBulk
/-! # Chord coordinate on the true two-transverse-coordinate shear chart -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ShearChord
open Real Filter
open scoped Topology
def chord (z r t u:ℝ):=(z^2+r^2+t^2+u^2)/(2*z*r)
def Z₁ (z r t u:ℝ):=(1-(r^2+t^2+u^2)/z^2)/(2*r)
def Z₂ (z r t u:ℝ):=(r^2+t^2+u^2)/(r*z^3)
def X₁ (z r t:ℝ):=t/(z*r)
def X₂ (z r:ℝ):=1/(z*r)
def K (z r t u:ℝ):=r/(4*π)*(z*F (chord z r t u))
lemma chord_pos {z r t u:ℝ} (hz:0<z) (hr:0<r) (away:0<(z-r)^2+t^2+u^2):1<chord z r t u:=by
  unfold chord;rw [lt_div_iff₀ (by positivity)];nlinarith
lemma symmetry (z r t u:ℝ):chord z r t u=chord z r u t:=by unfold chord;ring
lemma zderiv {z r:ℝ} (hz:0<z) (hr:0<r) (t u:ℝ):
    HasDerivAt (fun w=>chord w r t u) (Z₁ z r t u) z:=by
  have H:=((((hasDerivAt_pow 2 z).add_const (r^2)).add_const (t^2)).add_const (u^2)).div
    (((hasDerivAt_id z).const_mul 2).mul_const r) (by dsimp;positivity)
  apply H.congr_deriv;unfold Z₁;dsimp;field_simp [hr.ne',hz.ne'] <;> ring
lemma zsecond {z r:ℝ} (hz:0<z) (hr:0<r) (t u:ℝ):
    HasDerivAt (fun w=>Z₁ w r t u) (Z₂ z r t u) z:=by
  have H:=((hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_const z (r^2+t^2+u^2)).div (hasDerivAt_pow 2 z) (by positivity))).div_const (2*r)
  apply H.congr_deriv;unfold Z₂;dsimp;field_simp [hr.ne',hz.ne'] <;> ring
lemma xderiv {z r:ℝ} (hz:0<z) (hr:0<r) (t u:ℝ):
    HasDerivAt (fun v=>chord z r v u) (X₁ z r t) t:=by
  have H:=(((hasDerivAt_pow 2 t).const_add (z^2+r^2)).add_const (u^2)).div_const (2*z*r)
  apply H.congr_deriv;unfold X₁;dsimp;field_simp [hr.ne',hz.ne'] <;> ring
lemma xsecond (z r t:ℝ): HasDerivAt (fun v=>X₁ z r v) (X₂ z r) t:=(hasDerivAt_id t).div_const _
theorem chord_gradient {z r:ℝ} (hz:0<z) (hr:0<r) (t u:ℝ):
    z^2*(Z₁ z r t u^2+X₁ z r t^2+X₁ z r u^2)=chord z r t u^2-1:=by
  unfold Z₁ X₁ chord;field_simp [hz.ne',hr.ne'];ring
theorem chord_hessian {z r:ℝ} (hz:0<z) (hr:0<r) (t u:ℝ):
    z^2*(Z₂ z r t u+2*X₂ z r)-z*Z₁ z r t u=3*chord z r t u:=by
  unfold Z₂ X₂ Z₁ chord;field_simp [hz.ne',hr.ne'];ring

lemma path_jet {f v:ℝ→ℝ} {t w:ℝ} (h:1<f t)
    (D:∀ᶠ x in 𝓝 t,HasDerivAt f (v x) x) (D₂:HasDerivAt v w t) (a b:ℝ):
    deriv (fun x=>(a+b*x)*F (f x)) t=b*F (f t)+(a+b*t)*(F₁ (f t)*v t) ∧
    deriv (deriv (fun x=>(a+b*x)*F (f x))) t=
      2*b*(F₁ (f t)*v t)+(a+b*t)*(F₂ (f t)*(v t)^2+F₁ (f t)*w):=by
  have V:=D.self_of_nhds
  have P (x:ℝ):HasDerivAt (fun s=>a+b*s) b x:=by simpa using (((hasDerivAt_id x).const_mul b).const_add a)
  have J (x:ℝ) (hg:1<f x) (Dv:HasDerivAt f (v x) x):HasDerivAt (fun y=>(a+b*y)*F (f y))
      (b*F (f x)+(a+b*x)*(F₁ (f x)*v x)) x:=(P x).mul ((fprime hg).comp x Dv)
  have E:deriv (fun y=>(a+b*y)*F (f y)) =ᶠ[𝓝 t] fun x=>b*F (f x)+(a+b*x)*(F₁ (f x)*v x):=by
    filter_upwards [D,V.continuousAt.eventually (lt_mem_nhds h)] with x hx hh using (J x hh hx).deriv
  refine ⟨(J t h V).deriv,?_⟩;rw [E.deriv_eq]
  have H:=(((fprime h).comp t V).const_mul b).add ((P t).mul ((((fsecond h).comp t V).mul D₂)))
  rw [show deriv (fun x=>b*F (f x)+(a+b*x)*(F₁ (f x)*v x)) t=_ from H.deriv];dsimp;ring
end AdS5CFT4.Protected.Witten.ShearChord
#print axioms AdS5CFT4.Protected.Witten.ShearChord.chord_hessian
