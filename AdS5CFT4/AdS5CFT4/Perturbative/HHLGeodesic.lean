import AdS5CFT4.Perturbative.GiantMagnonCharge
import AdS5CFT4.Perturbative.KonishiRealPeriods

/-! # A true local massless insertion on the Euclidean heavy geodesic

The two boundary sites are the endpoints of an arbitrary diameter in ℝ⁴,
not just a coincident insertion at infinity.  Pull the Δ=4 kernel back to
the tunnelling AdS geodesic and integrate its entire worldline.  No known
three-point function or coupling derivative enters this calculation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HHL
open Real Filter MeasureTheory GiantMagnon
open scoped Topology
set_option linter.unusedSimpArgs false

abbrev Vec:=Fin 4→ℝ
def normSq (x:Vec):=∑i,x i^2
def dot (x y:Vec):=∑i,x i*y i
def squareDistance (x y:Vec):=∑i,(x i-y i)^2

def heavy (c v:Vec) (s:ℝ):Vec:=fun i=>c i+s*v i
def height (r κ τ:ℝ):=r*h (κ*τ)
def position (c v:Vec) (κ τ:ℝ):=heavy c v (w (κ*τ))
def pull (r κ:ℝ) (c v y:Vec) (τ:ℝ):=(height r κ τ/
      (height r κ τ^2+squareDistance (position c v κ τ) y))^4

theorem expand_distance (c v y:Vec) (s:ℝ):
    squareDistance (heavy c v s) y=normSq (c-y)+2*s*dot (c-y) v+s^2*normSq v:=by
  unfold squareDistance heavy normSq dot;simp only [Pi.sub_apply,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;ring

theorem true_denominator {r:ℝ} (c v y:Vec) (R:normSq v=r^2) (κ τ:ℝ):
    height r κ τ^2+squareDistance (position c v κ τ) y=
      (squareDistance (heavy c v 1) y+squareDistance (heavy c v (-1)) y)/2+
      (squareDistance (heavy c v 1) y-squareDistance (heavy c v (-1)) y)/2*w (κ*τ):=by
  simp only [height,position,expand_distance,R]
  linear_combination r^2*(hw_unit (κ*τ))

theorem shifted {a b:ℝ} (A:0<a) (B:0<b) (t:ℝ):
    let d:=sqrt (a*b);let s:=log (a/d);
    (a+b)/2*cosh t+(a-b)/2*sinh t=d*cosh (t+s):=by
  dsimp only
  have D:0<sqrt (a*b):=by positivity
  have Q:=sq_sqrt (show 0≤a*b by positivity)
  have K:exp (log (a/sqrt (a*b)))=a/sqrt (a*b):=exp_log (by positivity)
  rw [cosh_eq,sinh_eq,cosh_eq,exp_add,neg_add_rev,exp_add,exp_neg (log _),K]
  field_simp [D.ne',A.ne',B.ne'];linear_combination (-2*exp (-t))*Q

def wave4 (κ s τ:ℝ):=h (κ*τ+s)^4
theorem integrated_wave {κ:ℝ} (K:0<κ) (s:ℝ):
    Integrable (wave4 κ s) ∧ (∫τ:ℝ,wave4 κ s τ)=4/(3*κ):=by
  let G:ℝ→ℝ:=fun t=>(w (κ*t+s)^3/3-w (κ*t+s))/κ
  have C:Continuous (fun τ=> -(wave4 κ s τ)):=((sech_cont.comp (by fun_prop)).pow 4).neg
  have D (t:ℝ):HasDerivAt G (-(wave4 κ s t)) t:=by
    have U:HasDerivAt (fun t=>κ*t+s) κ t:=by simpa using ((hasDerivAt_id t).const_mul κ).add_const s
    have I:=(w_jet _).comp t U
    apply ((((I.pow 3).div_const 3).sub I).div_const κ).congr_deriv
    unfold wave4;dsimp only [Function.comp_apply];field_simp [K.ne']
    linear_combination 3*h (κ*t+s)^2*(hw_unit (κ*t+s))
  have lim {l:Filter ℝ} {z:ℝ} (W:Tendsto (fun t=>w (κ*t+s)) l (𝓝 z)):
      Tendsto G l (𝓝 ((z^3/3-z)/κ)):=((W.pow 3).div_const 3|>.sub W).div_const κ
  have U:Tendsto (fun t:ℝ=>κ*t+s) atTop atTop:=tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop K)
  have V:Tendsto (fun t:ℝ=>κ*t+s) atBot atBot:=tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot K)
  have G0:=Konishi.byPrimitive C D (lim (far.2.1.comp V)) (lim (far.1.comp U))
  obtain ⟨I,E⟩:=Konishi.actual_integral G0 (fun t=>by unfold wave4;exact neg_nonpos.mpr (by positivity))
  refine ⟨by simpa using I.neg,?_⟩
  rw [integral_neg] at E;field_simp [K.ne',pi_ne_zero] at E ⊢;linarith

theorem pull_shape {r:ℝ} (R:0<r) {κ:ℝ} (K:0<κ) (c v y:Vec) (V:normSq v=r^2)
    (A:0<squareDistance (heavy c v 1) y) (B:0<squareDistance (heavy c v (-1)) y):
    Integrable (pull r κ c v y) ∧ (∫τ:ℝ,pull r κ c v y τ)=
      (2*r)^4/(12*κ*(squareDistance (heavy c v 1) y)^2*(squareDistance (heavy c v (-1)) y)^2):=by
  let a:=squareDistance (heavy c v 1) y;let b:=squareDistance (heavy c v (-1)) y
  let d:=sqrt (a*b);let s:=log (a/d)
  have D:0<d:=sqrt_pos.mpr (mul_pos A B)
  have Q:d^2=a*b:=sq_sqrt (mul_pos A B).le
  have eq:(pull r κ c v y)=(fun τ=>(r/d)^4*wave4 κ s τ):=by
    funext τ
    have S:=(shifted A B (κ*τ))
    change (a+b)/2*cosh (κ*τ)+(a-b)/2*sinh (κ*τ)=d*cosh (κ*τ+s) at S
    unfold pull;rw [true_denominator _ _ _ V κ τ];change
      (height r κ τ/((a+b)/2+(a-b)/2*w (κ*τ)))^4=(r/d)^4*wave4 κ s τ
    unfold height wave4 h w;rw [tanh_eq_sinh_div_cosh,←mul_pow];congr 1
    have N:(a+b)/2+(a-b)/2*(sinh (κ*τ)/cosh (κ*τ))=d*cosh (κ*τ+s)/cosh (κ*τ):=by
      field_simp [(cosh_pos _).ne'];linear_combination 2*S
    rw [N];field_simp [D.ne',(cosh_pos _).ne']
  rw [eq,integral_const_mul,(integrated_wave K s).2];refine ⟨(integrated_wave K s).1.const_mul _,?_⟩
  change (r/d)^4*(4/(3*κ))=(2*r)^4/(12*κ*a^2*b^2)
  have Q4:d^4=a^2*b^2:=by rw [show d^4=(d^2)^2 by ring,Q];ring
  rw [div_pow,Q4];field_simp [K.ne',(show 0<a from A).ne',(show 0<b from B).ne'];ring

end AdS5CFT4.Perturbative.HHL
#print axioms AdS5CFT4.Perturbative.HHL.pull_shape
