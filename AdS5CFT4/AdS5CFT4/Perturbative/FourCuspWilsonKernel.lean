import AdS5CFT4.Perturbative.TimelikeCuspLimits

/-! # Real one-gluon opposite-edge exchange for two spacelike diagonals

The standard four-dimensional gauge propagator is input. Null separated
neighboring edges are not integrated here. For opposite edges the two
actual affine line parameters give denominator S(1−x)(1−y)+Txy.
Use h=log(T/S), x=exp(t)/(exp(h)+exp(t)). The y integral is elementary;
the difference between non-square and square is a translated logistic
profile. No anomalous Ward identity or amplitude ansatz is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Wilson
open Real Set MeasureTheory Filter
open scoped Interval Topology
set_option linter.unusedSimpArgs false

def occ (t : ℝ) := exp t/(1+exp t)
def soft (t : ℝ) := log (1+exp t)
def xcoord (h t : ℝ) := exp t/(exp h+exp t)
def F (h t y : ℝ) := (1+exp h)*xcoord h t*(1-xcoord h t)/
  ((1-xcoord h t)*(1-y)+exp h*xcoord h t*y)
def oneEdge (h t : ℝ) := ∫ y in (0:ℝ)..1, F h t y
def delta (h t : ℝ) := occ t-occ (t-h)
def diffPrim (h t : ℝ) := soft t-soft (t-h)

theorem x_jet (h t : ℝ) : HasDerivAt (xcoord h) (xcoord h t*(1-xcoord h t)) t :=by
  have p:= (Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).const_add (exp h)) (by positivity)
  apply p.congr_deriv
  unfold xcoord;field_simp <;>ring

theorem occ_form (h t : ℝ) : xcoord h t=occ (t-h) :=by
  unfold xcoord occ;rw [exp_sub];have n:=exp_pos h;have m:=exp_pos t
  field_simp <;>ring
theorem occ_reflect (t : ℝ) : occ (-t)=1-occ t:=by
  unfold occ;rw [exp_neg];field_simp;ring
theorem quadratic_den {y : ℝ} (Y : y∈Icc (0:ℝ) 1) (t : ℝ) : 0<1+(exp t-1)*y :=by
  rcases eq_or_lt_of_le Y.1 with e|e
  · rw [←e];simp
  · nlinarith [mul_pos (exp_pos t) e,Y.2]
theorem radial_rewrite {y : ℝ} (Y : y∈Icc (0:ℝ) 1) (h t : ℝ) :
    F h t y=(1+exp h)*xcoord h t/(1+(exp t-1)*y) :=by
  have n:=quadratic_den Y t
  have d : (1-xcoord h t)*(1-y)+exp h*xcoord h t*y=
      (1-xcoord h t)*(1+(exp t-1)*y) :=by unfold xcoord;field_simp;ring
  unfold F;rw [d]
  have X : 1-xcoord h t≠0:=by
    have n : 0<exp h+exp t:=by positivity
    have l : xcoord h t<1:=(div_lt_one n).2 (by linarith [exp_pos h])
    linarith
  field_simp [X,n.ne']
theorem inner_eq (h t : ℝ) (T : t≠0) :
    oneEdge h t=(1+exp h)*xcoord h t*t/(exp t-1) :=by
  let d:=exp t-1
  have N : d≠0:=sub_ne_zero.mpr (fun k=>T (Real.exp_injective (k.trans Real.exp_zero.symm)))
  have cont : ContinuousOn (fun y : ℝ=>1/(1+d*y)) (uIcc 0 1):=by
    apply continuousOn_const.div ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn)
    intro y Y;exact (quadratic_den (by simpa using Y) t).ne'
  have D (y : ℝ) (Y : y∈uIcc (0:ℝ) 1) :
      HasDerivAt (fun z : ℝ=>log (1+d*z)/d) (1/(1+d*y)) y:=by
    have p:=((((hasDerivAt_id y).const_mul d).const_add 1).log (quadratic_den (by simpa using Y) t).ne').div_const d
    apply p.congr_deriv
    simp only [id_eq,mul_one];field_simp [N]
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt D cont.intervalIntegrable
  rw [oneEdge,intervalIntegral.integral_congr (fun y Y=>(radial_rewrite (by simpa using Y) h t))]
  rw [show (fun y : ℝ=>(1+exp h)*xcoord h t/(1+(exp t-1)*y))=(fun y=>(1+exp h)*xcoord h t*(1/(1+d*y))) by funext y;unfold d;ring]
  rw [intervalIntegral.integral_const_mul,I];simp [d];ring

theorem edge_at_zero (h : ℝ) : oneEdge h 0=1 :=by
  rw [oneEdge,intervalIntegral.integral_congr (fun y Y=>(radial_rewrite (by simpa using Y) h 0))]
  simp [xcoord,add_comm (exp h) 1,(show 1+exp h≠0 by positivity)]

theorem edge_difference (h t : ℝ) : oneEdge h t-oneEdge 0 t=t*delta h t :=by
  by_cases T : t=0
  · simp [T,edge_at_zero]
  have K : exp t-1≠0:=sub_ne_zero.mpr (fun k=>T (Real.exp_injective (k.trans Real.exp_zero.symm)))
  rw [inner_eq h t T,inner_eq 0 t T];unfold delta
  rw [←occ_form h t];unfold occ xcoord;simp only [exp_zero];field_simp [K];ring

end AdS5CFT4.Perturbative.FourCusp.Wilson
#print axioms AdS5CFT4.Perturbative.FourCusp.Wilson.edge_difference
