import AdS5CFT4.Perturbative.FourCuspCutoffDominance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Universal finite corner correction for a genuine AdS radial cutoff

R=eʳ, U=r+d, V=r+e. Reflect the positive (u+v,u−v) quadrant about
(U,V). The exact cosh radial cutoff removes the two-dimensional corner
below, including both exponentially small branches of each cosh. Its
area tends to the SAME finite number for every boost and overall scale. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Radial
open Real Set MeasureTheory Filter
open scoped Topology
set_option linter.unusedSimpArgs false

def box (d e r : ℝ) : Set (ℝ×ℝ) := Ioo 0 (r+d) ×ˢ Ioo 0 (r+e)
def fourExp (d e r x y : ℝ) := exp (-x)+exp (-y)+exp (x-2*(r+d))+exp (y-2*(r+e))
def loss (d e r : ℝ) : Set (ℝ×ℝ) := box d e r ∩ {p | 1<fourExp d e r p.1 p.2}
def core : Set (ℝ×ℝ) := {p | 0<p.1 ∧ 0<p.2 ∧ 1≤exp (-p.1)+exp (-p.2)}
def factor (d e : ℝ) := 2+exp (d-e)+exp (e-d)

theorem loss_ms (d e r : ℝ) : MeasurableSet (loss d e r) :=
  (measurableSet_Ioo.prod measurableSet_Ioo).inter (measurableSet_lt measurable_const (by unfold fourExp;fun_prop))
theorem core_ms : MeasurableSet core :=by
  change MeasurableSet ({p : ℝ×ℝ | 0<p.1}∩({p : ℝ×ℝ | 0<p.2}∩{p : ℝ×ℝ | 1≤exp (-p.1)+exp (-p.2)}))
  apply MeasurableSet.inter (measurableSet_lt measurable_const measurable_fst)
  apply MeasurableSet.inter (measurableSet_lt measurable_const measurable_snd)
  exact measurableSet_le measurable_const (show Measurable (fun p : ℝ×ℝ=>exp (-p.1)+exp (-p.2)) by fun_prop)

theorem extra_bound {d e r x y : ℝ} (X : x≤r+d) (Y : y≤r+e) :
    fourExp d e r x y≤exp (-y)+factor d e*exp (-x) :=by
  have A : exp (x-2*(r+d))≤exp (-x):=exp_le_exp.mpr (by linarith)
  have B : exp (y-2*(r+e))≤exp (d-e)*exp (-x):=by rw [←exp_add];apply exp_le_exp.mpr;linarith
  unfold fourExp factor
  nlinarith [mul_nonneg (exp_pos (e-d)).le (exp_pos (-x)).le]

theorem loss_cover (d e r : ℝ) : loss d e r ⊆ cover (log (2*factor d e)) (2*factor d e+1) :=by
  rintro ⟨x,y⟩ ⟨⟨⟨x0,x1⟩,y0,y1⟩,P⟩
  change 1<fourExp d e r x y at P
  have F : 0<factor d e:=by unfold factor;positivity
  apply governed x0 y0 F;constructor
  · intro _;exact P.le.trans (extra_bound x1.le y1.le)
  · intro _;have H:=extra_bound y1.le x1.le
    simpa only [fourExp,factor,add_comm,add_left_comm,add_assoc] using (show 1≤exp (-x)+factor e d*exp (-y) by
      apply le_trans _ H;change 1≤fourExp e d r y x;unfold fourExp at *;linarith)

theorem extra_vanish (x d : ℝ) : Tendsto (fun r : ℝ=>exp (x-2*(r+d))) atTop (𝓝 0) :=by
  have H := ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot (G:=ℝ))).pow 2).const_mul (exp (x-2*d))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at H
  apply H.congr;intro r;dsimp only [Function.comp_apply];rw [sq,←exp_add,←exp_add];congr 1;ring

theorem stabilized (d e : ℝ) (p : ℝ×ℝ) : ∀ᶠ r in atTop, p∈loss d e r ↔ p∈core :=by
  rcases p with ⟨x,y⟩
  by_cases X : 0<x
  · by_cases Y : 0<y
    · have A : ∀ᶠ r : ℝ in atTop,x<r+d:=by filter_upwards [eventually_gt_atTop (x-d)] with r h;linarith
      have B : ∀ᶠ r : ℝ in atTop,y<r+e:=by filter_upwards [eventually_gt_atTop (y-e)] with r h;linarith
      by_cases C : 1≤exp (-x)+exp (-y)
      · filter_upwards [A,B] with r h k
        have F : 1<fourExp d e r x y:=by unfold fourExp;linarith [exp_pos (x-2*(r+d)),exp_pos (y-2*(r+e))]
        simp [loss,box,core,X,Y,h,k,F,C]
      · have H:=((extra_vanish x d).add (extra_vanish y e)).eventually_lt_const (show 0+0<1-(exp (-x)+exp (-y)) by linarith)
        filter_upwards [A,B,H] with r h k n
        have F : ¬1<fourExp d e r x y:=by unfold fourExp;linarith
        simp [loss,box,core,X,Y,h,k,F,C]
    · exact Eventually.of_forall (fun r=>by simp [loss,box,core,Y])
  · exact Eventually.of_forall (fun r=>by simp [loss,box,core,X])

theorem true_corner_limit (d e : ℝ) : Tendsto (fun r=>V.real (loss d e r)) atTop (𝓝 (V.real core)) :=by
  let S:=cover (log (2*factor d e)) (2*factor d e+1)
  have M : MeasurableSet S:=cover_ms _ _
  have N : V S≠⊤:=(cover_finite _ (by unfold factor;positivity)).ne
  let ind (s : Set (ℝ×ℝ)):=s.indicator (fun _=>(1:ℝ))
  have I : Integrable (ind S) V:=(integrable_indicator_iff M).mpr (integrableOn_const N)
  have D:=tendsto_integral_filter_of_dominated_convergence (μ:=V) (F:=fun r=>ind (loss d e r)) (f:=ind core) (ind S)
    (Eventually.of_forall (fun r=>(measurable_const.indicator (loss_ms d e r)).aestronglyMeasurable))
    (Eventually.of_forall (fun r=>Eventually.of_forall (fun p=>by
      by_cases a : p∈loss d e r
      · have b : p∈S:=loss_cover d e r a;simp [ind,a,b]
      · by_cases b : p∈S <;>simp [ind,a,b]))) I
    (Eventually.of_forall (fun p=>tendsto_const_nhds.congr' (by
      filter_upwards [stabilized d e p] with r H;by_cases c : p∈core <;>simp [ind,H,c])))
  have J (s : Set (ℝ×ℝ)) (H : MeasurableSet s) : (∫p,ind s p ∂V)=V.real s :=integral_indicator_one H
  simpa only [fun r=>J (loss d e r) (loss_ms d e r),J core core_ms] using D

end AdS5CFT4.Perturbative.FourCusp.Radial
#print axioms AdS5CFT4.Perturbative.FourCusp.Radial.true_corner_limit
