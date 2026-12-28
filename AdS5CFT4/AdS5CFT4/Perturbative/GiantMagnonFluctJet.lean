import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
/-! # Actual complex-valued spatial fluctuation jets at p=π.
Use the same independently verified classical kink functions
h=sech σ,w=tanh σ. Complex two-jets encode genuine derivatives of
each ansatz, not an assigned formal polynomial differential. The old
classical source has a broad cold closure; retain the identical scalar
functions and recheck only these short derivative/endpoint lemmas. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Fluct
open Complex Real Filter
open scoped Topology

def h (u : ℝ) := 1/Real.cosh u
def w (u : ℝ) := Real.tanh u

theorem hw_unit (u : ℝ) : h u^2+w u^2=1 := by
  unfold h w;rw [Real.tanh_eq_sinh_div_cosh];field_simp
  linear_combination -(Real.cosh_sq_sub_sinh_sq u)
theorem h_jet (u : ℝ) : HasDerivAt h (-h u*w u) u := by
  have D:=(hasDerivAt_const u (1:ℝ)).div (Real.hasDerivAt_cosh u) (Real.cosh_pos _).ne'
  apply D.congr_deriv;unfold h w;rw [Real.tanh_eq_sinh_div_cosh];field_simp <;>ring
theorem w_jet (u : ℝ) : HasDerivAt w (h u^2) u := by
  have D:=(Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos _).ne'
  rw [show w=(fun t=>Real.sinh t/Real.cosh t) by funext t;exact Real.tanh_eq_sinh_div_cosh t]
  apply D.congr_deriv;unfold h;field_simp;linear_combination Real.cosh_sq_sub_sinh_sq u

def H (u : ℝ) : ℂ := h u
def W (u : ℝ) : ℂ := w u

theorem unit (u : ℝ) : H u^2+W u^2=1 := by
  unfold H W
  exact_mod_cast hw_unit u
theorem Hjet (u : ℝ) : HasDerivAt H (-(H u)*W u) u := by
  have D:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (h_jet u)
  convert D using 1
  · funext x;rfl
  · simp [H,W]
theorem Wjet (u : ℝ) : HasDerivAt W (H u^2) u := by
  have D:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (w_jet u)
  convert D using 1
  · funext x;rfl
  · simp [H,W]

structure J where
  val : ℂ
  d : ℂ
  dd : ℂ

def K (a : ℂ) : J := ⟨a,0,0⟩
def add (a b : J) : J := ⟨a.val+b.val,a.d+b.d,a.dd+b.dd⟩
def mul (a b : J) : J := ⟨a.val*b.val,a.d*b.val+a.val*b.d,a.dd*b.val+2*a.d*b.d+a.val*b.dd⟩
def Good (f : ℝ→J) : Prop := ∀u,HasDerivAt (fun x=>(f x).val) (f u).d u ∧
  HasDerivAt (fun x=>(f x).d) (f u).dd u

theorem goodK (a : ℂ) : Good (fun _=>K a) := fun u=>⟨hasDerivAt_const u a,hasDerivAt_const u 0⟩
theorem goodAdd {a b : ℝ→J} (A : Good a) (B : Good b) : Good (fun u=>add (a u) (b u)) :=
  fun u=>⟨(A u).1.add (B u).1,(A u).2.add (B u).2⟩
theorem goodMul {a b : ℝ→J} (A : Good a) (B : Good b) : Good (fun u=>mul (a u) (b u)) := by
  intro u
  refine ⟨(A u).1.mul (B u).1,?_⟩
  apply (((A u).2.mul (B u).1).add ((A u).1.mul (B u).2)).congr_deriv
  unfold mul;ring

def jH (u : ℝ) : J := ⟨H u,-H u*W u,H u*(1-2*H u^2)⟩
def jW (u : ℝ) : J := ⟨W u,H u^2,-2*H u^2*W u⟩
theorem goodH : Good jH := by
  intro u
  refine ⟨Hjet u,?_⟩
  apply (((Hjet u).neg).mul (Wjet u)).congr_deriv
  unfold jH
  simp only [Pi.neg_apply]
  linear_combination H u*unit u
theorem goodW : Good jW := by
  intro u
  refine ⟨Wjet u,?_⟩
  apply ((Hjet u).pow 2).congr_deriv
  unfold jW;ring

def plane (k : ℂ) (u : ℝ) : ℂ := Complex.exp (I*k*u)
theorem plane_jet (k : ℂ) (u : ℝ) : HasDerivAt (plane k) (I*k*plane k u) u := by
  have D:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_id' u)
  have E:=(D.const_mul (I*k)).cexp
  convert E using 1
  · funext x;rfl
  · simp [plane,Function.comp_def];ring

def jPlane (k : ℂ) (u : ℝ) : J := ⟨plane k u,I*k*plane k u,-k^2*plane k u⟩
theorem goodPlane (k : ℂ) : Good (jPlane k) := by
  intro u
  refine ⟨plane_jet k u,?_⟩
  apply ((plane_jet k u).const_mul (I*k)).congr_deriv
  unfold jPlane
  linear_combination k^2*plane k u*Complex.I_sq

theorem actual_second {f : ℝ→J} (F : Good f) (u : ℝ) :
    deriv (deriv (fun x=>(f x).val)) u=(f u).dd := by
  have E:deriv (fun x=>(f x).val)=fun x=>(f x).d := funext fun x=>(F x).1.deriv
  rw [E,(F u).2.deriv]

theorem tanhFar : Tendsto w atTop (𝓝 1) := by
  have q:=tendsto_exp_neg_atTop_nhds_zero.pow 2
  have T:=((tendsto_const_nhds (x:=(1:ℝ))).sub q).div ((tendsto_const_nhds (x:=(1:ℝ))).add q) (by norm_num)
  norm_num only [zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,add_zero,div_one] at T
  apply T.congr;intro t
  change (1-Real.exp (-t)^2)/(1+Real.exp (-t)^2)=Real.tanh t
  simp only [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,Real.exp_neg]
  field_simp

theorem sechFar : Tendsto h atTop (𝓝 0) := by
  have E : Tendsto (fun t : ℝ=>2*Real.exp (-t)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul 2
  apply squeeze_zero (fun (_ : ℝ)=>by unfold h;positivity) _ E
  intro x;unfold h;rw [div_le_iff₀ (Real.cosh_pos _),Real.cosh_eq,Real.exp_neg]
  field_simp; nlinarith [Real.exp_pos x]

theorem far_H : Tendsto H atTop (𝓝 0) ∧ Tendsto H atBot (𝓝 0) := by
  refine ⟨tendsto_ofReal_iff.mpr sechFar,tendsto_ofReal_iff.mpr ?_⟩
  change Tendsto (fun x=>1/Real.cosh x) atBot (𝓝 0)
  simpa only [Function.comp_def,h,Real.cosh_neg] using sechFar.comp (tendsto_neg_atBot_atTop (G:=ℝ))
theorem far_W : Tendsto W atTop (𝓝 1) ∧ Tendsto W atBot (𝓝 (-1)) := by
  refine ⟨tendsto_ofReal_iff.mpr tanhFar,tendsto_ofReal_iff.mpr ?_⟩
  change Tendsto Real.tanh atBot (𝓝 (-1:ℝ))
  simpa only [Function.comp_def,w,Real.tanh_neg,Pi.neg_apply,neg_neg] using (tanhFar.comp (tendsto_neg_atBot_atTop (G:=ℝ))).neg

end AdS5CFT4.Perturbative.GiantMagnon.Fluct
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Fluct.actual_second
