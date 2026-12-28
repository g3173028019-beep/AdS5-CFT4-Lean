import AdS5CFT4.Protected.BFExchangeNewton
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # The evaluated exchange really inverts the critical five-dimensional KG equation
The full four transverse derivatives and the radial metric term act on the
true Newton solution. The source coefficient is exactly one for the two
bare Δ=2 legs, with m²L²=−4, not a fitted coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.BFExchange
open Real Filter Contact Four
open scoped Topology
def box (F:ℝ→E4→ℝ) (z:ℝ) (u:E4) := z^2*
  (iteratedDeriv 2 (fun w=>F w u) z+∑ i:Fin 4,iteratedDeriv 2 (fun t=>F z (u+step i t)) 0)-
  3*z*deriv (fun w=>F w u) z

lemma d2raw (f:ℝ→ℝ) : iteratedDeriv 2 f=deriv (deriv f) := by
  rw [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]

lemma twoProduct {f g:ℝ→ℝ} {x:ℝ} (hf:ContDiffAt ℝ 2 f x) (hg:ContDiffAt ℝ 2 g x) :
    iteratedDeriv 2 (fun y=>f y*g y) x=
    iteratedDeriv 2 f x*g x+f x*iteratedDeriv 2 g x+2*(deriv f x*deriv g x) := by
  rw [iteratedDeriv_fun_mul hf hg];norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one];ring

lemma box_scale (F:ℝ→E4→ℝ) (C z:ℝ) (u:E4) :
    box (fun w v=>C*F w v) z u=C*box F z u := by
  have d1 (f:ℝ→ℝ) : deriv (fun w=>C*f w) z=C*deriv f z := by
    simpa [iteratedDeriv_one] using (iteratedDeriv_const_mul_field (n:=1) (x:=z) C f)
  unfold box;simp_rw [iteratedDeriv_const_mul_field,d1,←Finset.mul_sum];ring

lemma k1_gen (w:ℝ) (u a:E4) : Kraw 1 w u a=genK 1 1 w (dist u a^2) := by
  simp [Kraw,genK,Real.rpow_neg_one,div_eq_mul_inv]

lemma box1 {z:ℝ} (hz:0<z) (u a:E4) :
    box (fun w v=>Kraw 1 w v a) z u= -3*Kraw 1 z u a := by
  unfold box;simp_rw [k1_gen,d2raw]
  change kleinGordon_gen 1 1 z u a=_
  rw [bulk_equation_gen 1 hz];ring

lemma pair_box {z:ℝ} (hz:0<z) (u a b:E4) :
    box (fun w v=>Kraw 1 w v a*Kraw 1 w v b) z u=
    -4*(Kraw 1 z u a*Kraw 1 z u b)-4*dist a b^2*(Kraw 2 z u a*Kraw 2 z u b) := by
  let A:=fun w v=>Kraw 1 w v a;let B:=fun w v=>Kraw 1 w v b
  have H (s:E4):ContDiffAt ℝ 2 (fun w=>Kraw 1 w u s) z := by
    simp only [Kraw,rpow_one];fun_prop (disch:=positivity)
  have J (s:E4) (i:Fin 4):ContDiffAt ℝ 2 (fun t=>Kraw 1 z (u+step i t) s) 0 := by
    simp only [Kraw,rpow_one,step_dist];fun_prop (disch:=norm_num;positivity)
  let op:=fun F:ℝ→E4→ℝ =>box F z u
  have S : ∀ i:Fin 4,u+step i 0=u := by intro i;simp [step]
  have M: op (fun w v=>A w v*B w v)=op A*B z u+A z u*op B+2*Derivative.dot 1 1 z u a b := by
    unfold op box Derivative.dot A B
    rw [twoProduct (H a) (H b),deriv_fun_mul ((H a).differentiableAt (by norm_num)) ((H b).differentiableAt (by norm_num))]
    simp_rw [twoProduct (J a _) (J b _),S,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul];ring
  change op (fun w v=>A w v*B w v)=_
  rw [M];change box (fun w v=>Kraw 1 w v a) z u*_+_*box (fun w v=>Kraw 1 w v b) z u+_=_
  rw [box1 hz,box1 hz,Derivative.dot_identity hz];norm_num;unfold A B;ring

theorem unit_source {z:ℝ} (hz:0<z) (u:E4) {a b:E4} (h:a≠b) :
    -box (fun w v=>solution w v a b) z u-4*solution z u a b=Kraw 2 z u a*Kraw 2 z u b := by
  have eq (w:ℝ) (v:E4) : solution w v a b=(4*dist a b^2)⁻¹*(Kraw 1 w v a*Kraw 1 w v b) := by unfold solution;ring
  simp_rw [eq];rw [box_scale,pair_box hz];field_simp [(dist_pos.mpr h).ne'] <;> ring

end AdS5CFT4.Protected.Witten.BFExchange
#print axioms AdS5CFT4.Protected.Witten.BFExchange.unit_source
