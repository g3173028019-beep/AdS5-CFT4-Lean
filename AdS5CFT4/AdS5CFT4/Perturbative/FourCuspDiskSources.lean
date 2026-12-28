import AdS5CFT4.Perturbative.FourCuspTdualFlux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A momentum jump gives a boundary delta, not just an integrated flux

On an edge of the expanding worldsheet rectangle set its compactified
parameter t∈[−1,1]. A bounded sequence of genuine positions with respective
left/right limits has a weak derivative converging to a single delta at 0.
We state it for differentiable test functions with continuous derivative
(the customary compactly supported smooth tests are included). -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Tdual
open Real Set MeasureTheory Filter
open scoped Interval Topology
set_option linter.unusedSimpArgs false

theorem half_step {l h c M : ℝ} (L : l≤h) (F : ℝ→ℝ→ℝ) (g : ℝ→ℝ)
    (C : ∀R,Continuous (F R)) (G : Continuous g) (bound : ∀ R x,‖F R x‖≤M)
    (T : ∀x∈Ioo l h,Tendsto (fun R=>F R x) atTop (𝓝 c)) :
    Tendsto (fun R=>∫x in l..h,g x*F R x) atTop (𝓝 ((∫x in l..h,g x)*c)):=by
  simp_rw [intervalIntegral.integral_of_le L,integral_Ioc_eq_integral_Ioo]
  rw [←integral_mul_const]
  have GI : IntegrableOn (fun x=>‖g x‖*M) (Ioo l h):=
    ((G.norm.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  apply tendsto_integral_filter_of_dominated_convergence (fun x=>‖g x‖*M)
    (Eventually.of_forall fun R=>(G.mul (C R)).aestronglyMeasurable)
    (Eventually.of_forall fun R=>Eventually.of_forall fun x=>by simp only [Pi.mul_apply,norm_mul];exact mul_le_mul_of_nonneg_left (bound R x) (norm_nonneg _)) GI
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=l) (b:=h))] with x X
  exact (T x X).const_mul _

theorem boundary_delta (F J : ℝ→ℝ→ℝ) (f df : ℝ→ℝ) (l h M : ℝ)
    (D : ∀R t,HasDerivAt (F R) (J R t) t) (C : ∀R,Continuous (J R))
    (d : ∀t,HasDerivAt f (df t) t) (c : Continuous df) (bound : ∀R x,‖F R x‖≤M)
    (L : ∀x,x<0→Tendsto (fun R=>F R x) atTop (𝓝 l))
    (H : ∀x,0<x→Tendsto (fun R=>F R x) atTop (𝓝 h)) :
    Tendsto (fun R=>∫x in (-1:ℝ)..1,f x*J R x) atTop (𝓝 (f 0*(h-l))) :=by
  have cont (R : ℝ) : Continuous (F R):=continuous_iff_continuousAt.mpr (fun t=>(D R t).continuousAt)
  have lc:=half_step (l:= -1) (h:=0) (by norm_num) F df cont c bound (fun x X=>L x X.2)
  have hc:=half_step (l:=0) (h:=1) (by norm_num) F df cont c bound (fun x X=>H x X.1)
  have c1 (x y : ℝ) : (∫t in x..y,df t)=f y-f x:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>d t) (c.intervalIntegrable _ _)
  rw [c1] at lc hc
  have ends:=((H 1 (by norm_num)).const_mul (f 1)).sub ((L (-1) (by norm_num)).const_mul (f (-1)))
  have Z:=ends.sub (lc.add hc)
  rw [show f 1*h-f (-1)*l-((f 0-f (-1))*l+(f 1-f 0)*h)=f 0*(h-l) by ring] at Z
  apply Z.congr;intro R
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _=>d x) (fun x _=>D R x) (c.intervalIntegrable _ _) ((C R).intervalIntegrable _ _)]
  exact congrArg _ (intervalIntegral.integral_add_adjacent_intervals
    ((c.mul (cont R)).intervalIntegrable (-1) 0) ((c.mul (cont R)).intervalIntegrable 0 1))

theorem uniform_y {a b : ℝ} (A : 0<a) (B : |b|<1) (i : Fin 4) :
    ∃M,∀ u v,‖y a b u v i‖≤M:=by
  let K:=max (a*sqrt (1+b^2)) a
  have H : 0≤K:=A.le.trans (le_max_right _ _)
  refine ⟨K/(1-|b|),fun u v=>?_⟩
  rw [congrFun (projection A B u v).2 i,Real.norm_eq_abs]
  let x:=tanh u;let y:=tanh v
  have X : |x|≤1:=(abs_tanh_lt_one u).le
  have Y : |y|≤1:=(abs_tanh_lt_one v).le
  have lower : 1-|b|≤den b x y:=by
    have V : |b*x*y|≤|b|:=by
      rw [abs_mul,abs_mul]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left X (abs_nonneg b)) Y (abs_nonneg _) (by positivity)).trans_eq (by ring)
    unfold den;linarith [neg_abs_le (b*x*y)]
  have ratio (w : ℝ) (N : |w|≤K) : |w/den b x y|≤K/(1-|b|):=by
    rw [abs_div,abs_of_pos (den_pos B X Y)]
    exact div_le_div₀ H N (sub_pos.mpr B) lower
  change |edgeX a b x y i|≤_
  fin_cases i
  · apply ratio;rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤a*sqrt (1+b^2) by positivity)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left X (by positivity)) Y (abs_nonneg _) (by positivity)).trans ((by simpa only [mul_one,K] using le_max_left (a*sqrt (1+b^2)) a) : a*sqrt (1+b^2)*1*1≤K)
  · apply ratio;rw [abs_mul,abs_of_pos A];exact (mul_le_mul_of_nonneg_left X A.le).trans (by simpa [K] using le_max_right (a*sqrt (1+b^2)) a)
  · apply ratio;rw [abs_mul,abs_of_pos A];exact (mul_le_mul_of_nonneg_left Y A.le).trans (by simpa [K] using le_max_right (a*sqrt (1+b^2)) a)
  · change |(0:ℝ)|≤_;rw [abs_zero];exact div_nonneg H (sub_pos.mpr B).le

theorem signed_limit {e : ℝ} (H : e≠0) :
    Tendsto (fun R : ℝ=>tanh (R*e)) atTop (𝓝 (if 0<e then 1 else -1)):=by
  rcases lt_or_gt_of_ne H with E|E
  · rw [if_neg E.not_gt]
    have J:=tanh_lim.comp (tendsto_id.atTop_mul_const (neg_pos.mpr E))
    simpa only [Function.comp_def,id_eq,mul_neg,tanh_neg,neg_neg,Pi.neg_apply] using J.neg
  · rw [if_pos E];exact tanh_lim.comp (tendsto_id.atTop_mul_const E)

theorem directional_corner {a b p q : ℝ} (A : 0<a) (B : |b|<1) (P : p≠0) (Q : q≠0) (i : Fin 4) :
    Tendsto (fun R=>y a b (R*p) (R*q) i) atTop (𝓝 (edgeX a b (if 0<p then 1 else -1) (if 0<q then 1 else -1) i)):=by
  have U:=signed_limit P;have V:=signed_limit Q
  have DN : den b (if 0<p then 1 else -1) (if 0<q then 1 else -1)≠0:=(den_pos B (by split_ifs <;>norm_num) (by split_ifs <;>norm_num)).ne'
  have J:=((U.const_mul b).mul V).const_add 1
  have K : Tendsto (fun R=>edgeX a b (tanh (R*p)) (tanh (R*q)) i) atTop (𝓝 (edgeX a b (if 0<p then 1 else -1) (if 0<q then 1 else -1) i)):=by
    fin_cases i
    · exact (((U.const_mul (a*sqrt (1+b^2))).mul V).div J DN)
    · exact (U.const_mul a).div J DN
    · exact (V.const_mul a).div J DN
    · exact tendsto_const_nhds
  apply K.congr;intro R;exact congrFun (projection A B (R*p) (R*q)).2.symm i
end AdS5CFT4.Perturbative.FourCusp.Tdual
#print axioms AdS5CFT4.Perturbative.FourCusp.Tdual.boundary_delta
