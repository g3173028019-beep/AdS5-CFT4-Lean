import AdS5CFT4.Perturbative.DualEuclideanBox
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
/-! # Absolute integrability of the actual off-shell box at distinct points.
A finite collection of translated local 1/r² singularities is integrable
in dimension four, while the distant product is bounded by a genuine
integrable Japanese-bracket fourth inverse power. A bounded intermediate
region is handled separately. Thus the inversion theorem has actual
finite Lebesgue content, not integral_undef at on-shell IR poles. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Dual.Box
open Real Set MeasureTheory Finset Metric Filter
open scoped Topology
theorem prop_nonneg (a x:E4):0≤propagator a x:=by unfold propagator;positivity
theorem prop_le {a x:E4} {d:ℝ} (D:0<d) (H:d≤dist x a):
    propagator a x≤(d^2)⁻¹:=by
  unfold propagator
  exact inv_anti₀ (sq_pos_of_pos D) ((sq_le_sq₀ D.le dist_nonneg).mpr H)
theorem kernel_nonneg (q:Quad) (x:E4):0≤kernel q x:=prod_nonneg fun i _=>prop_nonneg (q i) x
theorem kernel_measurable (q:Quad):Measurable (kernel q):=by
  unfold kernel propagator
  fun_prop
def near (d:ℝ) (a:E4):E4→ℝ:=(ball a d).indicator (propagator a)
theorem near_nonneg (d:ℝ) (a x:E4):0≤near d a x:=by unfold near;by_cases H:x∈ball a d <;>simp [H,prop_nonneg]
theorem local_singular (d:ℝ):IntegrableOn (fun x:E4=>(‖x‖^2)⁻¹) (ball 0 d):=by
  have H:1≤Module.finrank ℝ E4:=by simp [E4]
  apply integrableOn_ball_of_norm_le_rpow (μ:=volume) (C:=1) (α:=2) H (by norm_num [E4])
  · apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),one_mul,Real.rpow_neg (norm_nonneg x)]
    norm_num
  · exact (by fun_prop : Measurable (fun x:E4=>(‖x‖^2)⁻¹)).aestronglyMeasurable
theorem near_L1 (d:ℝ) (a:E4):Integrable (near d a):=by
  have H:Integrable ((ball (0:E4) d).indicator (fun x:E4=>(‖x‖^2)⁻¹)):=
    (integrable_indicator_iff measurableSet_ball).mpr (local_singular d)
  have E:near d a=fun x=>(ball (0:E4) d).indicator (fun y:E4=>(‖y‖^2)⁻¹) (x-a):=by
    funext x
    unfold near
    have F:dist (x-a) 0=dist x a:=by simp [dist_eq_norm]
    by_cases B:dist x a<d
    · have Y:x-a∈ball (0:E4) d:=by rw [mem_ball,F];exact B
      rw [indicator_of_mem (show x∈ball a d from B),indicator_of_mem Y]
      rfl
    · have Y:x-a∉ball (0:E4) d:=by rw [mem_ball,F];exact B
      rw [indicator_of_notMem (show x∉ball a d from B),indicator_of_notMem Y]
  rw [E]
  exact H.comp_sub_right a
theorem separated {q:Quad} (Q:Function.Injective q):
    ∃d:ℝ,0<d∧∀i j:Fin 4,i≠j→2*d≤dist (q i) (q j):=by
  let s:Set (Fin 4×Fin 4):={p|p.1≠p.2}
  have N:s.Nonempty:=⟨(0,1),by change (0:Fin 4)≠1;decide⟩
  obtain ⟨p,P,H⟩:=Set.exists_min_image s (fun p=>dist (q p.1) (q p.2)) s.toFinite N
  have D:0<dist (q p.1) (q p.2):=dist_pos.mpr (fun E=> (show p.1≠p.2 from P) (Q E))
  refine ⟨dist (q p.1) (q p.2)/2,by positivity,?_⟩
  intro i j I
  have B:=H (i,j) (show (i,j)∈s from I)
  linarith
theorem near_kernel_bound (q:Quad) {d:ℝ} (D:0<d)
    (Q:∀i j:Fin 4,i≠j→2*d≤dist (q i) (q j)) (x:E4) (i:Fin 4) (X:dist x (q i)<d):
    kernel q x≤((d^2)⁻¹)^3*∑ j:Fin 4,near d (q j) x:=by
  have A:∀j∈(univ.erase i:Finset (Fin 4)),propagator (q j) x≤(d^2)⁻¹:=by
    intro j J
    have P:(i:Fin 4)≠j:=(mem_erase.mp J).1.symm
    apply prop_le D
    have T:=dist_triangle (q i) x (q j)
    rw [dist_comm (q i) x] at T
    linarith [Q i j P]
  have B:(∏ j∈(univ.erase i:Finset (Fin 4)),propagator (q j) x)≤((d^2)⁻¹)^3:=by
    calc
      _≤∏ _j∈(univ.erase i:Finset (Fin 4)),(d^2)⁻¹:=
        prod_le_prod₀ (fun j _=>prop_nonneg (q j) x) A
      _=_:=by simp
  have C:propagator (q i) x≤∑ j:Fin 4,near d (q j) x:=by
    have E:near d (q i) x=propagator (q i) x:=by simp [near,Metric.mem_ball,X]
    rw [←E]
    exact single_le_sum (fun j _=>near_nonneg d (q j) x) (mem_univ i)
  unfold kernel
  rw [←mul_prod_erase univ (fun i=>propagator (q i) x) (mem_univ i)]
  calc
    _≤(∑ j:Fin 4,near d (q j) x)*((d^2)⁻¹)^3:=
      mul_le_mul C B (prod_nonneg fun j _=>prop_nonneg _ _) (sum_nonneg fun j _=>near_nonneg _ _ _)
    _=_:=by ring

def cap (q:Quad):ℝ:=2*(1+∑i:Fin 4,‖q i‖)
theorem cap_pos (q:Quad):0<cap q:=by unfold cap;positivity
theorem far_prop (q:Quad) (x:E4) (R:cap q<‖x‖) (i:Fin 4):
    propagator (q i) x≤8*(1+‖x‖^2)⁻¹:=by
  have Q:‖q i‖≤∑j:Fin 4,‖q j‖:=single_le_sum (fun j _=>norm_nonneg _) (mem_univ i)
  have X:2≤‖x‖:=by unfold cap at R;nlinarith [sum_nonneg (s:=univ) (fun j _=>norm_nonneg (q j))]
  have T:=dist_triangle x (q i) 0
  rw [dist_zero_right,dist_zero_right] at T
  have D:‖x‖/2≤dist x (q i):=by unfold cap at R;linarith
  have A:=prop_le (show 0<‖x‖/2 by linarith) D
  have B:((‖x‖/2)^2)⁻¹≤8*(1+‖x‖^2)⁻¹:=by
    have G:(1:ℝ)/(‖x‖/2)^2≤8/(1+‖x‖^2):=by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith
    simpa only [one_div,div_eq_mul_inv,one_mul] using G
  exact A.trans B
theorem far_kernel (q:Quad) (x:E4) (R:cap q<‖x‖):
    kernel q x≤8^4*((1+‖x‖^2)^4)⁻¹:=by
  unfold kernel
  calc
    _≤∏ i:Fin 4,8*(1+‖x‖^2)⁻¹:=prod_le_prod₀ (fun i _=>prop_nonneg _ _) (fun i _=>far_prop q x R i)
    _=_:=by simp [mul_pow,inv_pow]
theorem bounded_kernel {q:Quad} {d:ℝ} (D:0<d) (x:E4) (H:∀i:Fin 4,d≤dist x (q i)):
    kernel q x≤((d^2)⁻¹)^4:=by
  unfold kernel
  calc
    _≤∏ _i:Fin 4,(d^2)⁻¹:=prod_le_prod₀ (fun i _=>prop_nonneg _ _) (fun i _=>prop_le D (H i))
    _=_:=by simp
def compactCut (q:Quad) (x:E4):ℝ:=(closedBall (0:E4) (cap q)).indicator (fun _=>1) x
def tail (x:E4):ℝ:=((1+‖x‖^2)^4)⁻¹
theorem compact_L1 (q:Quad):Integrable (compactCut q):=
    (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const measure_closedBall_lt_top.ne)
theorem tail_L1:Integrable tail:=by
  have H:=integrable_rpow_neg_one_add_norm_sq (E:=E4) (μ:=volume) (r:=8) (by norm_num [E4])
  unfold tail
  convert H using 1
  funext x
  rw [show -(8:ℝ)/2=-(4:ℝ) by norm_num,Real.rpow_neg (by positivity)]
  exact congrArg (fun t:ℝ=>t⁻¹) (by simpa only [Nat.cast_ofNat] using
    (Real.rpow_natCast (1+‖x‖^2) 4).symm)
def major (q:Quad) (d:ℝ) (x:E4):ℝ:=
    ((d^2)⁻¹)^3*(∑ i:Fin 4,near d (q i) x)+((d^2)⁻¹)^4*compactCut q x+8^4*tail x
theorem major_L1 (q:Quad) (d:ℝ):Integrable (major q d):=by
  unfold major
  exact (((integrable_finsetSum _ (fun i _=>near_L1 d (q i))).const_mul _).add
    ((compact_L1 q).const_mul _)).add (tail_L1.const_mul _)
theorem major_bound (q:Quad) {d:ℝ} (D:0<d)
    (Q:∀i j:Fin 4,i≠j→2*d≤dist (q i) (q j)) (x:E4):
    kernel q x≤major q d x:=by
  have N:0≤∑ i:Fin 4,near d (q i) x:=sum_nonneg fun i _=>near_nonneg _ _ _
  have C:0≤compactCut q x:=by unfold compactCut;by_cases H:x∈closedBall (0:E4) (cap q)<;>simp [H]
  have T:0≤tail x:=by unfold tail;positivity
  have N1:0≤((d^2)⁻¹)^3*(∑ i:Fin 4,near d (q i) x):=by positivity
  have C1:0≤((d^2)⁻¹)^4*compactCut q x:=by positivity
  have T1:0≤(8:ℝ)^4*tail x:=by positivity
  unfold major
  by_cases H:∃i:Fin 4,dist x (q i)<d
  · obtain ⟨i,I⟩:=H
    exact (near_kernel_bound q D Q x i I).trans (by linarith)
  · have A (i:Fin 4):d≤dist x (q i):=le_of_not_gt (fun E=>H ⟨i,E⟩)
    by_cases R:cap q<‖x‖
    · exact (far_kernel q x R).trans (show (8:ℝ)^4*tail x≤_ by linarith)
    · have E:compactCut q x=1:=by
        unfold compactCut
        simp [Metric.mem_closedBall,dist_zero_right,le_of_not_gt R]
      rw [E,mul_one]
      exact (bounded_kernel D x A).trans (by linarith)
theorem actual_kernel_L1 (q:Quad) (Q:Function.Injective q):Integrable (kernel q):=by
  obtain ⟨d,D,H⟩:=separated Q
  apply (major_L1 q d).mono' (kernel_measurable q).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg q x)]
  exact major_bound q D H x
theorem actual_box_L1 (q:Quad) (Q:Function.Injective q):Integrable (density q):=
    (actual_kernel_L1 q Q).const_mul _
end AdS5CFT4.Perturbative.Dual.Box
#print axioms AdS5CFT4.Perturbative.Dual.Box.actual_box_L1
