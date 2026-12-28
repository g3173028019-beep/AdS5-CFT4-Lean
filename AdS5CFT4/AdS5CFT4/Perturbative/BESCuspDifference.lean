import AdS5CFT4.Perturbative.BESCuspFredholm
import AdS5CFT4.Perturbative.BESCuspWeighted
import AdS5CFT4.Perturbative.BESCuspDressingLeading
/-! # Dressed versus undressed actual solutions, without a uniform expansion.
The positive thermal L¹ difference is O(g⁴) despite the global operator
norm bound only O(g²) on the dressing kernel. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
open scoped Topology BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false
def dressKernel (g:ℝ):Kernel:=⟨Kd g,2*g^2*moment 1,
  mul_nonneg (by positivity) (moment_pos 1 (by decide)).le,continuous_Kd g,Kd_bound g⟩
theorem main_contraction (g:ℝ) (H:contraction g (fullKernel g)<1):contraction g (mainKernel g)<1:=by
  have M:0≤moment 1:=(moment_pos 1 (by decide)).le
  have E:contraction g (mainKernel g)≤contraction g (fullKernel g):=by
    unfold contraction mainKernel fullKernel major
    change 4*g^2*1*moment 1≤4*g^2*(1+2*g^2*moment 1)*moment 1
    gcongr
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) M)
  exact E.trans_lt H
def fullSolution (g:ℝ) (H:contraction g (fullKernel g)<1):B:=solve g (fullKernel g) H
def mainSolution (g:ℝ) (H:contraction g (fullKernel g)<1):B:=solve g (mainKernel g) (main_contraction g H)
def delta (g:ℝ) (H:contraction g (fullKernel g)<1):B:=fullSolution g H-mainSolution g H
def D (g:ℝ) (H:contraction g (fullKernel g)<1):ℝ:=weightedAbs (delta g H)
theorem delta_int (g:ℝ) (H:contraction g (fullKernel g)<1):
    IntegrableOn (fun s=>z s*|delta g H s|) (Ioi (0:ℝ)):=by
  have C:Continuous (fun s=>|delta g H s|):=continuous_abs.comp (delta g H).continuous
  apply thermal_L1 C.measurable ‖delta g H‖
  intro r
  rw [abs_abs]
  simpa only [Real.norm_eq_abs] using (delta g H).norm_coe_le_norm r
theorem apply_full_decompose (g:ℝ) (f:B) (t:ℝ):
    thermalApply (fullKernel g) f t=thermalApply (mainKernel g) f t+thermalApply (dressKernel g) f t:=by
  have E:(fun r:ℝ=>z r*((fullKernel g).run t r*f r))=
      fun r=>z r*((mainKernel g).run t r*f r)+z r*((dressKernel g).run t r*f r):=by
    funext r
    change z r*((Kmain g t r+Kd g t r)*f r)=z r*(Kmain g t r*f r)+z r*(Kd g t r*f r)
    ring
  unfold thermalApply
  rw [E,integral_add (apply_L1 (mainKernel g) f t) (apply_L1 (dressKernel g) f t)]
theorem apply_sub (k:Kernel) (f m:B) (t:ℝ):
    thermalApply k (f-m) t=thermalApply k f t-thermalApply k m t:=by
  have E:=congrArg (fun p:B=>p t) ((thermalOp k).map_sub f m)
  simpa only [thermalOp_apply,BoundedContinuousFunction.sub_apply] using E
theorem delta_eq (g:ℝ) (H:contraction g (fullKernel g)<1) (t:ℝ):
    delta g H t=Kd g t 0-4*g^2*(thermalApply (mainKernel g) (delta g H) t+
      thermalApply (dressKernel g) (fullSolution g H) t):=by
  have F:=solve_integral_equation g (fullKernel g) H t
  have M:=solve_integral_equation g (mainKernel g) (main_contraction g H) t
  change fullSolution g H t=Kmain g t 0+Kd g t 0-4*g^2*thermalApply (fullKernel g) (fullSolution g H) t at F
  change mainSolution g H t=Kmain g t 0-4*g^2*thermalApply (mainKernel g) (mainSolution g H) t at M
  rw [apply_full_decompose] at F
  unfold delta
  rw [BoundedContinuousFunction.sub_apply,apply_sub]
  linear_combination F-M
theorem apply_delta_bound (g:ℝ) (H:contraction g (fullKernel g)<1) (t:ℝ):
    |thermalApply (mainKernel g) (delta g H) t|≤D g H:=by
  have E:=weighted_abs_gate (delta g H : ℝ→ℝ) (Kmain g t) 1 (by norm_num) (Kmain_bound g t) (delta_int g H)
  unfold D thermalApply
  change |∫s in Ioi (0:ℝ),z s*(Kmain g t s*delta g H s)|≤weightedAbs (delta g H)
  simpa only [one_mul] using E
theorem dress_apply_small (g:ℝ) (f:B) (t:ℝ):
    |thermalApply (dressKernel g) f t|≤g^4*|t| *moment 2*moment 1*‖f‖:=by
  have E:=thermal_bound (f:=fun s=>Kd g t s*f s) (g^4*|t| *moment 2*‖f‖) (fun s=>by
    rw [abs_mul]
    exact mul_le_mul (Kd_small _ _ _) (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm s)
      (abs_nonneg _) (by positivity [(moment_pos 2 (by decide)).le]))
  change |thermalApply (dressKernel g) f t|≤_ at E
  convert E using 1 <;>ring
theorem delta_local (g:ℝ) (H:contraction g (fullKernel g)<1) (t:ℝ):
    |delta g H t|≤4*g^2*D g H+(g^4*moment 2+4*g^6*moment 2*moment 1*‖fullSolution g H‖)*|t|:=by
  rw [delta_eq]
  calc _≤|Kd g t 0|+|4*g^2*(thermalApply (mainKernel g) (delta g H) t+thermalApply (dressKernel g) (fullSolution g H) t)|:=by
          simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (Kd g t 0) (-(4*g^2*(thermalApply (mainKernel g) (delta g H) t+thermalApply (dressKernel g) (fullSolution g H) t)))
       _≤g^4*|t| *moment 2+4*g^2*(D g H+g^4*|t| *moment 2*moment 1*‖fullSolution g H‖):=by
          rw [abs_mul,abs_of_nonneg (show 0≤4*g^2 by positivity)]
          exact add_le_add (Kd_small _ _ _) (mul_le_mul_of_nonneg_left
            ((abs_add_le _ _).trans (add_le_add (apply_delta_bound _ H _) (dress_apply_small _ _ _))) (show 0≤4*g^2 by positivity))
       _=_:=by ring
theorem D_bound_implicit (g:ℝ) (H:contraction g (fullKernel g)<1):
    D g H≤4*g^2*D g H*moment 1+(g^4*moment 2+4*g^6*moment 2*moment 1*‖fullSolution g H‖)*moment 2:=by
  have E:=weightedAbs_bound (delta g H : ℝ→ℝ) (4*g^2*D g H)
    (g^4*moment 2+4*g^6*moment 2*moment 1*‖fullSolution g H‖) 0
    (fun s S=>by simpa only [zero_mul,add_zero,abs_of_pos S] using delta_local g H s)
  simpa only [D,zero_mul,add_zero] using E
theorem D_bound (g:ℝ) (H:contraction g (fullKernel g)<1):
    D g H≤g^4*(moment 2)^2*(1+4*g^2*moment 1*‖fullSolution g H‖)/(1-4*g^2*moment 1):=by
  have P:0<1-4*g^2*moment 1:=by
    have M:=main_contraction g H
    change 4*g^2*1*moment 1<1 at M
    linarith
  apply (le_div_iff₀ P).mpr
  have E:=D_bound_implicit g H
  linarith [show (D g H)*(1-4*g^2*moment 1)=(D g H)-4*g^2*D g H*moment 1 by ring,
    show g^4*(moment 2)^2*(1+4*g^2*moment 1*‖fullSolution g H‖)=
      (g^4*moment 2+4*g^6*moment 2*moment 1*‖fullSolution g H‖)*moment 2 by ring]
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.D_bound
