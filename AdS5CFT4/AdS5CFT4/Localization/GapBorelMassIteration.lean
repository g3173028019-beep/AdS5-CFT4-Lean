import AdS5CFT4.Localization.GapBorelMassBase
import AdS5CFT4.Localization.DGWRankMass
/-! # Exact unweighted moment of the rational Gaussian Borel recursion
The measured t-axis IBP turns each iteration into a universal
rising factor (−1/2)(1/2)... on the integrated shell. The remaining
zeroth shell difference is the independently integrated rational
function with mass −1/6.
-/
noncomputable section
open Real MeasureTheory Set Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.GapBorel
open DGWRankMass

def aMass:ℕ→ℝ
|0=>1
|h+1=>((h:ℝ)-1/2)*aMass h

theorem K_t_int(h n m:ℕ)(H:n < m):IntegrableOn (K h n m) (Ioi (0:ℝ)):=by
  apply ((shell_t_int n m H).const_mul (boundC h n m)).mono'
    (K_measurable h n m).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  rw [Real.norm_eq_abs]
  exact K_abs h n m T.out.le

theorem K_t_step(h n m:ℕ)(H:n < m):
    (∫t in Ioi (0:ℝ),K (h+1) n m t)=
      ((h:ℝ)+n+1/2)*(∫t in Ioi (0:ℝ),K h n m t)-
      (m+1:ℝ)*(∫t in Ioi (0:ℝ),K h (n+1) (m+1) t):=by
  let f:=fun t:ℝ↦((h:ℝ)+n+1/2)*K h n m t
  let g:=fun t:ℝ↦(m+1:ℝ)*K h (n+1) (m+1) t
  have A:IntegrableOn f (Ioi 0):=(K_t_int h n m H).const_mul _
  have B:IntegrableOn g (Ioi 0):=(K_t_int h (n+1) (m+1) (by omega)).const_mul _
  change (∫t in Ioi (0:ℝ),f t-g t)=_
  rw [integral_sub A B]
  unfold f g
  rw [integral_const_mul,integral_const_mul]

theorem K_t_mass(h n m:ℕ)(H:n < m):
    (∫t in Ioi (0:ℝ),K h n m t)=aMass h*(∫t in Ioi (0:ℝ),shell n m t):=by
  induction h generalizing n m with
  | zero=>simp [K,aMass,shell]
  | succ h ih=>
    rw [K_t_step h n m H,ih n m H,ih (n+1) (m+1) (by omega),aMass]
    have E:=t_recurrence n m H
    linear_combination aMass h*E

theorem D_t_int(h:ℕ):IntegrableOn (D h) (Ioi (0:ℝ)):=
  (K_t_int h 1 3 (by decide)).sub (K_t_int h 2 3 (by decide))

def prim0(t:ℝ):ℝ:=invShift t-3/2*(invShift t)^2+2/3*(invShift t)^3

theorem prim0_deriv{t:ℝ}(T:0 ≤ t):HasDerivAt prim0 (D 0 t) t:=by
  let A:=inv_D t T
  apply ((A.sub ((A.pow 2).const_mul (3/2))).add ((A.pow 3).const_mul (2/3))).congr_deriv
  unfold invShift D K
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp [show 1+t≠0 by positivity] <;>ring

theorem mass0:(∫t in Ioi (0:ℝ),D 0 t) = -(1:ℝ)/6:=by
  have U:=inv_decay
  have H: Tendsto prim0 atTop (𝓝 0):=by
    unfold prim0
    simpa using ((U.sub ((U.pow 2).const_mul (3/2))).add ((U.pow 3).const_mul (2/3)))
  have E:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=(0:ℝ))
    (fun t T↦prim0_deriv T.out) (D_t_int 0) H
  norm_num [prim0,invShift] at E
  simpa only [neg_div] using E

theorem D_t_mass(h:ℕ):(∫t in Ioi (0:ℝ),D h t)=aMass h*(-(1:ℝ)/6):=by
  unfold D
  rw [integral_sub (K_t_int h 1 3 (by decide)) (K_t_int h 2 3 (by decide)),
    K_t_mass h 1 3 (by decide),K_t_mass h 2 3 (by decide),←mul_sub]
  congr 1
  have E:=mass0
  unfold D at E
  rw [integral_sub (K_t_int 0 1 3 (by decide)) (K_t_int 0 2 3 (by decide))] at E
  simpa only [K,shell] using E

theorem generated_mass_iterate(n:ℕ):
    (∫t in Ioi (0:ℝ),generatedB n t)= -(1:ℝ)/4*(∑h∈indices n,c n h*aMass h):=by
  unfold generatedB
  rw [integral_const_mul,integral_finsetSum _ (fun h _↦(D_t_int h).const_mul _)]
  simp_rw [integral_const_mul,D_t_mass]
  have E:(∑h∈indices n,c n h*(aMass h*(-(1:ℝ)/6)))=
      (∑h∈indices n,c n h*aMass h)*(-(1:ℝ)/6):=by
    rw [sum_mul]
    apply sum_congr rfl
    intro h _
    ring
  rw [E]
  ring
#print axioms generated_mass_iterate
end AdS5CFT4.Localization.GapBorel
