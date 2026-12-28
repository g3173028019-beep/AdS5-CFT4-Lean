import AdS5CFT4.Perturbative.WheelFiniteShells
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Remove the coincident angular cutoffs on the four physical propagators

The real inverse quadratic kernels at distinct radii are recovered by
dominated convergence on the joint five-dimensional angular chart.
Consequently all angular off-diagonal modes cancel in the *full*
integral, not just in any fixed polynomial truncation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Wheel
open Real Set Filter MeasureTheory Finset
open scoped Chart Topology
set_option linter.unusedSimpArgs false

def weight (v:Angles) :=(2/π)*(1/π)^2*sin (v.1:ℝ)^2*sin (v.2.1.1:ℝ)^2*sin (v.2.2.1:ℝ)^2
def cosA (v:Angles):=cos (v.2.1.1:ℝ)
def cosB (v:Angles):=dot v.1 v.2.1.1 v.2.1.2
def cosC (v:Angles):=cos (v.2.2.1:ℝ)
def cosD (v:Angles):=dot v.1 v.2.2.1 v.2.2.2
theorem rim_factor (f g h j:ℝ→ℝ) (P:Angles) :
    onRim f g h j P=weight P*(f (cosA P)*g (cosB P)*h (cosC P)*j (cosD P)):=by
  unfold onRim onPair weight cosA cosB cosC cosD;ring
theorem chart_ranges (P:Angles) : cosA P∈Set.Icc (-1) 1 ∧ cosB P∈Set.Icc (-1) 1 ∧
    cosC P∈Set.Icc (-1) 1 ∧ cosD P∈Set.Icc (-1) 1:=
  ⟨⟨neg_one_le_cos _,cos_le_one _⟩,dot_bounds _ _ P.2.1.2.2,
   ⟨neg_one_le_cos _,cos_le_one _⟩,dot_bounds _ _ P.2.2.2.2⟩

def cap (r:ℝ) :=∑'n:ℕ,((n:ℝ)+1)*r^n
theorem trunc_bound {r x:ℝ} (H:0≤r) (R:r<1) (h:x∈Set.Icc (-1) 1) (N:ℕ) :
    |trunc r N x|≤cap r:=by
  calc
    _≤∑j∈range N,|spectral r j x|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑j∈range N,((j:ℝ)+1)*r^j:=sum_le_sum (fun i _=>spectral_bound H h i)
    _≤_ :=(majorant H R).sum_le_tsum _ (by intros;positivity)

theorem full_angles {r s u v:ℝ} (r0:0≤r) (r1:r<1) (s0:0≤s) (s1:s<1)
    (u0:0≤u) (u1:u<1) (v0:0≤v) (v1:v<1) :
    HasSum (fun n:ℕ=>(r*s*u*v)^n/((n:ℝ)+1)^2)
      (angular (resolvent r) (resolvent s) (resolvent u) (resolvent v)):=by
  let AP:=fun N=>onRim (trunc r N) (trunc s N) (trunc u N) (trunc v N)
  let lim:=onRim (resolvent r) (resolvent s) (resolvent u) (resolvent v)
  let BD:=fun P=>weight P*(cap r*cap s*cap u*cap v)
  have wc:Continuous weight:=by unfold weight;fun_prop
  have BB : Integrable BD:= (wc.mul_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have TC (q:ℝ) (N:ℕ):Continuous (trunc q N):=by
    unfold trunc spectral;apply continuous_finsetSum;intro i _;exact (wave_cont i).const_mul _
  have C (n:ℕ):Continuous (AP n):=by
    change Continuous (onRim _ _ _ _)
    unfold onRim onPair dot;fun_prop
  have B (n:ℕ) : ∀ᵐ P:Angles,‖AP n P‖≤BD P:=by
    apply Eventually.of_forall;intro P
    obtain ⟨A,B,C,D⟩:=chart_ranges P
    simp only [AP,BD,rim_factor,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤weight P by unfold weight;positivity)]
    have U:=trunc_bound r0 r1 A n
    have V:=trunc_bound s0 s1 B n
    have J:=trunc_bound u0 u1 C n
    have K:=trunc_bound v0 v1 D n
    have R:0≤cap r:=(abs_nonneg _).trans U
    have S:0≤cap s:=(abs_nonneg _).trans V
    have T:0≤cap u:=(abs_nonneg _).trans J
    have I:=mul_le_mul U V (abs_nonneg _) R
    have II:=mul_le_mul I J (abs_nonneg _) (mul_nonneg R S)
    exact mul_le_mul_of_nonneg_left (mul_le_mul II K (abs_nonneg _) (mul_nonneg (mul_nonneg R S) T)) (by unfold weight;positivity)

  have L (P:Angles):Tendsto (fun n=>AP n P) atTop (𝓝 (lim P)):=by
    obtain ⟨A,B,C,D⟩:=chart_ranges P
    simp only [AP,lim,rim_factor]
    exact (((((uniform r0 r1).tendsto_at A).mul ((uniform s0 s1).tendsto_at B)).mul ((uniform u0 u1).tendsto_at C)).mul ((uniform v0 v1).tendsto_at D)).const_mul _
  have T:=tendsto_integral_of_dominated_convergence BD (fun n=>(C n).aestronglyMeasurable) BB B (Eventually.of_forall L)
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun (n:ℕ)=>by positivity) _).mpr
  apply T.congr;intro N;exact cutoff_angular r s u v N

end AdS5CFT4.Perturbative.Wheel
#print axioms AdS5CFT4.Perturbative.Wheel.full_angles
