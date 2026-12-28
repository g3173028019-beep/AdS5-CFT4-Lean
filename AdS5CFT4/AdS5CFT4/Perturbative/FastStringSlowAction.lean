import AdS5CFT4.Perturbative.FastStringPhaseSpace
import AdS5CFT4.Perturbative.FastStringLimit
import AdS5CFT4.Perturbative.SpinBerryForm

/-! # Slow-time canonical action from the constrained fast string

At fixed positive λ and J→∞ take transverse canonical momentum
p⊥=(λ/J)π₀, with π₀ not assumed zero. Eliminating the fiber slope by the
exact momentum constraint retains both p⊥² and mixed spatial work.
After subtracting the uniform rotation and its pure time derivative,
the local action in slow target time λt/J² converges to the Berry term
minus the spatial strain. All limits concern the specified scaling
regime, not an all-coupling Hamiltonian identity or a global solution.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.LongWave
open Finset Filter MeasureTheory Real Complex
open scoped Topology

def strainEff (n : ℕ) (lam a b c : ℝ) :=
 a+lam*(dx n)^2*b+lam^2*(dx n)^4*c^2
def localAction (n : ℕ) (lam B h a b c : ℝ) :=
 B+lam*(dx n)^2*h-scaled n lam (strainEff n lam a b c)

theorem mag_nonneg (u : Spinor) : 0≤mag u := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
theorem effective_pos (n : ℕ) {lam a b : ℝ} (l : 0≤lam) (A : 0≤a) (B : 0≤b) (c : ℝ) :
    0≤strainEff n lam a b c := by unfold strainEff;positivity

theorem from_constraints (n : ℕ) {lam et : ℝ} (l : 0<lam) (en : 0≤et)
    (u πt w y : Spinor) (hu : mag u=1) (hπ : dot (K u) πt=0) (hw : dot (K u) w=0)
    (a spatial : ℝ)
    (mixed : dot (momentum u πt ((n:ℝ)+1) (lam*dx n)) (slope u w spatial)=0)
    (mass : et^2=dot (momentum u πt ((n:ℝ)+1) (lam*dx n)) (momentum u πt ((n:ℝ)+1) (lam*dx n))+
      lam*dot (slope u w spatial) (slope u w spatial)) :
    dx n*dot (momentum u πt ((n:ℝ)+1) (lam*dx n)) (slope u y a)-a-
       (((n:ℝ)+1)/lam)*(et-((n:ℝ)+1))=
    localAction n lam (sip u y).im (dot πt y) (mag w) (mag πt) (dot πt w) := by
  let J:ℝ:=n+1
  have pos : 0<J:=by unfold J;positivity
  have d:J*dx n=1:=dx_total n
  obtain ⟨_,E⟩:=(solve_uniform hu hπ hw pos.ne' _ _ _ _).1 ⟨mixed,mass⟩
  have inv : 1/J=dx n :=rfl
  have term : et^2=J^2+lam*strainEff n lam (mag w) (mag πt) (dot πt w) := by
    change et^2=J^2+(lam*dx n)^2*mag πt+lam*(mag w+(lam*dx n*dot πt w/J)^2) at E
    rw [div_eq_mul_inv,←one_div,inv] at E
    unfold strainEff;linear_combination E
  have id : Real.sqrt (J^2+lam*strainEff n lam (mag w) (mag πt) (dot πt w))=et := by rw [←term,Real.sqrt_sq en]
  rw [canonical_one_form hu hπ,localAction,←rationalized _ l (effective_pos _ l.le (mag_nonneg _) (mag_nonneg _) _)]
  change dx n*(J*(a+(sip u y).im)+lam*dx n*dot πt y)-a-J/lam*(et-J)=
    (sip u y).im+lam*dx n^2*dot πt y-J/lam*(Real.sqrt (J^2+lam*strainEff n lam _ _ _)-J)
  rw [id];linear_combination (a+(sip u y).im)*d

theorem slow_pointwise (lam B h a b c : ℝ) :
    Tendsto (fun n=>localAction n lam B h a b c) atTop (𝓝 (B-a/2)) := by
  have H : ContinuousAt (fun t : ℝ=>B+lam*t^2*h-
      (a+lam*t^2*b+lam^2*t^4*c^2)/(1+Real.sqrt (1+lam*(a+lam*t^2*b+lam^2*t^4*c^2)*t^2))) 0 := by
    fun_prop (disch:=positivity)
  simpa [Function.comp_def,localAction,scaled,strainEff,show (1:ℝ)+1=2 by norm_num] using H.tendsto.comp dx_limit

theorem scaled_dominate (n : ℕ) {lam a b : ℝ} (hl : 0≤lam) (ha : 0≤a) (hb : 0≤b) (c : ℝ) :
    ‖scaled n lam (strainEff n lam a b c)‖≤a+lam*b+lam^2*c^2 := by
  let A:=strainEff n lam a b c
  have hA : 0≤A:=effective_pos n hl ha hb c
  have d : dx n≤1 := by unfold dx;rw [div_le_iff₀ (by positivity)];linarith [Nat.cast_nonneg (α:=ℝ) n]
  have d2 : dx n^2≤1 := by simpa using pow_le_one₀ (n:=2) (dx_pos n).le d
  have d4 : dx n^4≤1 := by simpa using pow_le_one₀ (n:=4) (dx_pos n).le d
  have small : A≤a+lam*b+lam^2*c^2 := by
    unfold A strainEff
    nlinarith only [mul_nonneg (mul_nonneg hl hb) (sub_nonneg.mpr d2),
      mul_nonneg (mul_nonneg (sq_nonneg lam) (sq_nonneg c)) (sub_nonneg.mpr d4)]
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤scaled n lam A by unfold scaled;positivity)]
  apply le_trans _ small
  apply (div_le_iff₀ (show 0<1+Real.sqrt (1+lam*A*dx n^2) by positivity)).2
  nlinarith [mul_nonneg hA (Real.sqrt_nonneg (1+lam*A*dx n^2))]

theorem integrated_slow {lam : ℝ} (hl : 0<lam) (B h a b c : ℝ→ℝ)
    (cB : Continuous B) (ch : Continuous h) (ca : Continuous a) (cb : Continuous b) (cc : Continuous c)
    (ha : ∀ x,0≤a x) (hb : ∀ x,0≤b x) :
    Tendsto (fun n=>∫ x in 0..1,localAction n lam (B x) (h x) (a x) (b x) (c x)) atTop
      (𝓝 (∫ x in 0..1,B x-a x/2)) := by
  let M:=fun x=> |B x|+lam*|h x|+(a x+lam*b x+lam^2*(c x)^2)
  have cM : Continuous M := by unfold M;fun_prop
  have meas (n : ℕ) : Continuous (fun x=>localAction n lam (B x) (h x) (a x) (b x) (c x)) := by
    have sa : Continuous (fun x=>strainEff n lam (a x) (b x) (c x)) :=by unfold strainEff;fun_prop
    exact (cB.add (ch.const_mul (lam*dx n^2))).sub (scaled_cont _ sa n)
  have bound (n : ℕ) (x : ℝ) : ‖localAction n lam (B x) (h x) (a x) (b x) (c x)‖≤M x := by
    have d : dx n≤1 :=by unfold dx;rw [div_le_iff₀ (by positivity)];linarith [Nat.cast_nonneg (α:=ℝ) n]
    have d2 : dx n^2≤1 := by simpa using pow_le_one₀ (n:=2) (dx_pos n).le d
    apply (norm_sub_le _ _).trans
    apply add_le_add _ (scaled_dominate n hl.le (ha x) (hb x) _)
    apply (norm_add_le _ _).trans
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg hl.le (sq_nonneg _))]
    nlinarith [mul_nonneg (mul_nonneg hl.le (abs_nonneg (h x))) (sub_nonneg.mpr d2)]
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact MeasureTheory.tendsto_integral_of_dominated_convergence M (fun n=>(meas n).aestronglyMeasurable)
    ((cM.intervalIntegrable 0 1).1) (fun n=>Filter.Eventually.of_forall (bound n))
    (Filter.Eventually.of_forall fun x=>slow_pointwise _ _ _ _ _ _)

end AdS5CFT4.Perturbative.LongWave
#print axioms AdS5CFT4.Perturbative.LongWave.from_constraints
#print axioms AdS5CFT4.Perturbative.LongWave.integrated_slow
