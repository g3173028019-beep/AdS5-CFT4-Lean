import AdS5CFT4.Perturbative.CircularFastSpin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Unaveraged long-wave limit of a periodic ferromagnetic chain

At each mesh length the sites are fixed, not averaged over translations.
A scalar mean-value theorem on each actual bond, followed by a uniform
tagged Riemann bound, identifies the continuum gradient energy for arbitrary
continuously differentiable profiles. Reference coordinate x runs from 0 to 1.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.LongWave
open Filter Set Finset MeasureTheory
open scoped Topology Interval

def dx (n : ℕ) : ℝ := 1/((n:ℝ)+1)
def site (n j : ℕ) : ℝ := (j:ℝ)*dx n
theorem dx_pos (n : ℕ) : 0<dx n := by unfold dx;positivity
theorem dx_total (n : ℕ) : ((n:ℝ)+1)*dx n=1 := by unfold dx;field_simp
theorem step_size (n j : ℕ) : site n (j+1)-site n j=dx n := by simp [site];ring
theorem mesh_in (n j : ℕ) (hj : j<n+1) :
    0≤site n j ∧ site n (j+1)≤1 := by
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) (dx_pos n).le
  · rw [←dx_total n,site]
    apply mul_le_mul_of_nonneg_right _ (dx_pos n).le
    exact_mod_cast (show j+1≤n+1 by omega)
theorem dx_limit : Tendsto dx atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem tagged_sum (F : ℝ→ℝ) (hc : Continuous F) (tag : ℕ→ℕ→ℝ)
    (ht : ∀ n j,j<n+1→tag n j∈Icc (site n j) (site n (j+1))) :
    Tendsto (fun n=>∑ j ∈ range (n+1),dx n*F (tag n j)) atTop
      (𝓝 (∫ x in 0..1,F x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hδF⟩:=(Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hc.continuousOn : ContinuousOn F (Icc 0 1)))) (ε/2) (by positivity)
  filter_upwards [dx_limit.eventually_lt_const hδ] with n hn
  have H : (∑ j ∈ range (n+1),∫ x in site n j..site n (j+1),F x) = ∫ x in 0..1,F x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _=>hc.intervalIntegrable _ _)]
    simp [site,dx_total]
  have bound (j : ℕ) (hj : j∈range (n+1)) :
      |dx n*F (tag n j)-(∫ x in site n j..site n (j+1),F x)|≤ (ε/2)*dx n := by
    have pos := dx_pos n
    have diff:=step_size n j
    have ord : site n j≤site n (j+1):=by linarith
    have hj' := mem_range.mp hj
    obtain ⟨lo,hi⟩:=mesh_in n j hj'
    obtain ⟨ta,tb⟩:=ht n j hj'
    have I:=intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=site n j) (b:=site n (j+1)) (f:=fun x=>F (tag n j)-F x) (C:=ε/2) (by
        intro x hx
        rw [Set.uIoc_of_le ord] at hx
        apply le_of_lt
        apply (show dist (F (tag n j)) (F x)<ε/2 from hδF _ ⟨le_trans lo ta,le_trans tb hi⟩
          _ ⟨le_trans lo hx.1.le,le_trans hx.2 hi⟩ (by rw [Real.dist_eq,abs_lt];constructor <;> linarith [hx.1,hx.2]))
      )
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const,diff,abs_of_pos pos] at I
    exact I
  rw [Real.dist_eq,←H,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range (n+1),|dx n*F (tag n j)-(∫ x in site n j..site n (j+1),F x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range (n+1),(ε/2)*dx n := Finset.sum_le_sum bound
    _ = ε/2 := by simp [nsmul_eq_mul];linear_combination ε/2*dx_total n
    _ < ε := by linarith

def chordSum (f : ℝ→ℝ) (n : ℕ) := ∑ j ∈ range (n+1),
  dx n*((f (site n (j+1))-f (site n j))/dx n)^2

theorem chord_limit (f v : ℝ→ℝ) (der : ∀ x,HasDerivAt f (v x) x) (cv : Continuous v) :
    Tendsto (chordSum f) atTop (𝓝 (∫ x in 0..1,(v x)^2)) := by
  have c : Continuous f := continuous_iff_continuousAt.mpr fun x=>(der x).continuousAt
  have mark (n j : ℕ) : ∃ t ∈ Ioo (site n j) (site n (j+1)),
      v t=(f (site n (j+1))-f (site n j))/dx n := by
    have D:=step_size n j
    obtain ⟨t,ht,e⟩:=exists_hasDerivAt_eq_slope f v
      (show site n j<site n (j+1) by linarith [dx_pos n]) c.continuousOn (fun x _=>der x)
    exact ⟨t,ht,D ▸ e⟩
  choose tag inside value using mark
  have q := tagged_sum (fun x=>(v x)^2) (cv.pow 2) tag (fun n j _=>Ioo_subset_Icc_self (inside n j))
  change Tendsto (fun n=>_) _ _
  simpa only [value,chordSum] using q

end AdS5CFT4.Perturbative.LongWave
#print axioms AdS5CFT4.Perturbative.LongWave.chord_limit
