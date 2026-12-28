import AdS5CFT4.Perturbative.HagedornPermutedBound
/-! # Actual all-winding absolute convergence, uniform up to and through yH

Combine the positive physical two-singleton trace with two convergent
geometric winding sums. This controls the entire signed permuted trace
without assuming its explicit logarithmic closed form.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.Hagedorn
open Filter
open scoped Topology InnerProductSpace
open AdS5CFT4.Moduli.Letters (yH yH_range)
variable {α V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def windingMajor (b : ℝ) (k : ℕ×ℕ) := (b^2)^k.1*(b^2)^k.2
def globalMajor (S : ThermalInput α V) (b : ℝ) (z : (ℕ×ℕ)×(α×α)) :=
  windingMajor b z.1*diagonalWeight S b z.2

def PDsum (S : ThermalInput α V) (y : ℝ) :=
  ∑' z : (ℕ×ℕ)×(α×α),permutedTerm S y z.1.1 z.1.2 z.2

theorem major_hasSum (S : ThermalInput α V) {b : ℝ} (hb : 0≤b) (h1 : b<1) :
    HasSum (globalMajor S b) (((1-b^2)⁻¹)^2*physicalTrace b) := by
  have b2 : b^2<1 := pow_lt_one₀ hb h1 (by decide)
  have br : ‖b^2‖<1 := by rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg b)]
  have G := hasSum_geometric_of_norm_lt_one br
  have GP : HasSum (windingMajor b) (((1-b^2)⁻¹)^2) := by
    rw [pow_two]
    exact G.mul G (G.summable.mul_of_nonneg G.summable
      (fun _=>pow_nonneg (sq_nonneg b) _) (fun _=>pow_nonneg (sq_nonneg b) _))
  have D : HasSum (diagonalWeight S b) (physicalTrace b) := S.trace_identity b hb h1
  exact GP.mul D (GP.summable.mul_of_nonneg D.summable
    (fun k=>by unfold windingMajor;positivity) (fun p=>by unfold diagonalWeight;positivity))

theorem PD_absolute (S : ThermalInput α V) {y b : ℝ} (hy : 0≤y) (hb : y≤b) (h1 : b<1) :
    Summable (fun z : (ℕ×ℕ)×(α×α)=>‖permutedTerm S y z.1.1 z.1.2 z.2‖) :=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun z=>absolute_term_bound S hy hb h1.le z.1.1 z.1.2 z.2)
    (major_hasSum S (hy.trans hb) h1).summable

theorem PD_bound (S : ThermalInput α V) {y b : ℝ} (hy : 0≤y) (hb : y≤b) (h1 : b<1) :
    ‖PDsum S y‖≤((1-b^2)⁻¹)^2*physicalTrace b := by
  have H := PD_absolute S hy hb h1
  have M := major_hasSum S (hy.trans hb) h1
  unfold PDsum
  calc
    _≤∑' z:(ℕ×ℕ)×(α×α),‖permutedTerm S y z.1.1 z.1.2 z.2‖ := norm_tsum_le_tsum_norm H
    _≤∑' z:(ℕ×ℕ)×(α×α),globalMajor S b z :=
      H.tsum_le_tsum (fun z=>absolute_term_bound S hy hb h1.le z.1.1 z.1.2 z.2) M.summable
    _=_ := M.tsum_eq

/-- The all-index sum is the usual physical iterated double-winding trace.
There is no exchange of conditionally convergent sums. -/
theorem PD_iterated (S : ThermalInput α V) {y b : ℝ} (hy : 0≤y) (hb : y≤b) (h1 : b<1) :
    PDsum S y=∑' km:ℕ×ℕ,∑' p:α×α,permutedTerm S y km.1 km.2 p :=
  (PD_absolute S hy hb h1).of_norm.tsum_prod

/-- The permuted term has no additional residue at the first thermal pole:
bounded in a full interval containing the positive Hagedorn fugacity. -/
theorem PD_no_extra_pole (S : ThermalInput α V) :
    Tendsto (fun y:ℝ=>((yH-y):ℂ)*PDsum S y) (𝓝 yH) (𝓝 0) := by
  let b := (yH+1)/2
  have hb : yH<b := by unfold b;linarith [yH_range.2]
  have h1 : b<1 := by unfold b;linarith [yH_range.2]
  have N : ∀ᶠ y:ℝ in 𝓝 yH,y∈Set.Ioo 0 b := isOpen_Ioo.mem_nhds ⟨yH_range.1,hb⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have H : Tendsto (fun y:ℝ=>‖yH-y‖*(((1-b^2)⁻¹)^2*physicalTrace b))
      (𝓝 yH) (𝓝 0) := by
    have H0 : Tendsto (fun y:ℝ=>‖yH-y‖) (𝓝 yH) (𝓝 0) := by
      have C : Continuous (fun y:ℝ=>‖yH-y‖) := (continuous_const.sub continuous_id).norm
      have U := C.continuousAt (x:=yH)
      change Tendsto (fun y:ℝ=>‖yH-y‖) (𝓝 yH) (𝓝 ‖yH-yH‖) at U
      simpa only [sub_self,norm_zero] using U
    simpa only [zero_mul] using H0.mul_const (((1-b^2)⁻¹)^2*physicalTrace b)
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ H
  filter_upwards [N] with y hy
  rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (PD_bound S hy.1.le hy.2.le h1) (norm_nonneg _)

#print axioms PD_absolute
#print axioms PD_bound
#print axioms PD_iterated
#print axioms PD_no_extra_pole
end AdS5CFT4.Perturbative.Hagedorn
