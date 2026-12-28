import AdS5CFT4.SUSY.SpectralCrossingJets

/-! # Heavy OPE bound from an explicit derivative probe
The light sector is kept with its true signed value. Since long multiplets
are even spin and obey Δ>ℓ+2, all exceptions below 4 are scalar. A positive
projector onto heavy primaries is not assumed: it follows from the derived
first-derivative inequality, then from the genuine Wronskian lower bound. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossSlope
open AdS5CFT4.SUSY.PositiveBlock AdS5CFT4.SUSY.PositiveOPE AdS5CFT4.SUSY.StressBootstrap
open AdS5CFT4.SUSY.StressCross Filter Finset Set
open scoped Topology

def measuredSlope (D:LongDatum) := weight D*deriv (crossing D.dimension D.spin) (1/2)
def cost (D:LongDatum) : ℝ := (D.dimension/4-1)*(D.spin+1:ℕ)*(1/2:ℝ)^D.dimension
def lights {ι:Type*} (d:ι→LongDatum) := {i:ι | (d i).dimension<4}
def lightSum {ι:Type*} (d:ι→LongDatum) := ∑' i,(lights d).indicator (fun j↦measuredSlope (d j)) i

theorem below_four_is_scalar {D:LongDatum} (h:D.dimension<4) : D.spin=0 := by
  have b:=D.long_bound;have e:=D.even_spin
  obtain ⟨k,hk⟩:=e
  by_contra n
  have k2:2 ≤ D.spin := by omega
  linarith [show (2:ℝ) ≤ D.spin by exact_mod_cast k2]

theorem heavy_cost {D:LongDatum} (h:4 ≤ D.dimension) :
    0 ≤ measuredSlope D ∧ weight D*cost D ≤ measuredSlope D := by
  have e:=heavy_sign D h
  have a:0 ≤ D.dimension/4-1:=by linarith
  have b:=(diagonal_lower_bound D.long_bound (r:=1/2) (by norm_num) (by norm_num)).1
  have lb:(D.dimension/4-1)*((D.spin+1:ℕ)*(1/2:ℝ)^D.dimension) ≤ deriv (crossing D.dimension D.spin) (1/2) :=
    (mul_le_mul_of_nonneg_left b a).trans e.1
  exact ⟨mul_nonneg (weight_nonneg D) e.2, by
    simpa only [measuredSlope,cost,mul_assoc] using mul_le_mul_of_nonneg_left lb (weight_nonneg D)⟩

theorem available_source {ι:Type*} (d:ι→LongDatum) {source:ℝ}
    (S:HasSum (fun i ↦ measuredSlope (d i)) source) :
    0 ≤ source-lightSum d ∧ ∀i,4 ≤ (d i).dimension → weight (d i)*cost (d i) ≤ source-lightSum d := by
  classical
  let f:ι→ℝ:=fun i ↦ measuredSlope (d i)
  let L:=lights d
  have sL:=S.summable.indicator L;have sH:=S.summable.indicator Lᶜ
  have hsum : (∑' i,Lᶜ.indicator f i)=source-lightSum d := by
    have Z:=sL.tsum_add sH
    have A:(fun i ↦ L.indicator f i+Lᶜ.indicator f i)=f := by
      funext i;by_cases u:i∈L <;> simp [u,Set.indicator]
    change (∑' i,(L.indicator f i+Lᶜ.indicator f i))=_ at Z
    rw [A,S.tsum_eq] at Z
    change _=source-∑' i,L.indicator f i
    linarith
  have G (i:ι) : 0 ≤ Lᶜ.indicator f i := by
    by_cases u:i∈L
    · simp [u,Set.indicator]
    · have h:4 ≤ (d i).dimension:=le_of_not_gt u
      simp only [Set.indicator_of_mem (Set.mem_compl u)];exact (heavy_cost h).1
  rw [←hsum]
  refine ⟨tsum_nonneg G,fun i hi ↦ ?_⟩
  have u:i∉L:=not_lt.mpr hi
  have one:=sH.le_tsum i (fun j _ ↦ G j)
  rw [Set.indicator_of_mem (Set.mem_compl u)] at one
  exact (heavy_cost hi).2.trans one

/-- For a strictly heavy primary, the BRR weight 2⁻ˡ|λ|² is bounded by
the *measured derivative of the actual short defect*, minus the true light
scalar sum, divided by the explicit positive cost. -/
theorem physical_heavy_bound {ι:Type*} (d:ι→LongDatum) (short:Four) {s:ℝ}
    (sH:1/2<s) (s1:s<1) (S:Summable (fun i ↦ contribution (d i) s))
    (cross:∀z∈lens s,defect (dressed short (StressBootstrap.series d)) z z 0 0=0)
    (i:ι) (hi:4<(d i).dimension) :
    weight (d i) ≤ ((deriv (shortSource short) ((1/2:ℝ):ℂ)).re-lightSum d)/cost (d i) := by
  have T:=differentiated_source d short sH s1 S cross
  have Q:0<cost (d i) := by
    have p:0<(d i).dimension/4-1:=by linarith
    unfold cost;positivity
  exact (le_div_iff₀ Q).mpr ((available_source d T).2 i hi.le)

#print axioms below_four_is_scalar
#print axioms physical_heavy_bound
end AdS5CFT4.SUSY.CrossSlope
