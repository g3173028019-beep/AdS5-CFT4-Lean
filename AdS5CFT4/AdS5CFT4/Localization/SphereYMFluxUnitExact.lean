import AdS5CFT4.Localization.SphereYMFluxMeasure
/-! # First nonzero compact 2d YM flux family: exact original Weyl measurement
The Weyl lattice offset, including the parity-half shift, is retained as
an actual character phase. The Fourier trace uses the positive argument
of an associated Laguerre polynomial, not the negative 4d Wilson one. -/
noncomputable section
open Real Complex Finset MeasureTheory ProbabilityTheory
namespace AdS5CFT4.Localization.SphereYMHeat
def offsetPhase {N : ℕ} (u : cartan N) (k : Lattice N) : ℂ :=
  ∏ i,AddCircle.fourier (k i) (u i:UnitAddCircle)
theorem dual_offset {N : ℕ} {A : ℝ} (hA : 0<A) (r s u : cartan N) (k : Lattice N) :
    dualCell hA r s u k=offsetPhase u k*dualCell hA r s 0 k := by
  unfold dualCell offsetPhase
  simp only [Pi.zero_apply,AddCircle.coe_zero,AddCircle.fourier_eval_zero,mul_one]
  rw [mul_sum]
  apply sum_congr rfl;intro p _
  rw [mul_sum]
  apply sum_congr rfl;intro q _
  rw [prod_mul_distrib]
  ring
def unitK {N : ℕ} (j : Fin N) (q : ℤ) : Lattice N := fun i ↦ if i=j then q else 0
theorem unit_offset {N : ℕ} (j : Fin N) (u : ℝ) (q : ℤ) :
    offsetPhase (fun _ : Fin N ↦ u) (unitK j q)=AddCircle.fourier q (u:UnitAddCircle) := by
  unfold offsetPhase unitK
  rw [←mul_prod_erase univ _ (mem_univ j)]
  simp only [if_true]
  have H : (∏ i ∈ univ.erase j, AddCircle.fourier (if i=j then q else 0) (u:UnitAddCircle))=1 := by
    apply prod_eq_one;intro i hi
    rw [if_neg (ne_of_mem_erase hi),AddCircle.fourier_zero]
  rw [H,mul_one]
theorem unit_char {N : ℕ} (j : Fin N) (q : ℤ) (x : cartan N) :
    fluxChar (unitK j q) x=fluxOsc q (x j) := by
  unfold fluxChar unitK
  rw [←mul_prod_erase univ _ (mem_univ j)]
  simp only [if_true]
  have H : (∏ i ∈ univ.erase j, fluxOsc (if i=j then q else 0) (x i))=1 := by
    apply prod_eq_one;intro i hi
    simp [ne_of_mem_erase hi,fluxOsc]
  rw [H,mul_one]
def unitFrequency (A : ℝ) (q : ℤ) : ℝ := -2*π*q/heatScale A
theorem unit_flux_measure {N : ℕ} {A : ℝ} (hA : 0<A) (j : Fin N) (q : ℤ) :
    dualCell hA 0 0 0 (unitK j q)=(zeroPrefactor N A:ℂ)*
      complexMGF (fun x : cartan N ↦ x j) (weylMeasure N) ((unitFrequency A q:ℂ)*I) := by
  rw [flux_actual hA]
  change heatSource A (fluxChar (unitK j q))=_
  rw [exact_heat_source hA]
  congr 1
  unfold complexMGF
  apply integral_congr_ae
  filter_upwards [] with x
  rw [unit_char]
  unfold fluxOsc unitFrequency
  simp only [Pi.smul_apply,smul_eq_mul]
  push_cast
  congr 1;ring
def unitFluxAverage (N : ℕ) {A : ℝ} (hA : 0<A) (u : ℝ) (q : ℤ) : ℂ :=
  (∑j : Fin N, dualCell hA 0 0 (fun _ ↦u) (unitK j q))/
    ((N:ℂ)*dualCell (N:=N) hA 0 0 0 0)
theorem unit_average_trace {N : ℕ} (hN : 0<N) {A : ℝ} (hA : 0<A) (u : ℝ) (q : ℤ) :
    unitFluxAverage N hA u q=AddCircle.fourier q (u:UnitAddCircle)*
      complexTrace N ((unitFrequency A q:ℂ)*I) := by
  unfold unitFluxAverage
  simp_rw [dual_offset hA (0:cartan N) 0 (fun _ ↦u),unit_offset,unit_flux_measure hA]
  rw [zero_cell_actual hA,zero_rescale hA,smul_zero,unit_eq_partition]
  simp_rw [ofReal_mul,←mul_assoc,←mul_sum]
  unfold complexTrace
  field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne',
    show (partition N:ℂ)≠0 by exact_mod_cast (partition_pos N).ne',
    show (zeroPrefactor N A:ℂ)≠0 by exact_mod_cast (zeroPrefactor_pos N hA).ne']
theorem actual_unit_laguerre {N : ℕ} (hN : 0<N) {A : ℝ} (hA : 0<A) (u : ℝ) (q : ℤ) :
    unitFluxAverage N hA u q=
      AddCircle.fourier q (u:UnitAddCircle)*((Real.exp (-(unitFrequency A q)^2/2)*
        associatedAtNeg N (-(unitFrequency A q)^2)/(N:ℝ):ℝ):ℂ) := by
  rw [unit_average_trace hN hA,measured_fourier]
theorem physical_frequency {N : ℕ} (hN : 0<N) {a : ℝ} (ha : 0<a) (q : ℤ) :
    unitFrequency (a/(2*N)) q^2=4*π^2*(N:ℝ)*q^2/a := by
  have H : 0< a/(2*(N:ℝ)) := by positivity
  unfold unitFrequency
  rw [div_pow,heatScale_sq H]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast hN.ne',ha.ne']
  ring
#print axioms actual_unit_laguerre
#print axioms physical_frequency
end AdS5CFT4.Localization.SphereYMHeat
