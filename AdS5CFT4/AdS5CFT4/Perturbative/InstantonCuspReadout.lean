import AdS5CFT4.Perturbative.InstantonCuspDResidue

/-! # SU(2) leading instanton cusp: fundamental versus adjoint

The 16-exact-fermion-mode saturated Wilson-loop top-component
tables f_F,f_A are the explicit semiclassical inputs of
arXiv:1704.00448 (4.16),(4.17); they are not inferred from the
conclusion (4.18). Their finite sums use the independently proved
Schwinger moduli double-pole factor. Include the anti-instanton with
the conjugate fugacity as an input, retaining the actual real
q+q̄ rather than assuming its sign at arbitrary theta angle.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.InstantonCusp
open Real Filter
open scoped Topology BigOperators

def fundTable : Fin 5→Fin 5→ℤ :=
  fun i j=>2^16*((![![0,0,-288,0,0],
    ![0,-144,0,288,0],
    ![-288,0,192,0,-36],
    ![0,288,0,-66,-12],
    ![0,0,-36,-12,-1]] : Fin 5→Fin 5→ℤ) i j)

def adjTable : Fin 6→Fin 6→ℤ :=
  fun i j=>2^20*((![![0,0,-72,0,0,0],
    ![0,144,-360,312,0,0],
    ![-72,-360,408,120,-144,0],
    ![0,312,120,-150,-48,16],
    ![0,0,-144,-48,24,8],
    ![0,0,0,16,8,1]] : Fin 6→Fin 6→ℤ) i j)

theorem fund_no_11 : fundTable 0 0=0 := by decide
theorem adj_no_11 : adjTable 0 0=0 := by decide

def ratioQ (i j : ℕ) : ℚ :=
  if i+j=0 then 0 else ((i+j-1).factorial:ℚ)/(i.factorial*j.factorial)

def weightedRatioQ {n : ℕ} (F : Fin n→Fin n→ℤ) : ℚ :=
  ∑ i,∑ j,(F i j:ℚ)*ratioQ i.val j.val

theorem cast_ratio (i j : ℕ) : (ratioQ i j:ℝ)=ratioNat i j := by
  unfold ratioQ ratioNat
  split_ifs <;>simp [Rat.cast_div]

theorem cast_weighted {n : ℕ} (F : Fin n→Fin n→ℤ) :
    (weightedRatioQ F:ℝ)=weightedRatio F := by
  simp [weightedRatioQ,weightedRatio,cast_ratio]

set_option maxRecDepth 4096 in
theorem fund_row_Q (i : Fin 5) :
    (∑ j,(fundTable i j:ℚ)*ratioQ i.val j.val)=
    (![(-9437184:ℚ),9437184,3538944,524288,-10403840]:Fin 5→ℚ) i := by
  fin_cases i <;>norm_num [fundTable,ratioQ,Fin.sum_univ_succ]

set_option maxRecDepth 4096 in
theorem adj_row_Q (i : Fin 6) :
    (∑ j,(adjTable i j:ℚ)*ratioQ i.val j.val)=
    (![(-37748736:ℚ),100663296,100663296,-79691776,-291504128,1306525696/5]:Fin 6→ℚ) i := by
  fin_cases i <;>norm_num [adjTable,ratioQ,Fin.sum_univ_succ]

theorem fund_sum_Q : weightedRatioQ fundTable=(-6340608:ℚ) := by
  unfold weightedRatioQ
  simp_rw [fund_row_Q]
  norm_num [Fin.sum_univ_succ]

theorem adj_sum_Q : weightedRatioQ adjTable=268435456/5 := by
  unfold weightedRatioQ
  simp_rw [adj_row_Q]
  norm_num [Fin.sum_univ_succ]

theorem fund_sum : weightedRatio fundTable=(-6340608:ℝ) := by
  rw [←cast_weighted,fund_sum_Q]
  norm_num

theorem adj_sum : weightedRatio adjTable=268435456/5 := by
  rw [←cast_weighted,adj_sum_Q]
  norm_num

/-- Actual one-instanton + anti-instanton semiclassical Wilson-loop
coefficient of the cusp double pole, with real combined fugacity w.
The source prefactor (3.16) and division by the representation
dimension d are the only physics normalization inputs here.
-/
def regulatedWilson {n : ℕ} (F : Fin n→Fin n→ℤ) (d : ℕ)
    (g w a S T μ : ℝ) :=
  g^8*w/((2:ℝ)^34*π^10*d)*weightedD F a S T μ

def cuspCoeff {n : ℕ} (F : Fin n→Fin n→ℤ) (d : ℕ) (g w : ℝ) :=
  -(g^8*w/((2:ℝ)^34*π^8*d))*weightedRatio F

theorem actual_Wilson_double_pole {n : ℕ} (F : Fin n→Fin n→ℤ)
    {d : ℕ} (hd : 0<d) (g w : ℝ) {S T μ : ℝ}
    (hS : 0<S) (hT : 0<T) (hμ : 0<μ) :
    Tendsto (fun a=>a^2*regulatedWilson F d g w a S T μ) rightZero
      (𝓝 (-2*cuspCoeff F d g w)) := by
  have E:=(weighted_pole F hS hT hμ).const_mul (g^8*w/((2:ℝ)^34*π^10*d))
  have C : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  have L : g^8*w/((2:ℝ)^34*π^10*d)*(2*π^2*weightedRatio F)=(-2)*cuspCoeff F d g w := by
    unfold cuspCoeff
    field_simp [C,Real.pi_ne_zero] <;>ring
  rw [L] at E
  apply E.congr'
  exact Eventually.of_forall (fun a=>by unfold regulatedWilson;ring)

def instantonScale (g w : ℝ) := (g^2/(4*π^2))^4*w

theorem fundamental_cusp (g w : ℝ) :
    cuspCoeff fundTable 2 g w=(387/8192:ℝ)*instantonScale g w := by
  unfold cuspCoeff instantonScale
  rw [fund_sum]
  field_simp [Real.pi_ne_zero] <;>ring

theorem adjoint_cusp (g w : ℝ) :
    cuspCoeff adjTable 3 g w=(-4/15:ℝ)*instantonScale g w := by
  unfold cuspCoeff instantonScale
  rw [adj_sum]
  field_simp [Real.pi_ne_zero] <;>ring

/-- At positive fugacity (in particular θ=0), the two selected
representations have opposite-sign nonperturbative cusp corrections,
whereas positive quadratic Casimirs in SU(2) are 3/4 and 2. -/
def semiclassicalFugacity (g theta : ℝ) :=
  2*exp (-8*π^2/g^2)*cos theta

theorem zero_theta_fugacity_pos (g : ℝ) : 0<semiclassicalFugacity g 0 := by
  simp [semiclassicalFugacity] <;> positivity

theorem opposite_instanton_signs {g w : ℝ} (hg : g≠0) (hw : 0<w) :
    0<cuspCoeff fundTable 2 g w ∧ cuspCoeff adjTable 3 g w<0 := by
  rw [fundamental_cusp,adjoint_cusp]
  have E : 0 < instantonScale g w := by unfold instantonScale;positivity
  constructor
  · exact mul_pos (by norm_num) E
  · exact mul_neg_of_neg_of_pos (by norm_num) E

theorem instanton_not_casimir_scaled {g w : ℝ} (hg : g≠0) (hw : 0<w) :
    cuspCoeff fundTable 2 g w/(3/4:ℝ) ≠ cuspCoeff adjTable 3 g w/2 := by
  obtain ⟨P,Q⟩:=opposite_instanton_signs hg hw
  exact ne_of_gt ((div_neg_of_neg_of_pos Q (by norm_num)).trans
    (div_pos P (by norm_num)))

#print axioms actual_Wilson_double_pole
#print axioms fundamental_cusp
#print axioms adjoint_cusp
#print axioms instanton_not_casimir_scaled
end AdS5CFT4.Perturbative.InstantonCusp
