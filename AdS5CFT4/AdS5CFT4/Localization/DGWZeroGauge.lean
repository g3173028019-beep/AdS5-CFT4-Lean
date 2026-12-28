import AdS5CFT4.Localization.DGWRadial
import AdS5CFT4.Localization.MassIntegrated
/-! # Absolute Matsubara decomposition in the actual massive SU(2) model
The localization one-loop determinant's real mass and coupling derivatives
select Barnes modes j+1 with a signed rational density, not B₂ by fiat. -/
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal
noncomputable section
namespace AdS5CFT4.Localization.DGWZeroGauge
open MassKernel MassLaplacianKernel InstantonRadial InstantonResidue MassModular MassIntegrated DGWRadial

def part (j : ℕ) (s : ℝ) := 2*avg (fun x ↦term j (s*gap x))
theorem term_abs (j : ℕ) (x : ℝ) : |term j x|≤3*x^2*(1/p j^3) := by
  have P := p_pos j
  have q : 0<p j^2+x^2 := by positivity
  unfold term;rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0≤3*p j^3*x^2),
    abs_of_pos (pow_pos q 4)]
  have B : |p j^2-x^2|≤p j^2+x^2 := abs_le.2 ⟨by nlinarith only [sq_nonneg (p j)],by nlinarith only [sq_nonneg x]⟩
  calc
    _ ≤ 3*p j^3*x^2*(p j^2+x^2)/(p j^2+x^2)^4 := by gcongr
    _ = 3*x^2*(p j^3/(p j^2+x^2)^3) := by field_simp [q.ne'] <;>ring
    _ ≤ 3*x^2*(1/p j^3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_div_iff₀ (pow_pos q _) (pow_pos P _)).2
      have h := pow_le_pow_left₀ (sq_nonneg (p j)) (le_add_of_nonneg_right (sq_nonneg x)) 3
      convert h using 1 <;>ring

theorem jzero : J 0=0 := by rw [←(as_sum 0).tsum_eq];simp [term]
theorem jeven (x : ℝ) : J (-x)=J x := by rw [←(as_sum _).tsum_eq,←(as_sum x).tsum_eq];apply tsum_congr;intro n;simp [term]
theorem two (s : ℝ) (x : cartan 2) : pairJ s x=2*J (s*gap x) := by
  simp only [pairJ,Fin.sum_univ_two,X,gap,sub_self,mul_zero,jzero,zero_add,add_zero]
  rw [show s*(x 1-x 0)= -(s*(x 0-x 1)) by ring,jeven];ring

theorem summation (s : ℝ) : HasSum (fun j ↦part j s) (G 2 s) := by
  let f (j : ℕ) (x : cartan 2) := term j (s*gap x)
  let d (x : cartan 2) := 3*(s*gap x)^2
  have I : Integrable d (weylMeasure 2) := by
    simpa only [d,mul_pow,←mul_assoc,gap] using (MassPairs.int_gap (N:=2) 0 1 2).const_mul (3*s^2)
  have it (j : ℕ) : Integrable (f j) (weylMeasure 2) := by
    apply (I.mul_const (1/p j^3)).mono' (by apply Measurable.aestronglyMeasurable;unfold f term gap;fun_prop)
    exact Eventually.of_forall (fun x ↦by rw [Real.norm_eq_abs];exact term_abs _ _)
  have S : Summable (fun j ↦∫x,‖f j x‖ ∂weylMeasure 2) := by
    apply ((sum_moment (by decide : 1<3)).mul_left (∫x,d x ∂weylMeasure 2)).of_nonneg_of_le
      (fun _ ↦integral_nonneg (fun _ ↦norm_nonneg _))
    intro j;rw [←integral_mul_const];apply integral_mono (it j).norm (I.mul_const _);intro x;change ‖f j x‖≤_;rw [Real.norm_eq_abs];exact term_abs _ _
  have V := (hasSum_integral_of_summable_integral_norm it S).div_const (partition 2) |>.mul_left 2
  have T (x : cartan 2) : ∑' j,f j x=J (s*gap x) := (as_sum _).tsum_eq
  simp_rw [T] at V
  rw [true_integral];simp_rw [two];rw [integral_const_mul]
  convert V using 1 <;>first | rfl | ring

def shape (r : ℝ) := r^4*(1-r^2)/(1+r^2)^4

/-- Rescale the original Mehta gap separately for each actual j-mode. -/
theorem measured {Y : ℝ} (hY : 0<Y) (j : ℕ) :
    part j (1/(2*sqrt Y))=12*(p j)^2*Y*pref Y*
    ∫ r : ℝ,e ((p j)^2*Y) r * shape r := by
  let n := p j
  have hn : 0<n := p_pos j
  let s := 1/(2*sqrt Y)
  let g := fun z : ℝ ↦gaussianPDFReal 0 2 z*(z^2*term j (s*z))
  have R := radial (fun z ↦term j (s*z)) (by unfold term;fun_prop)
  have E : part j s=∫z : ℝ,g z := by
    rw [part,R,integral_gaussianReal_eq_integral_smul (by norm_num : (2:ℝ≥0)≠0)];change 2*((∫z : ℝ,g z)/2)=_;ring
  let b := 2*n*sqrt Y
  have bp : 0<b := by dsimp [b];positivity
  have bp2 : b^2=4*n^2*Y := by dsimp [b];rw [mul_pow,sq_sqrt hY.le];ring
  have bs : s*b=n := by dsimp [s,b];field_simp [(sqrt_pos.2 hY).ne']
  have P : sqrt (2*π*2)=2*sqrt π := by rw [show 2*π*2=4*π by ring,sqrt_mul (by norm_num:0≤(4:ℝ))];norm_num
  have F (r : ℝ) : g (b*r)=(6*n*Y/sqrt π)*(e (n^2*Y) r*shape r) := by
    unfold g;rw [gaussianPDFReal];simp only [NNReal.coe_ofNat,sub_zero,P,mul_pow,bp2,←mul_assoc,bs]
    unfold e shape term;change _=_
    rw [show -(4*n^2*Y*r^2)/(2*2)= -(n^2*Y)*r^2 by ring]
    rw [show p j=n by rfl]
    have d : n^2+(n*r)^2=n^2*(1+r^2) := by ring
    rw [d];field_simp [hn.ne',(sqrt_pos.2 pi_pos).ne',(by positivity : 1+r^2≠0)] <;>ring
  have V := Measure.integral_comp_mul_left g b
  simp_rw [F] at V;rw [integral_const_mul,abs_of_pos (inv_pos.mpr bp),smul_eq_mul] at V
  rw [show 1/(2*sqrt Y)=s by rfl,E]
  let I0 := ∫ r : ℝ,e (n^2*Y) r*shape r
  change (6*n*Y/sqrt π)*I0=b⁻¹*(∫z : ℝ,g z) at V
  change (∫z : ℝ,g z)=12*n^2*Y*pref Y*I0
  have eq : (∫z : ℝ,g z)=b*((6*n*Y/sqrt π)*I0) := by rw [V];field_simp [bp.ne']
  rw [eq];dsimp only [b,pref];ring

#print axioms summation
#print axioms measured
end AdS5CFT4.Localization.DGWZeroGauge
