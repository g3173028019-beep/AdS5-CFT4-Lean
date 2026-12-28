import AdS5CFT4.Localization.InstantonMode
import AdS5CFT4.Localization.MatrixGapWords
/-! # Instanton action, Fourier phase, nonzero SU(2) fluctuation coefficient
Our Gaussian Weyl measure derives the chiral Laplacian amplitude; its
inverse-coupling expansion is bounded for every positive coupling. The
classical D(−1) DBI and RR Wess–Zumino weights are the independent bulk
input. This identifies the classical action and axion angle, not a bulk
one-loop determinant or a modular completion. -/
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.InstantonDictionary
open InstantonResidue InstantonMode

def spectral (t z : ℝ) := -z/(1+t*z)^2-t*z/(2*(1+t*z)^3)
theorem spectral_identity {y : ℝ} (h : 0<y) (z : ℝ) (hz : 0≤z) :
    y^2/4*(f2 y z-4*f1 y z)=spectral (1/y) z := by
  unfold f1 f2 spectral
  have p : y+z≠0 := by positivity
  field_simp [h.ne',p] <;> ring

theorem spectral_integrable {y : ℝ} (h : 0<y) : Integrable (fun x ↦spectral (1/y) (b x)) (weylMeasure 2) :=
  (((i2 h).sub ((i1 h).const_mul 4)).const_mul (y^2/4)).congr (Eventually.of_forall (fun x ↦ spectral_identity h _ (b_nn x)))

theorem measured {y : ℝ} (h : 0<y) : A y=avg (fun x ↦spectral (1/y) (b x)) := by
  unfold A H1 H2 avg
  rw [show y^2/4*((∫ x,f2 y (b x) ∂weylMeasure 2)/partition 2-4*((∫ x,f1 y (b x) ∂weylMeasure 2)/partition 2))=
    (y^2/4*((∫ x,f2 y (b x) ∂weylMeasure 2)-4*(∫ x,f1 y (b x) ∂weylMeasure 2)))/partition 2 by ring,
    ←integral_const_mul 4,←integral_sub (i2 h) ((i1 h).const_mul 4),←integral_const_mul]
  congr 1;apply integral_congr_ae;filter_upwards with x;exact spectral_identity h _ (b_nn x)

theorem cubic : avg (fun x ↦(b x)^3)=105/512 := by
  have H := MatrixGapWords.gap6 2
  have eqn (x : cartan 2) : MassPairs.pair 6 x=8192*(b x)^3 := by
    simp [MassPairs.pair,Fin.sum_univ_two,b];ring
  unfold MassPairs.P at H;simp_rw [eqn] at H;rw [integral_const_mul] at H
  unfold avg;norm_num at H;linear_combination H/8192

theorem enclosure (t z : ℝ) (ht : 0≤t) (hz : 0≤z) :
    -3*t^2*z^3≤spectral t z+z-t*(2*z^2-z/2) ∧ spectral t z+z-t*(2*z^2-z/2)≤3*t^2*z^2/2 := by
  have p : 0<1+t*z := by positivity
  constructor
  · unfold spectral;field_simp [p.ne'];apply sub_nonneg.mp;ring_nf;positivity
  · unfold spectral;field_simp [p.ne'];apply sub_nonneg.mp;ring_nf;positivity

/-- Uniform, non-asymptotic error enclosure also proves both weak-coupling
coefficients of the bona-fide one-instanton mode. -/
theorem weak_band {y : ℝ} (h : 0<y) :
    -(315/512)*(1/y)^2≤A y+3/8-(9/32)*(1/y) ∧
    A y+3/8-(9/32)*(1/y)≤(45/128)*(1/y)^2 := by
  let t := 1/y
  let rem (x : cartan 2) := spectral t (b x)+b x-t*(2*(b x)^2-b x/2)
  have J := ((int_bpow 2).const_mul 2).sub (intB.div_const 2)
  have I : Integrable rem (weylMeasure 2) := ((spectral_integrable h).add intB).sub (J.const_mul t)
  have E : avg rem=A y+3/8-9/32*t := by
    rw [measured h,←b_mean,show (9/32:ℝ)=2*(15/64)-(3/8)/2 by norm_num,←b_square,←b_mean]
    unfold avg rem;erw [integral_sub ((spectral_integrable h).add intB) (J.const_mul t),integral_add (spectral_integrable h) intB,integral_const_mul,
      integral_sub ((int_bpow 2).const_mul 2) (intB.div_const 2),integral_const_mul,integral_div 2 b];dsimp [t];ring
  have L := integral_mono ((int_bpow 3).const_mul (-3*t^2)) I (fun x ↦(enclosure t (b x) (by dsimp [t];positivity) (b_nn x)).1)
  have U := integral_mono I ((int_bpow 2).const_mul (3*t^2/2)) (fun x ↦(enclosure t (b x) (by dsimp [t];positivity) (b_nn x)).2.trans_eq (by ring))
  rw [integral_const_mul] at L U
  have L' := div_le_div_of_nonneg_right L (partition_pos 2).le
  have U' := div_le_div_of_nonneg_right U (partition_pos 2).le
  change _≤avg rem at L';change avg rem≤_ at U';rw [E] at L' U'
  have J3 := cubic;have J2 := b_square;unfold avg at J3 J2
  change _≤A y+3/8-9/32*t ∧ A y+3/8-9/32*t≤_
  constructor
  · calc _ = -3*t^2*((∫ x,b x^3 ∂weylMeasure 2)/partition 2) := by rw [J3];dsimp [t];ring
         _ ≤ _ := (by simpa only [mul_div_assoc] using L')
  · calc _ ≤ (3*t^2/2)*((∫ x,b x^2 ∂weylMeasure 2)/partition 2) := by simpa only [mul_div_assoc] using U'
         _ = _ := by rw [J2];dsimp [t];ring

def gaugeAction (g : ℝ) := 8*π^2/g^2
def dAction (gs : ℝ) := 2*π/gs
def gaugeY (g : ℝ) := 4*π^2/g^2
def bulk (gs χ : ℝ) : ℂ := Complex.exp (-(dAction gs:ℂ)+Complex.I*(2*π*χ:ℝ))
def gauge (g θ : ℝ) : ℂ := Complex.exp (-(gaugeAction g:ℂ)+Complex.I*θ)

theorem classical_match {g : ℝ} (hg : 0<g) (θ : ℝ) :
    dAction (g^2/(4*π))=2*gaugeY g ∧ bulk (g^2/(4*π)) (θ/(2*π))=gauge g θ := by
  have E : dAction (g^2/(4*π))=gaugeAction g := by unfold dAction gaugeAction;field_simp [hg.ne',Real.pi_ne_zero];ring
  refine ⟨by rw [E];unfold gaugeAction gaugeY;ring,?_⟩
  unfold gauge bulk;rw [E,show 2*π*(θ/(2*π))=θ by field_simp [Real.pi_ne_zero]]

theorem cp_conjugate (g θ : ℝ) : star (gauge g θ)=gauge g (-θ) := by
  unfold gauge;change (starRingEnd ℂ) _=_;rw [←Complex.exp_conj];congr 1
  simp <;>ring

theorem chiral_re (g θ : ℝ) : (gauge g θ).re=exp (-2*gaugeY g)*cos θ := by
  unfold gauge;rw [Complex.exp_re];simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,one_mul,sub_zero,add_zero,Complex.add_im,Complex.neg_im,Complex.mul_im,neg_zero,zero_add];unfold gaugeAction gaugeY;ring_nf
#print axioms weak_band
#print axioms classical_match
end AdS5CFT4.Localization.InstantonDictionary
