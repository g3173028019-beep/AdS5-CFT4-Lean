import AdS5CFT4.Localization.BPSTBerezin
import AdS5CFT4.Localization.BPSTDictionary
/-! # Separated sixteen-instanton-insertion shape: uniform bounds on actual integrals
At most one insertion can be closer than half the geometric separation.
No lower cutoff of the physical size or restriction of the center is imposed. -/
open Real MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.BPSTContactBounds
open AdS5CFT4.Protected.Witten BPSTDictionary
abbrev J:=BPSTBerezin.Fam
def k (z:ℝ) (x a:E4) := z^4/(dist x a^2+z^2)^4
def product (x:J→E4) (z:ℝ) (a:E4) := ∏i,k z (x i) a
def sliced (x:J→E4) (z:ℝ) := ∫a:E4,product x z a
def separated (x:J→E4) (δ:ℝ) := ∀i j,i≠j→2*δ≤dist (x i) (x j)
theorem mass {z:ℝ} (h:0<z) (x:E4) : (∫a:E4,k z x a)=π^2/6 := by
  have P (a:E4) : k z x a=(π^2/6)*density z x a := by rw [profile h];unfold k;field_simp [pi_ne_zero] <;>ring
  simp_rw [P];rw [integral_const_mul,unit_charge h,mul_one]
theorem kL {z:ℝ} (h:0<z) (x:E4) : Integrable (k z x) := by
  by_contra E;have T:=mass h x;rw [integral_undef E] at T;nlinarith [sq_pos_of_pos Real.pi_pos]
theorem pos {z:ℝ} (h:0<z) (x a:E4) : 0<k z x a:=by unfold k;positivity
theorem height {z:ℝ} (h:0<z) (x a:E4) : k z x a≤1/z^4 := by
  have D : 0<dist x a^2+z^2:=by positivity
  unfold k;rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc z^4*z^4=(z^2)^4 := by ring
       _≤_ := pow_le_pow_left₀ (sq_nonneg _) (by nlinarith only [sq_nonneg (dist x a)]) _
theorem outside {z δ:ℝ} (d:0<δ) {x a:E4} (far:δ≤dist x a) : k z x a≤z^4/δ^8 := by
  have D : 0<dist x a^2+z^2:=by nlinarith only [sq_pos_of_pos (lt_of_lt_of_le d far),sq_nonneg z]
  unfold k;apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  calc δ^8=(δ^2)^4 :=by ring
       _≤_ := pow_le_pow_left₀ (sq_nonneg _) (by nlinarith only [sq_le_sq' (by linarith [dist_nonneg (x:=x) (y:=a)]) far,sq_nonneg z]) _
private theorem bound_away {z:ℝ} (h:0<z) (x:J→E4) (a:E4) (j:J) (b:ℝ) (H:∀i,i≠j→k z (x i) a≤b) :
    product x z a≤b^15*k z (x j) a := by
  have E := Finset.prod_le_prod₀ (s:=Finset.univ.erase j) (f:=fun i ↦k z (x i) a) (g:=fun _ ↦b)
    (fun i _=> (pos h _ _).le) (fun i hi=>H i (Finset.mem_erase.mp hi).1)
  have C : (Finset.univ.erase j).card=15 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ];decide
  unfold product;rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ j),mul_comm]
  rw [Finset.prod_const,C] at E;exact mul_le_mul_of_nonneg_right E (pos h _ _).le
theorem uv {z δ:ℝ} (h:0<z) (d:0<δ) (x:J→E4) (hs:separated x δ) (a:E4) :
    product x z a≤(z^4/δ^8)^15*(∑i,k z (x i) a) := by
  have P : ∃j:J,∀i,i≠j→δ≤dist (x i) a := by
    by_cases e:∃j,dist (x j) a<δ
    · obtain ⟨j,hj⟩:=e;refine ⟨j,fun i hi ↦?_⟩
      have T:=dist_triangle_right (x i) (x j) a;linarith [hs i j hi]
    · push_neg at e;exact ⟨(.inl 0,0),fun i _ ↦e i⟩
  obtain ⟨j,hj⟩:=P
  exact (bound_away h x a j _ (fun i hi=>outside d (hj i hi))).trans
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=fun i:J↦k z (x i) a) (fun i _↦(pos h _ _).le) (Finset.mem_univ j)) (by positivity))
theorem ir {z:ℝ} (h:0<z) (x:J→E4) (a:E4) (j:J) :
    product x z a≤(1/z^4)^15*k z (x j) a := bound_away h x a j _ (fun i _=>height h _ _)
theorem kprodL {z:ℝ} (h:0<z) (x:J→E4) : Integrable (product x z) := by
  let j:J:=(.inl 0,0)
  apply ((kL h (x j)).const_mul ((1/z^4)^15)).mono' (by apply Measurable.aestronglyMeasurable;unfold product k;fun_prop)
  filter_upwards with a;rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤product x z a from Finset.prod_nonneg (fun i _ ↦(pos h (x i) a).le))];exact ir h x a j
theorem slice_uv {z δ:ℝ} (h:0<z) (d:0<δ) (x:J→E4) (hs:separated x δ) :
    sliced x z≤(z^4/δ^8)^15*(16*(π^2/6)) := by
  have I:=integrable_finsetSum Finset.univ (fun (i:J) _=>kL h (x i))
  have B:=integral_mono (kprodL h x) (I.const_mul ((z^4/δ^8)^15)) (uv h d x hs)
  unfold sliced;convert B using 1
  rw [integral_const_mul,integral_finsetSum Finset.univ (fun (i:J) _=>kL h (x i))]
  simp_rw [mass h];simp [J,BPSTBerezin.Fam,BPSTBerezin.B] <;>ring
theorem slice_ir {z:ℝ} (h:0<z) (x:J→E4) : sliced x z≤(1/z^4)^15*(π^2/6) := by
  let j:J:=(.inl 0,0)
  have B:=integral_mono (kprodL h x) ((kL h (x j)).const_mul ((1/z^4)^15)) (fun a=>ir h x a j)
  simpa only [sliced,integral_const_mul,mass h] using B
#print axioms slice_uv
#print axioms slice_ir
end AdS5CFT4.Localization.BPSTContactBounds

