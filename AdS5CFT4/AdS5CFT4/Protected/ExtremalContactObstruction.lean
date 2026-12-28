import AdS5CFT4.Protected.ContactAllPositions
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # The extremal integral really diverges, not just a missing Gamma formula
For integer dimensions c=a+b the bulk cone |v−w|<z, 0<z<1 at the extremal
insertion gives an explicit lower bound C/z on the spatially integrated bare
vertex. Hence its naive positive, unit-coupling contact density is not L¹.
This says nothing against the protected extremal correlator: IIB cubic
couplings, operator mixing and regulated boundary terms are independent inputs. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact
open MeasureTheory Set Real Filter Metric
open scoped Topology

def bare (a b c : ℕ) (x y w : E 4) (Z : Point 4) :=
  ((Z.1/(dist Z.2 x^2+Z.1^2))^a*(Z.1/(dist Z.2 y^2+Z.1^2))^b*
    (Z.1/(dist Z.2 w^2+Z.1^2))^c)/Z.1^5
def cap (w x : E 4) := (1+dist w x)^2+1
def boundFactor (a b : ℕ) (x y w : E 4) :=
  1/((cap w x)^a*(cap w y)^b*2^(a+b))

theorem bound_pos (a b : ℕ) (x y w : E 4) : 0<boundFactor a b x y w := by
  unfold boundFactor cap;positivity

private lemma den_le {x v w : E 4} {z : ℝ} (hz : 0<z) (h1 : z<1) (hv : v∈ball w z) :
    dist v x^2+z^2 ≤ cap w x := by
  have h : dist v x≤1+dist w x := by linarith [dist_triangle v w x,mem_ball.mp hv]
  exact add_le_add (pow_le_pow_left₀ dist_nonneg h 2) (by nlinarith)

theorem cone_point (a b : ℕ) (x y w : E 4) {z : ℝ} (hz : 0<z) (h1 : z<1)
    {v : E 4} (hv : v∈ball w z) : boundFactor a b x y w/z^5 ≤ bare a b (a+b) x y w (z,v) := by
  have A : 0<cap w x := by unfold cap;positivity
  have B : 0<cap w y := by unfold cap;positivity
  have E (u : E 4) : 0<dist v u^2+z^2 := by positivity
  have bw : dist v w^2+z^2≤2*z^2 := by linarith [pow_le_pow_left₀ dist_nonneg (mem_ball.mp hv).le 2]
  have lx : z/cap w x ≤ z/(dist v x^2+z^2) := div_le_div_of_nonneg_left hz.le (E x) (den_le hz h1 hv)
  have ly : z/cap w y ≤ z/(dist v y^2+z^2) := div_le_div_of_nonneg_left hz.le (E y) (den_le hz h1 hv)
  have lw : 1/(2*z) ≤ z/(dist v w^2+z^2) := by
    rw [div_le_div_iff₀ (by positivity) (E w)];linarith
  have hC : (z/cap w x)^a*(z/cap w y)^b*(1/(2*z))^(a+b) = boundFactor a b x y w := by
    unfold boundFactor;simp only [div_pow,mul_pow,one_pow,pow_add];field_simp [hz.ne',A.ne',B.ne'] <;> ring
  rw [←hC,bare]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hz.le 5)
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) lx a) (pow_le_pow_left₀ (by positivity) ly b)
    (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity) lw (a+b)) (by positivity) (by positivity)

theorem ball4_real (u : E 4) {z : ℝ} (hz : 0<z) : volume.real (ball u z)=π^2/2*z^4 := by
  have hd : Module.finrank ℝ (E 4)=2*2 := by simp [E]
  rw [Measure.real,InnerProductSpace.volume_ball_of_dim_even hd,hd,ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hz.le,ENNReal.toReal_ofReal (by positivity)]
  norm_num [Nat.factorial];ring

private lemma spatial_lower (a b : ℕ) (x y w : E 4) {z : ℝ} (hz : 0<z) (h1 : z<1)
    (hi : Integrable (fun v=>bare a b (a+b) x y w (z,v))) :
    (π^2/2*boundFactor a b x y w)/z ≤ ∫ v,‖bare a b (a+b) x y w (z,v)‖ := by
  have h : ∫ v in ball w z, boundFactor a b x y w/z^5 ≤ ∫ v in ball w z,‖bare a b (a+b) x y w (z,v)‖ := by
    apply setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne)) hi.norm.integrableOn measurableSet_ball
    intro v hv
    exact (cone_point a b x y w hz h1 hv).trans (le_abs_self _)
  rw [setIntegral_const,ball4_real w hz,smul_eq_mul] at h
  have e : π^2/2*z^4*(boundFactor a b x y w/z^5)=(π^2/2*boundFactor a b x y w)/z := by field_simp <;> ring
  rw [←e]
  exact h.trans (setIntegral_le_integral hi.norm (Eventually.of_forall fun _=>norm_nonneg _))

theorem extremal_not_integrable (a b : ℕ) (x y w : E 4) :
    ¬Integrable (bare a b (a+b) x y w) (halfSpace 4) := by
  intro H
  let C:=π^2/2*boundFactor a b x y w
  have hC : 0<C := mul_pos (by positivity) (bound_pos ..)
  let f:= fun z:ℝ=>∫ v,‖bare a b (a+b) x y w (z,v)‖
  have sub : Ioo (0:ℝ) 1 ⊆ Ioi 0 := fun _ h=>h.1
  have hi : IntegrableOn f (Ioo 0 1) := IntegrableOn.mono_set H.integral_norm_prod_left sub
  have hv := ae_restrict_of_ae_restrict_of_subset sub H.prod_right_ae
  have J : IntegrableOn (fun z : ℝ=>z^(-1:ℝ)) (Ioo 0 1) := by
    apply (hi.const_mul C⁻¹).mono' (by fun_prop)
    filter_upwards [hv,ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with z hzi hz
    have L : C/z≤f z := spatial_lower a b x y w hz.1 hz.2 hzi
    rw [rpow_neg_one,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz.1)]
    change z⁻¹≤ C⁻¹*f z
    rw [inv_mul_eq_div,le_div_iff₀ hC];simpa [div_eq_mul_inv,mul_comm] using L
  exact lt_irrefl (-1:ℝ) ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp J)

end AdS5CFT4.Protected.Witten.Contact
#print axioms AdS5CFT4.Protected.Witten.Contact.extremal_not_integrable
