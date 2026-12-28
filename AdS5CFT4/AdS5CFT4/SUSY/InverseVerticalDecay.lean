import AdS5CFT4.SUSY.StrongContactMoments
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! # Absolute inverse-Mellin bounds for the tree and contact amplitudes
The inverse transform contains *squares*, not absolute squares, of
three Gamma factors. Reflection of each vertical leg gives its true 
absolute square. Shifts then absorb arbitrarily many contact derivatives. -/
open Real MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.SUSY.StrongIntegrated
open BetaContour

def G (x:ℝ):=Complex.Gamma (2-P x)

theorem low (x:ℝ):2-P x=(b₀:ℝ)-freq x:=by unfold P;push_cast;ring
theorem G_cont : Continuous G := by
  apply continuous_iff_continuousAt.mpr;intro x
  have C : ContinuousAt (fun y:ℝ↦2-P y) x := by unfold P freq;fun_prop
  apply ContinuousAt.comp (f:=fun y:ℝ↦2-P y) (Complex.continuousAt_Gamma (2-P x) ?_) C
  · intro n H;have h:0<(2-P x).re:=by rw [Complex.sub_re,re_p];norm_num
    rw [H] at h;simp at h;exact (not_lt_of_ge (Nat.cast_nonneg (α:=ℝ) n)) h

theorem reflected (t:ℝ):conj (2-P t)=(b₀:ℝ)+freq t:=by
  rw [low,map_sub,Complex.conj_ofReal,show conj (freq t)= -freq t by unfold freq;rw [map_mul,Complex.conj_ofReal,Complex.conj_I];ring];ring

theorem sym_gamma (t:ℝ):‖Complex.Gamma ((b₀:ℝ)+freq t)‖=‖G t‖:=by
  rw [←reflected,Complex.Gamma_conj,Complex.norm_conj];rfl

theorem rise_dom (x:ℝ)(n:ℕ):‖rise (P x) n‖≤‖rise (2-P x) n‖:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    simp only [rise,norm_mul]
    apply mul_le_mul ih _ (norm_nonneg _) (norm_nonneg _)
    have A:P x+n=((p₀+n:ℝ):ℂ)+freq x:=by unfold P;push_cast;ring
    have B:2-P x+n=((b₀+n:ℝ):ℂ)-freq x:=by rw [low];push_cast;ring
    rw [A,B]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [square_plus,square_minus]
    have n0 := Nat.cast_nonneg (α:=ℝ) n
    dsimp [p₀,b₀];nlinarith only [n0]

theorem shift_bound (x:ℝ)(n:ℕ):‖G x‖^2*‖rise (P x) n‖ ≤ ‖pair b₀ (b₀+n) x‖:=by
  have E:((b₀+n:ℝ):ℂ)-freq x=(2-P x)+n:=by rw [low];push_cast;ring
  have L:0<(2-P x).re:=by rw [Complex.sub_re,re_p];norm_num
  unfold pair;rw [norm_mul,sym_gamma,E,recurrent L,norm_mul]
  change _≤‖G x‖*(‖G x‖*‖rise (2-P x) n‖)
  rw [←mul_assoc,←sq];exact mul_le_mul_of_nonneg_left (rise_dom x n) (sq_nonneg _)

theorem pole_distance (x:ℝ):2/3≤‖2*P x-2‖:=by
  have E: (2*P x-2).re= -(2/3:ℝ):=by unfold P;simp [Complex.mul_re,freq];ring
  have H:=Complex.abs_re_le_norm (2*P x-2);rw [E,abs_neg,abs_of_pos (by norm_num)] at H;exact H

theorem pole_recip (x:ℝ):‖(2*P x-2)⁻¹‖≤3/2:=by
  rw [norm_inv]
  have D:=pole_distance x
  have p:0<‖2*P x-2‖:=lt_of_lt_of_le (by norm_num) D
  exact (inv_le_comm₀ p (by norm_num)).mpr (by norm_num;linarith)

#print axioms shift_bound
#print axioms pole_recip
end AdS5CFT4.SUSY.StrongIntegrated
