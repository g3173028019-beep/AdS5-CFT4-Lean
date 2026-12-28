import AdS5CFT4.SUSY.IntegratedMellinKernel
import AdS5CFT4.SUSY.InverseVerticalDecay

/-! # Domain of actual tree and contact inverse transforms
On the common 2222 contour no excursion towards a Gamma or exchange pole
is required. Every finite shifted contact and the rational supergravity
amplitude have genuine joint L¹ inverse-transform measures. -/
open Real MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.StrongIntegrated
open BetaContour

def domain (M:Amp):=Continuous (input M) ∧ Integrable (input M) (volume.prod volume)
def ylast (z:ℝ×ℝ):= -(z.2+z.1)
def invGamma (z:ℝ×ℝ):=(G z.2*G z.1*G (ylast z))^2
theorem last_cont : Continuous ylast := by unfold ylast;fun_prop
theorem P_cont : Continuous P := by unfold P freq;fun_prop
theorem invGamma_cont : Continuous invGamma :=
  (((G_cont.comp continuous_snd).mul (G_cont.comp continuous_fst)).mul (G_cont.comp last_cont)).pow 2

theorem rise_cont (n:ℕ):Continuous (fun p:ℂ↦rise p n):=by
  induction n with
  | zero=>exact continuous_const
  | succ n h=>exact h.mul (continuous_id.add continuous_const)

theorem mark_input_cont (i j k:ℕ):Continuous (input (marked i j k)):=
  invGamma_cont.mul (((((rise_cont i).comp P_cont).comp continuous_snd).mul (((rise_cont j).comp P_cont).comp continuous_fst)).mul (((rise_cont k).comp P_cont).comp last_cont))

theorem split_mark (i j k:ℕ)(z:ℝ×ℝ):
    ‖input (marked i j k) z‖=(‖G z.2‖^2*‖rise (P z.2) i‖)*(‖G z.1‖^2*‖rise (P z.1) j‖)*
      (‖G (ylast z)‖^2*‖rise (P (ylast z)) k‖):=by unfold input marked G ylast;simp only [norm_mul,norm_pow];ring

theorem mark_domain (i j k:ℕ):domain (marked i j k):=by
  have C:=mark_input_cont i j k
  refine ⟨C,?_⟩
  apply (six_int (a:=b₀) (b:=b₀+i) (c:=b₀) (d:=b₀+j) (e:=b₀) (f:=b₀+k) (by norm_num) (by positivity) (by norm_num) (by positivity) (by norm_num) (by positivity)).norm.mono' C.aestronglyMeasurable
  filter_upwards with z;rw [split_mark];unfold coupled;simp only [norm_mul]
  apply mul_le_mul (mul_le_mul (shift_bound _ _) (shift_bound _ _) (by positivity) (norm_nonneg _)) (shift_bound _ _) (by positivity) (by positivity)

theorem zero_domain:domain (fun _ _ _↦0):=by
  have E:input (fun _ _ _↦0)=0:=by funext z;simp [input]
  exact ⟨E ▸ continuous_const,E ▸ integrable_zero _ _ _⟩

theorem linear_domain {A B:Amp}(h:domain A)(j:domain B)(c:ℂ):
    domain (fun p q r↦c*A p q r+B p q r):=by
  have E:input (fun p q r↦c*A p q r+B p q r)=(fun z↦c*input A z+input B z):=by funext z;unfold input;ring
  unfold domain;rw [E];exact ⟨(continuous_const.mul h.1).add j.1,(h.2.const_mul c).add j.2⟩

theorem poly_domain (l:List Mark):domain (evaluate l):=by
  induction l with
  | nil=>exact zero_domain
  | cons m ms h=>exact linear_domain (mark_domain ..) h m.coeff

theorem pole_nz (x:ℝ):2*P x-2≠0:=by
  apply norm_pos_iff.mp
  exact lt_of_lt_of_le (by norm_num) (pole_distance x)

def exchange (t:ℝ):ℂ:=(2*P t-2)⁻¹
def exch3 (z:ℝ×ℝ):=exchange z.2*exchange z.1*exchange (ylast z)

theorem exchange_cont : Continuous exchange := by
  have A:Continuous (fun t:ℝ↦(2:ℂ)*P t-2):=(continuous_const.mul P_cont).sub continuous_const
  exact A.inv₀ pole_nz

theorem sg_factor (z:ℝ×ℝ):input sg z=invGamma z*exch3 z:=by
  change invGamma z*(1/((2*P z.2-2)*(2*P z.1-2)*(2*P (ylast z)-2)))=_
  unfold exch3 exchange;rw [one_div,mul_inv_rev,mul_inv_rev];ring

theorem exch3_bound (z:ℝ×ℝ):‖exch3 z‖ ≤ (3/2:ℝ)*(3/2)*(3/2):=by
  have X:‖exchange z.2‖≤3/2:=pole_recip z.2
  have Y:‖exchange z.1‖≤3/2:=pole_recip z.1
  have Z:‖exchange (ylast z)‖≤3/2:=pole_recip (ylast z)
  unfold exch3;rw [norm_mul,norm_mul]
  exact mul_le_mul (mul_le_mul X Y (norm_nonneg _) (by norm_num)) Z (norm_nonneg _) (by norm_num)

theorem sg_domain:domain sg:=by
  have cc:Continuous exch3:=((exchange_cont.comp continuous_snd).mul (exchange_cont.comp continuous_fst)).mul (exchange_cont.comp last_cont)
  have ii:Integrable invGamma (volume.prod volume):=by
    have eq:input (marked 0 0 0)=invGamma:=by funext z;change invGamma z*(1*1*1)=_;ring
    exact eq ▸ (mark_domain 0 0 0).2
  have co:=invGamma_cont.mul cc
  unfold domain;rw [show input sg=(fun z↦invGamma z*exch3 z) from funext sg_factor]
  refine ⟨co,?_⟩
  apply (ii.norm.mul_const ((3/2:ℝ)*(3/2)*(3/2))).mono' co.aestronglyMeasurable
  filter_upwards with z
  change ‖invGamma z*exch3 z‖≤‖invGamma z‖*((3/2)*(3/2)*(3/2))
  rw [norm_mul];exact mul_le_mul_of_nonneg_left (exch3_bound z) (norm_nonneg _)

#print axioms mark_domain
#print axioms sg_domain
end AdS5CFT4.SUSY.StrongIntegrated
