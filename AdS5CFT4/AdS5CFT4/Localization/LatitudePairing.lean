import AdS5CFT4.Localization.LatitudeResolvent
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
/-! # Common boson/fermion regulator before integration
Separate unpaired sums of integrals diverge. The paired spectral densities
are absolutely summable in L¹: three monotone mass shifts dominate them
by an explicit integrable telescoping majorant. -/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.LatitudePairing
open LatitudeResolvent
def gap (c : ℝ) (n : ℕ) := 1/((n:ℝ)+c+1)-1/((n:ℝ)+c+2)
theorem telescope {c : ℝ} (h : 0<c) : HasSum (gap c) (1/(c+1)) := by
  let f:=fun n : ℕ ↦ 1/((n:ℝ)+c+1)
  have E (n : ℕ) : gap c n=f n-f (n+1) := by dsimp [f,gap];push_cast;ring
  rw [funext E]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦?_) _).mpr
  · simp only [Finset.sum_range_sub']
    have l : Tendsto f atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop (R:=ℝ))))
    simpa [f] using (l.const_sub (f 0))
  · unfold f;push_cast
    apply sub_nonneg.mpr;apply one_div_le_one_div_of_le (by positivity);linarith

def G (r s : ℝ) (n : ℕ) := K ((n:ℝ)+r) s
def F (c : ℝ) (n : ℕ) (p : ℝ) := 4*G (1/2) (c+1/2) n p-G 1 (c+1) n p-3*G 1 c n p
private theorem gi {r s : ℝ} (h : 0<r) (t : 0<s) (n : ℕ) : IntegrableOn (G r s n) (Ioi 0) :=
  k_int (by positivity) t
private theorem gv {r s : ℝ} (h : 0<r) (t : 0<s) (n : ℕ) : (∫ p in Ioi 0,G r s n p)=1/((n:ℝ)+r+s) :=
  k_val (by positivity) t
private theorem monoG {r s u v : ℝ} (hr : 0<r) (hs : 0<s) (ru : r≤u) (sv : s≤v) (n : ℕ) (p : ℝ) :
    G u v n p ≤ G r s n p := by
  have a : 0<(n:ℝ)+r := by positivity
  have b : (n:ℝ)+r≤(n:ℝ)+u := by linarith
  have D {j k : ℝ} (j0 : 0<j) (jk : j≤k) : den k p≤den j p :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_le_sq' (by linarith : -k≤j) jk])
  unfold G K
  exact mul_le_mul (mul_le_mul_of_nonneg_left (D a b) (by positivity)) (D hs sv)
    (by unfold den;positivity) (by unfold den;positivity)
theorem fi {c : ℝ} (hc : 0<c) (n : ℕ) : IntegrableOn (F c n) (Ioi 0) :=
  (((gi (by norm_num : 0<(1/2:ℝ)) (by positivity : 0<c+1/2) n).const_mul 4).sub
    (gi zero_lt_one (by positivity) n)).sub ((gi zero_lt_one hc n).const_mul 3)
theorem fv {c : ℝ} (hc : 0<c) (n : ℕ) : (∫ p in Ioi 0,F c n p)=gap c n := by
  unfold F
  have a:=gi (by norm_num : 0<(1/2:ℝ)) (by positivity : 0<c+1/2) n
  have b:=gi zero_lt_one (by positivity : 0<c+1) n
  have d:=gi zero_lt_one hc n
  rw [integral_sub (f:=fun p ↦ 4*G (1/2) (c+1/2) n p-G 1 (c+1) n p) ((a.const_mul 4).sub b) (d.const_mul 3),integral_sub (a.const_mul 4) b,
    integral_const_mul,integral_const_mul,gv (by norm_num) (by positivity),gv zero_lt_one (by positivity),gv zero_lt_one hc]
  unfold gap;ring_nf
theorem bound {c : ℝ} (hc : 0<c) (n : ℕ) :
    (∫ p in Ioi (0:ℝ),‖F c n p‖)≤8*gap c n := by
  let A:=G (1/2) (c+1/2) n;let B:=G 1 (c+1/2) n;let C:=G 1 (c+1) n;let D:=G 1 c n
  let V:=fun p ↦4*(A p-B p)+(B p-C p)+3*(D p-B p)
  have ai : IntegrableOn A (Ioi 0) := gi (by norm_num) (by positivity) _
  have bi : IntegrableOn B (Ioi 0) := gi zero_lt_one (by positivity) _
  have ci : IntegrableOn C (Ioi 0) := gi zero_lt_one (by positivity) _
  have di : IntegrableOn D (Ioi 0) := gi zero_lt_one hc _
  have iv : IntegrableOn V (Ioi 0) := (((ai.sub bi).const_mul 4).add (bi.sub ci)).add ((di.sub bi).const_mul 3)
  apply (integral_mono (fi hc n).norm iv (fun p ↦?_)).trans
  · unfold V
    rw [integral_add (f:=fun p ↦4*(A p-B p)+(B p-C p)) (g:=fun p ↦3*(D p-B p)) (((ai.sub bi).const_mul 4).add (bi.sub ci)) ((di.sub bi).const_mul 3),
      integral_add (f:=fun p ↦4*(A p-B p)) (g:=fun p ↦B p-C p) ((ai.sub bi).const_mul 4) (bi.sub ci),integral_const_mul,integral_const_mul,
      integral_sub ai bi,integral_sub bi ci,integral_sub di bi]
    unfold A B C D gap
    rw [gv (by norm_num) (by positivity),gv zero_lt_one (by positivity),gv zero_lt_one (by positivity),gv zero_lt_one hc]
    have a : 0<(n:ℝ)+c+1 := by positivity
    have g : 1/((n:ℝ)+c+1+1/2) ≤1/((n:ℝ)+c+1) := one_div_le_one_div_of_le a (by linarith)
    have h : 1/((n:ℝ)+c+2) ≤1/((n:ℝ)+c+1+1/2) := one_div_le_one_div_of_le (by positivity) (by linarith)
    ring_nf at g h ⊢;linarith
  · have h1 : B p≤A p := monoG (by norm_num) (by positivity) (by norm_num) le_rfl n p
    have h2 : C p≤B p := monoG zero_lt_one (by positivity) le_rfl (by linarith) n p
    have h3 : B p≤D p := monoG zero_lt_one hc le_rfl (by linarith) n p
    change ‖4*A p-C p-3*D p‖≤4*(A p-B p)+(B p-C p)+3*(D p-B p)
    rw [Real.norm_eq_abs,abs_le];constructor <;>linarith
theorem integrated {c : ℝ} (h : 0<c) : (∫ p in Ioi (0:ℝ),∑' n,F c n p)=1/(c+1) := by
  have S:=hasSum_integral_of_summable_integral_norm (fi h)
    (Summable.of_nonneg_of_le (fun n ↦integral_nonneg fun p ↦norm_nonneg _) (bound h) ((telescope h).mul_left 8).summable)
  simp only [fv h] at S
  exact S.unique (telescope h)
#print axioms integrated
end AdS5CFT4.Localization.LatitudePairing

