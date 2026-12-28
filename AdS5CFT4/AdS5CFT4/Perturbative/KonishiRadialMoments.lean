import AdS5CFT4.Perturbative.KonishiRealPeriods

/-! # Four massive rational momentum moments

A bounded primitive vanishing at both ends generates all additional
central moments from the Cauchy period. Only orders 1 through 4 are
needed by the physical four-loop mirror expression. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Konishi
open Real Filter MeasureTheory
open scoped Topology
set_option linter.unusedSimpArgs false

def moment (h : ℝ) (n : ℕ) (q : ℝ) :=1/(q^2+h^2)^n
def ibp (h : ℝ) (n : ℕ) (q : ℝ) :=q/(q^2+h^2)^n

theorem ibp_limits (h : ℝ) (k : ℕ) :
    Tendsto (ibp h (k+1)) atTop (𝓝 0) ∧ Tendsto (ibp h (k+1)) atBot (𝓝 0):=by
  have U : Tendsto (ibp h (k+1)) atTop (𝓝 0):=by
    apply Filter.Tendsto.squeeze' (g:=fun _ : ℝ=>0) (h:=fun x : ℝ=>x⁻¹) tendsto_const_nhds tendsto_inv_atTop_zero
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x X;unfold ibp;positivity
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x X
      have P : 0<x:=by linarith
      have D : 1≤x^2+h^2:=by nlinarith [sq_nonneg h]
      unfold ibp;rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) P,pow_succ,one_mul]
      nlinarith [mul_nonneg (sub_nonneg.2 (show (1:ℝ)≤(x^2+h^2)^k from one_le_pow₀ D)) (show 0≤x^2+h^2 by positivity),sq_nonneg h]
  refine ⟨U,?_⟩
  change Tendsto (fun q : ℝ=>q/(q^2+h^2)^(k+1)) atBot (𝓝 0)
  simpa only [Function.comp_def,ibp,neg_sq,neg_div,Pi.neg_apply,neg_neg,neg_zero] using U.neg.comp (tendsto_neg_atBot_atTop (G:=ℝ))

theorem step_period {h : ℝ} (H : 0<h) {k : ℕ} (K : 1≤k) (L : k≤3) {v : ℝ} (F : Period (moment h k) v) :
    Period (moment h (k+1)) (((2*(k:ℝ)-1)*v)/(2*k*h^2)):=by
  let d:=fun q=>2*(k:ℝ)*h^2*moment h (k+1) q-(2*(k:ℝ)-1)*moment h k q
  have D : ∀q,HasDerivAt (ibp h k) (d q) q:=by
    intro q
    have U : 0<q^2+h^2:=by positivity
    apply ((hasDerivAt_id q).div ((((hasDerivAt_id q).pow 2).add_const (h^2)).pow k) (pow_ne_zero _ U.ne')).congr_deriv
    dsimp only [d,moment,Pi.pow_apply,id_eq]
    interval_cases k <;>norm_num <;>field_simp [U.ne'] <;>ring
  have T : Tendsto (ibp h k) atTop (𝓝 0) ∧ Tendsto (ibp h k) atBot (𝓝 0):=by
    obtain ⟨j,E⟩:=Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega);subst k;exact ibp_limits h j
  have B:=byPrimitive (f:=d) (by dsimp [d,moment];fun_prop (disch:=intro t;positivity)) D T.2 T.1
  have K0 : 0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have Z : 2*(k:ℝ)*h^2≠0:=by positivity
  apply ((B.add (F.scale (2*(k:ℝ)-1))).scale (2*(k:ℝ)*h^2)⁻¹).congr
  · intro q;dsimp [d];field_simp [Z];ring
  · simp;ring

theorem actual_moments {h : ℝ} (H : 0<h) :
    Period (moment h 1) (1/(2*h)) ∧ Period (moment h 2) (1/(4*h^3)) ∧
    Period (moment h 3) (3/(16*h^5)) ∧ Period (moment h 4) (5/(32*h^7)):=by
  have A : Period (moment h 1) (1/(2*h)):=(shifted H 0).congr (fun q=>by simp [moment,lor]) rfl
  have B : Period (moment h 2) (1/(4*h^3)):=(step_period H (k:=1) (by norm_num) (by norm_num) A).congr (fun _=>rfl) (by norm_num;ring)
  have C : Period (moment h 3) (3/(16*h^5)):=(step_period H (k:=2) (by norm_num) (by norm_num) B).congr (fun _=>rfl) (by norm_num;ring)
  have E : Period (moment h 4) (5/(32*h^7)):=(step_period H (k:=3) (by norm_num) (by norm_num) C).congr (fun _=>rfl) (by norm_num;ring)
  exact ⟨A,B,C,E⟩

end AdS5CFT4.Perturbative.Konishi
#print axioms AdS5CFT4.Perturbative.Konishi.actual_moments
