import AdS5CFT4.Localization.IIBR4Constant
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! # Support of the first axion Fourier projector on the IIB lattice
The character integral kills every row c≠±1 (including the horizontal
constant row). This does not throw away terms by formal asymptotics. -/
open Real Set MeasureTheory Filter Function
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.IIBR4Projector
open IIBR4Lattice IIBR4Constant

def char₁ (x : ℝ) := Complex.exp ((2*π*x:ℝ)*Complex.I)
@[fun_prop] theorem cchar : Continuous char₁ := by unfold char₁;fun_prop
@[simp] theorem ch_norm (t : ℝ) : ‖char₁ t‖=1 := by unfold char₁;rw [Complex.norm_exp_mul_I];simp
@[simp] theorem ch_re (t : ℝ) : (char₁ t).re=cos (2*π*t) := by unfold char₁;rw [Complex.exp_re];simp

theorem char_add (x z : ℝ) : char₁ (x+z)=char₁ x*char₁ z := by unfold char₁;rw [←Complex.exp_add];push_cast;congr 1;ring

theorem char_int (x : ℝ) : char₁ x=1 ↔ ∃ n : ℤ,(n:ℝ)=x := by
  rw [char₁,Complex.exp_eq_one_iff];constructor
  · rintro ⟨n,hn⟩;refine ⟨n,?_⟩;have H := congrArg Complex.im hn
    simp [Complex.mul_im,Complex.mul_re] at H;apply (mul_left_cancel₀ (show 2*π≠0 by positivity));linear_combination -H
  · rintro ⟨n,rfl⟩;refine ⟨n,?_⟩;push_cast;ring

theorem char_period : Periodic char₁ 1 := by intro t;rw [char_add,(char_int 1).2 ⟨1,by norm_num⟩,mul_one]

/-- Orthogonality uses translation of an actual period integral. -/
theorem vanishes {f : ℝ→ℝ} {δ : ℝ} (h : Periodic f 1) (d : Periodic f δ) (n : char₁ δ≠1) :
    (∫ x in (0:ℝ)..1,char₁ x*(f x:ℂ))=0 := by
  let g (t : ℝ) := char₁ t*(f t:ℂ)
  have gp : Periodic g 1 := fun x ↦by unfold g;rw [char_period x,h x]
  have S (x : ℝ) : g (x+δ)=char₁ δ*g x := by unfold g;rw [char_add,d x];ring
  have R := intervalIntegral.integral_comp_add_right (a:=0) (b:=1) g δ
  simp_rw [S] at R;rw [intervalIntegral.integral_const_mul,zero_add,add_comm (1:ℝ) δ,gp.intervalIntegral_add_eq δ 0,zero_add] at R
  change (∫x in (0:ℝ)..1,g x)=0
  exact (mul_eq_zero.mp (show (char₁ δ-1)*(∫x in (0:ℝ)..1,g x)=0 by rw [sub_mul,R,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr n)

theorem line_period (y : ℝ) (c : ℤ) : Periodic (line y c) 1 := by
  intro x;unfold line;rw [mul_add,mul_one];congr 1;simpa using (period ((c:ℝ)*y)).int_mul c ((c:ℝ)*x)
theorem line_short (y : ℝ) {c : ℤ} (hc : c≠0) : Periodic (line y c) (1/(c:ℝ)) := by
  have C : (c:ℝ)≠0 := by exact_mod_cast hc
  intro x;unfold line;rw [mul_add,mul_one_div_cancel C,period _]

theorem kill (y : ℝ) {c : ℤ} (h1 : c≠1) (hn : c≠ -1) :
    (∫x in (0:ℝ)..1,char₁ x*(line y c x:ℂ))=0 := by
  by_cases hc : c=0
  · subst c;apply vanishes (line_period y 0) (δ:=1/2)
    · intro x;rw [c0,c0]
    · intro H;obtain ⟨n,h⟩ := (char_int _).1 H
      have J : (2:ℤ)*n=1 := by exact_mod_cast (show (2:ℝ)*n=1 by linarith)
      omega
  · apply vanishes (line_period y c) (line_short y hc)
    intro H;obtain ⟨n,H⟩ := (char_int _).1 H
    have C : (c:ℝ)≠0 := by exact_mod_cast hc
    have J : c*n=1 := by exact_mod_cast (show (c:ℝ)*n=1 by rw [H,mul_one_div_cancel C])
    exact (Int.eq_one_or_neg_one_of_mul_eq_one J).elim h1 hn

theorem line_i {y : ℝ} (hy : 0<y) (c : ℤ) : Integrable (line y c) unit := by
  by_cases hc : c=0
  · subst c;rw [show line y 0=fun _ ↦ y*sqrt y*(2*zeta 3) from funext (c0 y)];exact integrable_const _
  · have C : (c:ℝ)≠0 := by exact_mod_cast hc
    have I := line_int hy hc;rw [intervalIntegral.integral_of_le zero_le_one] at I
    by_contra H;rw [integral_undef H] at I;exact (div_ne_zero (by norm_num) (mul_ne_zero (sqrt_pos.2 hy).ne' (pow_ne_zero 2 C))) I.symm

theorem line_nn {y : ℝ} (hy : 0<y) (c : ℤ) (x : ℝ) : 0≤line y c x :=
  mul_nonneg (by positivity) (tsum_nonneg (fun _ ↦wpos _ _))

theorem coskill {y : ℝ} (hy : 0<y) {c : ℤ} (h1 : c≠1) (hn : c≠ -1) :
    (∫x,cos (2*π*x)*line y c x ∂unit)=0 := by
  have I := line_i hy c
  have J : Integrable (fun x ↦char₁ x*(line y c x:ℂ)) unit := by
    apply I.mono' (cchar.measurable.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable I.aestronglyMeasurable))
    exact Eventually.of_forall (fun x ↦ by change ‖char₁ x*(line y c x:ℂ)‖≤_;rw [norm_mul,ch_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (line_nn hy c x)])
  have H := kill y h1 hn;rw [intervalIntegral.integral_of_le zero_le_one] at H
  have V := integral_re J;rw [H] at V
  simpa only [RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,ch_re,Complex.zero_re] using V

theorem row_pm (y x : ℝ) : line y (-1) x=line y 1 x := by
  unfold line periodize;simp only [Int.cast_neg,Int.cast_one,neg_one_mul,one_mul];simp_rw [wsign];congr 1
  nth_rw 1 [←tsum_comp_neg];apply tsum_congr;intro d;unfold weight;push_cast;rw [←neg_add,neg_sq]
#print axioms coskill
end AdS5CFT4.Localization.IIBR4Projector
