import AdS5CFT4.Localization.MassLaplacianKernel
/-! # All-degree Barnes trunc fractions with a genuine next-term bound
The Taylor series need not converge at a large eigenvalue. Its signed
remainder nevertheless has a global bound for every truncation L≥1. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.Localization.BarnesExpansion
open MassKernel MassLaplacianKernel

def c (d : ℕ) := (d:ℝ)*(d+1)*(2*d+1)/2
def val (t : ℝ) := 3*t*(1-t)/(1+t)^4
def trunc (L : ℕ) (t : ℝ) := ∑ j∈range L,(-1:ℝ)^j*c (j+1)*t^(j+1)
def rest (L : ℕ) (t : ℝ) :=
  c (L+1)+3*((L:ℝ)+2)*(2*L^2+3*L-1)/2*t+
    3*(L:ℝ)*(2*L^2+5*L+1)/2*t^2+c L*t^3

theorem cpos (n : ℕ) : 0≤c n := by unfold c;positivity
theorem recurrence (L : ℕ) (t : ℝ) :
    rest L t+t*rest (L+1) t=c (L+1)*(1+t)^4 := by unfold rest c;push_cast;ring

theorem rest_pos {L : ℕ} (hL : 1≤L) {t : ℝ} (ht : 0≤t) : 0≤rest L t := by
  have l : (1:ℝ)≤L := by exact_mod_cast hL
  have Q : 0≤2*(L:ℝ)^2+3*L-1 := by nlinarith [sq_nonneg (L:ℝ)]
  have B := cpos L;have A := cpos (L+1);unfold rest;positivity

theorem remainder_id (L : ℕ) (t : ℝ) :
    3*t*(1-t)-(1+t)^4*trunc L t=(-1:ℝ)^L*t^(L+1)*rest L t := by
  induction L with
  | zero => norm_num [trunc,rest,c];ring
  | succ L ih =>
    rw [show trunc (L+1) t=trunc L t+(-1:ℝ)^L*c (L+1)*t^(L+1) from sum_range_succ ..,
      pow_succ (-1:ℝ),pow_succ t (L+1)]
    linear_combination ih+((-1:ℝ)^L*t^(L+1))*(recurrence L t)

theorem signed {L : ℕ} (hL : 1≤L) {t : ℝ} (ht : 0≤t) :
    0 ≤ (-1:ℝ)^L*(val t-trunc L t) ∧
      (-1:ℝ)^L*(val t-trunc L t) ≤ c (L+1)*t^(L+1) := by
  have G : 0<(1+t)^4 := by positivity
  have sign : (-1:ℝ)^L*(-1:ℝ)^L=1 := by rw [←mul_pow];norm_num
  have X : (-1:ℝ)^L*(val t-trunc L t)=t^(L+1)*rest L t/(1+t)^4 := by
    have H := congrArg (fun v : ℝ ↦(-1:ℝ)^L*v) (remainder_id L t)
    rw [show (-1:ℝ)^L*((-1:ℝ)^L*t^(L+1)*rest L t)=t^(L+1)*rest L t by
      linear_combination t^(L+1)*rest L t*sign] at H
    unfold val;field_simp;linarith only [H]
  rw [X]
  have B := rest_pos hL ht
  have H := recurrence L t
  have U : rest L t≤c (L+1)*(1+t)^4 := by rw [←H];have S := rest_pos (show 1≤L+1 by omega) ht;linarith only [mul_nonneg ht S]
  refine ⟨by positivity,(div_le_iff₀ G).2 ?_⟩
  have C := mul_le_mul_of_nonneg_left U (pow_nonneg ht (L+1))
  linarith only [C]

theorem mode_eq (n : ℕ) (x : ℝ) : term n x=val (x^2/(p n)^2)/p n := by
  have N := p_pos n
  have D : 0<(p n)^2+x^2 := by positivity
  have D' : 0<1+x^2/(p n)^2 := by positivity
  unfold term val;field_simp <;> ring

def coefficient (d : ℕ) (x : ℝ) := (-1:ℝ)^(d-1)*c d*x^(2*d)
def modePartial (n L : ℕ) (x : ℝ) := ∑ l∈range L,coefficient (l+1) x/(p n)^(2*(l+1)+1)
theorem modePartial_eq (n L : ℕ) (x : ℝ) : modePartial n L x=trunc L (x^2/(p n)^2)/p n := by
  have N := p_pos n
  unfold modePartial trunc
  rw [Finset.sum_div];apply sum_congr rfl;intro l _
  unfold coefficient;simp only [Nat.add_sub_cancel,div_pow,pow_add,pow_mul,pow_one]
  field_simp <;> ring

theorem mode_bound (n : ℕ) {L : ℕ} (hL : 1≤L) (x : ℝ) :
    0≤(-1:ℝ)^L*(term n x-modePartial n L x) ∧
      (-1:ℝ)^L*(term n x-modePartial n L x)≤c (L+1)*x^(2*(L+1))/(p n)^(2*(L+1)+1) := by
  have N := p_pos n
  have H := signed hL (show 0≤x^2/(p n)^2 by positivity)
  rw [mode_eq,modePartial_eq,←sub_div,←mul_div_assoc]
  refine ⟨div_nonneg H.1 N.le,((div_le_div_of_nonneg_right H.2 N.le).trans_eq ?_)⟩
  simp only [div_pow, pow_add, pow_mul, pow_one];field_simp <;> ring
#print axioms mode_bound
end AdS5CFT4.Localization.BarnesExpansion
