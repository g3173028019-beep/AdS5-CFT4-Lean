import AdS5CFT4.SUSY.LogMoments

/-! # The radial two-loop period before external-leg permutations
The crossed Usyukina–Davydychev ladder gives the logarithmic factor
T(2R+T)(R+T), with R=−log r, T=−log t. The exact coefficient of every
geometric mode integrates to 5/(n+1)^5. This is a positive convergent
calculation on the full open unit square, not a fit to moment data.
-/
open Real Set MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.Ladder
open Localization.BoxRadial Localization.MassKernel

def numerator (r t:ℝ) := (-log t)*(-2*log r-log t)*(-log r-log t)
def radial₂ (u:ℝ×ℝ) := u.1*numerator u.1 u.2/(1-u.1^2*u.2)
def comp (n a b:ℕ) (u:ℝ×ℝ) := mom (2*n+1) a u.1*mom n b u.2
def mode₂ (n:ℕ) (u:ℝ×ℝ) := 2*comp n 2 1 u+3*comp n 1 2 u+comp n 0 3 u

theorem cn (n a b:ℕ) : Integrable (comp n a b) μ2 := (mom_int _ _).mul_prod (mom_int _ _)
theorem ci (n a b:ℕ) : ∫ u,comp n a b u ∂μ2 =
    ((a.factorial:ℝ)/(((2*n+1:ℕ):ℝ)+1)^(a+1))*((b.factorial:ℝ)/((n:ℝ)+1)^(b+1)) := by
  unfold comp;rw [integral_prod_mul,mom_value,mom_value]
theorem mi (n:ℕ) : Integrable (mode₂ n) μ2 := (((cn n 2 1).const_mul 2).add ((cn n 1 2).const_mul 3)).add (cn n 0 3)
theorem mv (n:ℕ) : ∫ u,mode₂ n u ∂μ2=5*(1/p n^5) := by
  have J : Integrable (fun u↦2*comp n 2 1 u+3*comp n 1 2 u) μ2 := ((cn n 2 1).const_mul 2).add ((cn n 1 2).const_mul 3)
  unfold mode₂
  rw [integral_add J (cn n 0 3),
      integral_add ((cn n 2 1).const_mul 2) ((cn n 1 2).const_mul 3),integral_const_mul,integral_const_mul,ci,ci,ci]
  norm_num [p,Nat.factorial];field_simp <;> ring

theorem ms (u:ℝ×ℝ) (a:u.1∈Ioo (0:ℝ) 1) (b:u.2∈Ioo (0:ℝ) 1) :
    HasSum (fun n↦mode₂ n u) (radial₂ u) := by
  have P:=mul_pos (sq_pos_of_pos a.1) b.1
  have Q:u.1^2*u.2<1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr b.2.le) (sq_nonneg u.1),mul_pos (sub_pos.mpr a.2) (add_pos a.1 zero_lt_one)]
  have H:=(hasSum_geometric_of_lt_one P.le Q).mul_left (u.1*numerator u.1 u.2)
  rw [radial₂,div_eq_mul_inv]
  apply H.congr_fun;intro n
  unfold mode₂ comp mom numerator;rw [mul_pow,pow_add,pow_mul];ring

theorem two_radial : ∫ u,radial₂ u ∂μ2=5*moment 5 := by
  have M:=(sum_moment (by decide : 1<5)).mul_left (5:ℝ)
  have H (n:ℕ) : ∫ u,‖mode₂ n u‖ ∂μ2=5*(1/p n^5) := by
    rw [←mv]
    apply integral_congr_ae
    filter_upwards [square_ae] with u hu
    have p (a b:ℕ):0≤comp n a b u := mul_nonneg (mom_nn hu.1 _ _) (mom_nn hu.2 _ _)
    change ‖mode₂ n u‖=mode₂ n u
    rw [Real.norm_eq_abs,abs_of_nonneg]
    unfold mode₂;linarith only [p 2 1,p 1 2,p 0 3]
  have I:=hasSum_integral_of_summable_integral_norm mi (M.congr (fun n↦(H n).symm))
  rw [←integral_congr_ae (f:=fun u↦∑' n,mode₂ n u) (g:=radial₂)
    (square_ae.mono (fun u h↦(ms u h.1 h.2).tsum_eq)),←I.tsum_eq]
  simp_rw [mv,tsum_mul_left];rfl

#print axioms two_radial
end AdS5CFT4.SUSY.Ladder
