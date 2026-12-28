import AdS5CFT4.SUSY.BoxPolylog
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! # Euler reflection for the analytic box dilogarithm, local germ
Both roots lie in the principal disk near 1/2. Differentiate the actual
Li₂ series, not an assumed dilogarithm identity. The additive constant
cancels between conjugate roots and need not be identified with ζ(2).
-/
open Set Filter Metric
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.BoxPoly

def germ : Set ℂ := ball (1/2:ℂ) (1/4:ℝ)
def eu (z:ℂ) := Li₂ z+Li₂ (1-z)+Complex.log z*Complex.log (1-z)

theorem dLi {z:ℂ}(h:‖z‖<1)(nz:z≠0):HasDerivAt Li₂ (-Complex.log (1-z)/z) z := by
  obtain ⟨R,zR,R1⟩:=exists_between h
  have R0:=lt_of_le_of_lt (norm_nonneg z) zR
  have D:HasDerivAt Li₂ (∑' n:ℕ,z^n/((n:ℂ)+1)) z := by
    unfold Li₂
    apply hasDerivAt_tsum_of_isPreconnected (g:=fun (n:ℕ)(y:ℂ)↦y^(n+1)/((n:ℂ)+1)^2)
      (g':=fun (n:ℕ)(y:ℂ)↦y^n/((n:ℂ)+1)) (u:=fun n:ℕ↦R^n) (t:=Metric.ball (0:ℂ) R) (y₀:=0)
      (summable_geometric_of_lt_one R0.le R1) Metric.isOpen_ball (convex_ball (0:ℂ) R).isPreconnected
    · intro n y _
      apply ((hasDerivAt_pow (n+1) y).div_const (((n:ℂ)+1)^2)).congr_deriv
      rw [Nat.succ_sub_one];push_cast
      field_simp [show (n:ℂ)+1≠0 by exact_mod_cast (show n+1≠0 by omega)]
    · intro n y hy
      have Y:‖y‖<R := by simpa using hy
      rw [norm_div,norm_pow,show ‖(n:ℂ)+1‖=(n:ℝ)+1 by rw [←Nat.cast_one (R:=ℂ),←Nat.cast_add,Complex.norm_natCast];push_cast;rfl]
      exact (div_le_self (by positivity) (by linarith only [Nat.cast_nonneg (α:=ℝ) n])).trans (pow_le_pow_left₀ (norm_nonneg _) Y.le _)
    · simpa using R0
    · simp
    · simpa using zR
  apply D.congr_deriv
  have H:=(Complex.hasSum_taylorSeries_neg_log' h).div_const z
  rw [←H.tsum_eq]
  apply tsum_congr;intro n;rw [pow_succ];field_simp [nz]

theorem local_roots {z:ℂ}(hz:z∈germ) :
    ‖z‖<1 ∧ ‖1-z‖<1 ∧ 0<z.re ∧ 0<(1-z).re := by
  have h:‖z-1/2‖<1/4:=by simpa only [germ,Metric.mem_ball,dist_eq_norm] using hz
  have r:=Complex.abs_re_le_norm (z-1/2)
  norm_num [Complex.sub_re] at r
  obtain ⟨l,u⟩:=abs_le.mp r
  have M:=norm_add_le (z-1/2) (1/2:ℂ)
  have P:=norm_sub_le (1/2:ℂ) (z-1/2)
  rw [sub_add_cancel] at M
  rw [show 1/2-(z-1/2)=1-z by ring] at P
  norm_num at M P
  simp only [Complex.sub_re,Complex.one_re]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem d_eu {z:ℂ}(hz:z∈germ):HasDerivAt eu 0 z := by
  obtain ⟨h,w,zp,wp⟩:=local_roots hz
  have zS:=Complex.mem_slitPlane_iff.mpr (Or.inl zp)
  have wS:=Complex.mem_slitPlane_iff.mpr (Or.inl wp)
  have zn:=Complex.slitPlane_ne_zero zS
  have wn:=Complex.slitPlane_ne_zero wS
  have sub:HasDerivAt (fun y:ℂ↦1-y) (-1) z := by simpa using (hasDerivAt_id' z).const_sub 1
  have D:=((dLi h zn).fun_add ((dLi w wn).comp z sub)).fun_add ((Complex.hasDerivAt_log zS).mul (sub.clog wS))
  apply D.congr_deriv
  simp only [sub_sub_cancel,Function.comp_apply];field_simp [zn,wn] <;> ring

theorem euler_germ (z:ℂ)(hz:z∈germ) : eu z=eu (1/2) := by
  have O:IsOpen germ := Metric.isOpen_ball
  have h0:(1/2:ℂ)∈germ := Metric.mem_ball_self (by norm_num)
  exact O.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
    (fun w hw↦(d_eu hw).differentiableAt.differentiableWithinAt) (differentiableOn_const _)
    (fun w hw↦by simp only [(d_eu hw).deriv,deriv_const]) h0 (show eu (1/2)=(fun _ : ℂ↦eu (1/2)) (1/2) by rfl) hz

#print axioms euler_germ
end AdS5CFT4.SUSY.BoxPoly
