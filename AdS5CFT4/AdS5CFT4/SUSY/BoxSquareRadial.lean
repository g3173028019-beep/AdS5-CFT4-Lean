import AdS5CFT4.SUSY.LogMoments

/-! # The two independent Feynman parameters of the square of the box
The geometric denominator couples both parameters, and all four
logarithmic monomials contribute. This is not assumed to coincide with
the single two-loop ladder. -/
open Set MeasureTheory Real
noncomputable section
namespace AdS5CFT4.SUSY.BoxSquared
open Ladder Localization.BoxRadial Localization.MassKernel
abbrev μ3 : Measure (ℝ×(ℝ×ℝ)) := μ.prod μ2
def cm (n a b c:ℕ) (x:ℝ×(ℝ×ℝ)) := mom (2*n+1) a x.1*(mom n b x.2.1*mom n c x.2.2)
def smode (n:ℕ) (x:ℝ×(ℝ×ℝ)) := 4*(cm n 2 0 0 x+cm n 1 1 0 x+cm n 1 0 1 x+cm n 0 1 1 x)
def rad (x:ℝ×(ℝ×ℝ)) := 4*x.1*(-log x.1-log x.2.1)*(-log x.1-log x.2.2)/(1-x.1^2*(x.2.1*x.2.2))
theorem cm_i (n a b c:ℕ) : Integrable (cm n a b c) μ3 :=
  (mom_int _ _).mul_prod ((mom_int _ _).mul_prod (mom_int _ _))
theorem cm_v (n a b c:ℕ) : ∫x,cm n a b c x ∂μ3 =
    ((a.factorial:ℝ)/(((2*n+1:ℕ):ℝ)+1)^(a+1))*
    (((b.factorial:ℝ)/((n:ℝ)+1)^(b+1))*((c.factorial:ℝ)/((n:ℝ)+1)^(c+1))) := by
  let T := fun z:ℝ×ℝ↦mom n b z.1*mom n c z.2
  change (∫x,mom (2*n+1) a x.1*T x.2 ∂μ.prod μ2)=_
  rw [integral_prod_mul]
  simp only [T,μ2,integral_prod_mul,mom_value]
theorem smode_i (n:ℕ) : Integrable (smode n) μ3 :=
  ((((cm_i n 2 0 0).add (cm_i n 1 1 0)).add (cm_i n 1 0 1)).add (cm_i n 0 1 1)).const_mul 4
theorem smode_v (n:ℕ) : ∫x,smode n x ∂μ3=5*(1/(p n)^5) := by
  have H:Integrable (fun x↦cm n 2 0 0 x+cm n 1 1 0 x) μ3 := (cm_i _ _ _ _).add (cm_i _ _ _ _)
  have T:Integrable (fun x↦cm n 2 0 0 x+cm n 1 1 0 x+cm n 1 0 1 x) μ3 := H.add (cm_i _ _ _ _)
  unfold smode
  rw [integral_const_mul,integral_add T (cm_i _ _ _ _),integral_add H (cm_i _ _ _ _),integral_add (cm_i _ _ _ _) (cm_i _ _ _ _),cm_v,cm_v,cm_v,cm_v]
  norm_num [Nat.factorial,p];field_simp <;> ring

theorem cube_ae : ∀ᵐ x∂μ3,x.1∈Ioo (0:ℝ) 1 ∧ x.2.1∈Ioo (0:ℝ) 1 ∧ x.2.2∈Ioo (0:ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).and (Measure.quasiMeasurePreserving_snd.ae square_ae)

theorem msum (x:ℝ×(ℝ×ℝ)) (r:x.1∈Ioo (0:ℝ) 1) (t:x.2.1∈Ioo (0:ℝ) 1) (u:x.2.2∈Ioo (0:ℝ) 1) :
    HasSum (fun n↦smode n x) (rad x) := by
  have P:=mul_pos (sq_pos_of_pos r.1) (mul_pos t.1 u.1)
  have L:x.2.1*x.2.2≤1 := (mul_le_of_le_one_right t.1.le u.2.le).trans t.2.le
  have M:x.1^2*(x.2.1*x.2.2)<1 := (mul_le_of_le_one_right (sq_nonneg _) L).trans_lt (by nlinarith only [mul_pos (sub_pos.mpr r.2) (add_pos r.1 zero_lt_one)])
  have h:=(hasSum_geometric_of_lt_one P.le M).mul_left (4*x.1*(-log x.1-log x.2.1)*(-log x.1-log x.2.2))
  rw [rad,div_eq_mul_inv]
  apply h.congr_fun;intro n
  unfold smode cm mom;simp only [mul_pow,pow_add,pow_mul];ring

theorem radial_period : ∫x,rad x ∂μ3=5*moment 5 := by
  have h (n:ℕ) : ∫x,‖smode n x‖ ∂μ3=5*(1/p n^5) := by
    rw [←smode_v];apply integral_congr_ae
    filter_upwards [cube_ae] with x hx
    have nn (a b c:ℕ):0≤cm n a b c x:=mul_nonneg (mom_nn hx.1 _ _) (mul_nonneg (mom_nn hx.2.1 _ _) (mom_nn hx.2.2 _ _))
    change ‖smode n x‖=smode n x
    rw [Real.norm_eq_abs,abs_of_nonneg]
    unfold smode;linarith only [nn 2 0 0,nn 1 1 0,nn 1 0 1,nn 0 1 1]
  have M:=((sum_moment (by decide:1<5)).mul_left (5:ℝ)).congr (fun n↦(h n).symm)
  have I:=hasSum_integral_of_summable_integral_norm smode_i M
  rw [←integral_congr_ae (f:=fun x↦∑' n,smode n x) (g:=rad)
    (cube_ae.mono (fun x h↦(msum x h.1 h.2.1 h.2.2).tsum_eq)),←I.tsum_eq]
  simp_rw [smode_v,tsum_mul_left];rfl

#print axioms radial_period
end AdS5CFT4.SUSY.BoxSquared
