import AdS5CFT4.Localization.AnnulusRouthian

/-! Pointwise true s and u variations of the Routhian on the open
turning chart. The Legendre transversality identity includes the
exact cutoff counterterms; no endpoint differentiation yet. -/
namespace AdS5CFT4.Localization.AnnulusRouthian
open Real Set Filter MeasureTheory AnnulusSaddle AnnulusLimits
open scoped Topology
noncomputable section

def κD (s:ℝ):ℝ := (s^2-2)/(s^3*sqrt (1-s^2))
def GS (s u:ℝ):ℝ := G s u*(-1/s-s*u^2/C s u+s*u^2/A s u)
def QU (s u:ℝ):ℝ := Q s u*(-1/u-u*(s^2+2*(1-s^2)*u^2)/B s u+s^2*u/A s u)
def RS (s u:ℝ):ℝ := GS s u+1/(s^2*u^2)
def JU (s u:ℝ):ℝ := QU s u+1/(s^2*u^2)

theorem half_delta_pos {s:ℝ} (S:s∈Ioo (0:ℝ) 1) : 0<1-s^2 :=
  sub_pos.mpr (pow_lt_one₀ S.1.le S.2 (by decide))

theorem kappa_deriv {s:ℝ} (S:s∈Ioo (0:ℝ) 1) : HasDerivAt kappa (κD s) s := by
  have D:=half_delta_pos S
  have A:=(((hasDerivAt_id' s).pow 2).const_sub (1:ℝ)).sqrt D.ne'
  have H:=A.div ((hasDerivAt_id' s).pow 2) (pow_ne_zero _ S.1.ne')
  convert H using 1
  · rfl
  · unfold κD
    simp only [Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one,id_eq,Pi.pow_apply]
    field_simp [S.1.ne',(sqrt_pos.2 D).ne']
    rw [sq_sqrt D.le]
    ring

theorem kappa_D_neg {s:ℝ} (S:s∈Ioo (0:ℝ) 1) : κD s<0 := by
  unfold κD
  apply div_neg_of_neg_of_pos
  · linarith [half_delta_pos S]
  · exact mul_pos (pow_pos S.1 _) (sqrt_pos.2 (half_delta_pos S))

theorem A_s (s u:ℝ):HasDerivAt (fun t=>A t u) (-2*s*u^2) s := by
  convert (((hasDerivAt_id' s).pow 2).mul_const (u^2)).const_sub (1:ℝ) using 1
  · exact rfl
  · simp only [id_eq,Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one,Pi.pow_apply]
    ring

theorem A_u (s u:ℝ):HasDerivAt (A s) (-2*s^2*u) u := by
  convert (((hasDerivAt_id' u).pow 2).const_mul (s^2)).const_sub (1:ℝ) using 1
  · exact rfl
  · simp only [id_eq,Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one,Pi.pow_apply]
    ring

theorem C_s (s u:ℝ):HasDerivAt (fun t=>C t u) (-2*s*u^2) s := by
  convert ((((hasDerivAt_id' s).pow 2).const_sub (1:ℝ)).mul_const (u^2)).const_add 1 using 1
  · rfl
  · simp only [id_eq,Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one,Pi.pow_apply]
    ring

theorem B_s (s u:ℝ):HasDerivAt (fun t=>B t u) (-2*s*u^2*(1-u^2)) s := by
  convert (C_s s u).const_mul (1-u^2) using 1
  · rfl
  · ring

theorem B_u (s u:ℝ):HasDerivAt (B s) (-2*u*(s^2+2*(1-s^2)*u^2)) u := by
  have V:=((hasDerivAt_id' u).pow 2).const_sub (1:ℝ)
  have W:=(((hasDerivAt_id' u).pow 2).const_mul (1-s^2)).const_add 1
  convert V.mul W using 1
  · rfl
  · simp only [id_eq,Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one,Pi.pow_apply];ring

theorem sqrtA_s_log {s u:ℝ} (PA:0<A s u) :
    HasDerivAt (fun t=>sqrt (A t u)) (sqrt (A s u)*(-s*u^2/A s u)) s := by
  convert (A_s s u).sqrt PA.ne' using 1
  field_simp [PA.ne',(sqrt_pos.2 PA).ne']
  rw [sq_sqrt PA.le]
  ring

theorem sqrtA_u_log {s u:ℝ} (PA:0<A s u) :
    HasDerivAt (fun t=>sqrt (A s t)) (sqrt (A s u)*(-s^2*u/A s u)) u := by
  convert (A_u s u).sqrt PA.ne' using 1
  field_simp [PA.ne',(sqrt_pos.2 PA).ne']
  rw [sq_sqrt PA.le]
  ring

theorem sqrtB_s_log {s u:ℝ} (PB:0<B s u) (PC:0<C s u) :
    HasDerivAt (fun t=>sqrt (B t u)) (sqrt (B s u)*(-s*u^2/C s u)) s := by
  convert (B_s s u).sqrt PB.ne' using 1
  field_simp [PC.ne',(sqrt_pos.2 PB).ne']
  rw [sq_sqrt PB.le,factor_B]
  ring

theorem sqrtB_u_log {s u:ℝ} (PB:0<B s u) :
    HasDerivAt (fun t=>sqrt (B s t)) (sqrt (B s u)*(-u*(s^2+2*(1-s^2)*u^2)/B s u)) u := by
  convert (B_u s u).sqrt PB.ne' using 1
  field_simp [PB.ne',(sqrt_pos.2 PB).ne']
  rw [sq_sqrt PB.le]
  ring

theorem G_deriv {s u:ℝ} (S:s∈Ioo (0:ℝ) 1) (U:u∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun t=>G t u) (GS s u) s := by
  have PA:=A_closed (Ioo_subset_Icc_self S) U
  have PB:=B_closed (Ioo_subset_Icc_self S) U
  have PC:=Cpos (u:=u) (Ioo_subset_Icc_self S)
  have D:=((hasDerivAt_id' s).mul_const (u^2)).mul (sqrtA_s_log PA)
  have H:HasDerivAt (fun t=>sqrt (B t u)/(t*u^2*sqrt (A t u))) _ s:=
    (sqrtB_s_log PB PC).div D (mul_ne_zero (mul_ne_zero S.1.ne' (pow_ne_zero _ U.1.ne')) (sqrt_pos.2 PA).ne')
  convert H using 1
  · rfl
  · unfold GS G
    field_simp [S.1.ne',U.1.ne',PA.ne',PC.ne',(sqrt_pos.2 PA).ne']
    ring

theorem Q_deriv {s u:ℝ} (S:s∈Ioo (0:ℝ) 1) (U:u∈Ioo (0:ℝ) 1) :
    HasDerivAt (Q s) (QU s u) u := by
  have PA:=A_closed (Ioo_subset_Icc_self S) U
  have PB:=B_closed (Ioo_subset_Icc_self S) U
  have D:=((hasDerivAt_id' u).const_mul (s^2)).mul (sqrtA_u_log PA)
  have H:HasDerivAt (fun t=>sqrt (B s t)/(s^2*t*sqrt (A s t))) _ u:=
    (sqrtB_u_log PB).div D (mul_ne_zero (mul_ne_zero (pow_ne_zero _ S.1.ne') U.1.ne') (sqrt_pos.2 PA).ne')
  convert H using 1
  · rfl
  · unfold QU Q
    field_simp [S.1.ne',U.1.ne',PA.ne',PB.ne',(sqrt_pos.2 PA).ne']
    ring

theorem RS_deriv {s u:ℝ} (S:s∈Ioo (0:ℝ) 1) (U:u∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun t=>R t u) (RS s u) s := by
  have H:=((hasDerivAt_id' s).mul_const (u^2)).inv (mul_ne_zero S.1.ne' (pow_ne_zero _ U.1.ne'))
  have D := (G_deriv S U).sub H
  change HasDerivAt (fun t=>G t u-(t*u^2)⁻¹) _ s at D
  have E : (fun t=>R t u) =ᶠ[nhds s] (fun t=>G t u-(t*u^2)⁻¹) := by
    filter_upwards [Ioo_mem_nhds S.1 S.2] with t ht
    simpa only [one_div] using R_exact ht U
  convert D.congr_of_eventuallyEq E using 1
  unfold RS
  field_simp [S.1.ne',U.1.ne']
  ring

theorem JU_deriv {s u:ℝ} (S:s∈Ioo (0:ℝ) 1) (U:u∈Ioo (0:ℝ) 1) :
    HasDerivAt (J s) (JU s u) u := by
  have H:=((hasDerivAt_id' u).const_mul (s^2)).inv (mul_ne_zero (pow_ne_zero _ S.1.ne') U.1.ne')
  have D := (Q_deriv S U).sub H
  change HasDerivAt (fun t=>Q s t-(s^2*t)⁻¹) _ u at D
  have E : J s =ᶠ[nhds u] (fun t=>Q s t-(s^2*t)⁻¹) := by
    filter_upwards [Ioo_mem_nhds U.1 U.2] with t ht
    simpa only [one_div] using J_exact S ht
  convert D.congr_of_eventuallyEq E using 1
  unfold JU
  field_simp [S.1.ne',U.1.ne']
  ring

theorem point_first_law {s u:ℝ} (S:s∈Ioo (0:ℝ) 1) (U:u∈Ioo (0:ℝ) 1) :
    RS s u=JU s u-κD s*yvel s u := by
  have PA:=A_closed (Ioo_subset_Icc_self S) U
  have PB:=B_closed (Ioo_subset_Icc_self S) U
  have PC:=Cpos (u:=u) (Ioo_subset_Icc_self S)
  have PP:=half_delta_pos S
  have E : GS s u-QU s u=G s u*u^4*(2-s^2)/(s*B s u) := by
    unfold GS QU G Q
    field_simp [S.1.ne',U.1.ne',PA.ne',PB.ne',PC.ne',(sqrt_pos.2 PA).ne']
    unfold A B C
    ring
  have F : G s u*u^4*(2-s^2)/(s*B s u)= -κD s*yvel s u := by
    unfold G κD yvel
    field_simp [S.1.ne',U.1.ne',PB.ne',(sqrt_pos.2 PA).ne',(sqrt_pos.2 PB).ne',(sqrt_pos.2 PP).ne']
    rw [sq_sqrt PB.le]
    ring
  unfold RS JU
  linarith only [E,F]

#print axioms kappa_deriv
#print axioms RS_deriv
#print axioms JU_deriv
#print axioms point_first_law
end
end AdS5CFT4.Localization.AnnulusRouthian
