import AdS5CFT4.Localization.WallHiggsFIConverse
import Mathlib.Analysis.Real.Sqrt

/-! Explicit real-FI solution of the rank-one gauge-node scaling
equation. Keeps the actual complex arrows' product fixed, including
the exceptional zero-flavor-moment locus. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix Finset

noncomputable def fwdSize (A:Matrix (Fin 2) (Fin 1) ℂ) : ℝ :=
  ∑i:Fin 2,‖A i 0‖^2
noncomputable def backSize (B:Matrix (Fin 1) (Fin 2) ℂ) : ℝ :=
  ∑i:Fin 2,‖B 0 i‖^2

theorem fwd_pos (A:Matrix (Fin 2) (Fin 1) ℂ) (hA:Function.Injective A.mulVecLin) :
    0<fwdSize A := by
  by_contra hn
  have h0 : fwdSize A=0:=le_antisymm (le_of_not_gt hn) (by unfold fwdSize;positivity)
  rw [fwdSize,Fin.sum_univ_two] at h0
  have h1 : A 0 0=0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖A 1 0‖,norm_nonneg (A 0 0)])
  have h2 : A 1 0=0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖A 0 0‖,norm_nonneg (A 1 0)])
  have he : A=0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [h1,h2]
  have h : (fun _:Fin 1=>(1:ℂ))=0 := hA (by rw [he];simp)
  have H := congrFun h 0
  norm_num at H

noncomputable def rescaleSq (u v ρ:ℝ) : ℝ :=
  (ρ+Real.sqrt (ρ^2+4*u*v))/(2*u)

theorem rescale_sq_pos {u v ρ:ℝ} (hu:0<u) (hv:0≤v) (hρ:0<ρ) :
    0<rescaleSq u v ρ := by unfold rescaleSq; positivity

theorem rescale_sq_root {u v ρ:ℝ} (hu:0<u) (hv:0≤v) (hρ:0<ρ) :
    u*(rescaleSq u v ρ)^2-ρ*(rescaleSq u v ρ)-v=0 := by
  let d := Real.sqrt (ρ^2+4*u*v)
  have hs : d^2=ρ^2+4*u*v := Real.sq_sqrt (show 0≤ρ^2+4*u*v by positivity)
  change u*((ρ+d)/(2*u))^2-ρ*((ρ+d)/(2*u))-v=0
  field_simp [ne_of_gt hu]
  nlinarith

theorem rescale_exists {u v ρ:ℝ} (hu:0<u) (hv:0≤v) (hρ:0<ρ) :
    ∃a:ℝ,0<a ∧ u*a^2-v*(a⁻¹)^2=ρ := by
  let X := rescaleSq u v ρ
  have H : 0<X:=rescale_sq_pos hu hv hρ
  let a := Real.sqrt X
  have ha : 0<a := Real.sqrt_pos.mpr H
  refine ⟨a,ha,?_⟩
  have ha2 : a^2=X := Real.sq_sqrt H.le
  rw [inv_pow,ha2]
  have R:=rescale_sq_root hu hv hρ
  change u*X^2-ρ*X-v=0 at R
  field_simp [ne_of_gt H]
  nlinarith

theorem norm_fwd (A:Matrix (Fin 2) (Fin 1) ℂ) :
    Aᴴ*A = (fwdSize A:ℂ) • 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply_eq,
    smul_eq_mul,mul_one,fwdSize,Complex.ofReal_sum,Complex.ofReal_pow]
  apply sum_congr rfl
  intro i _
  change star (A i 0)*A i 0 = _
  rw [mul_comm]
  exact Complex.mul_conj' (A i 0)

theorem norm_back (B:Matrix (Fin 1) (Fin 2) ℂ) :
    B*Bᴴ = (backSize B:ℂ) • 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply_eq,
    smul_eq_mul,mul_one,backSize,Complex.ofReal_sum,Complex.ofReal_pow]
  apply sum_congr rfl
  intro i _
  change B 0 i*star (B 0 i) = _
  exact Complex.mul_conj' (B 0 i)

theorem fwd_scale_size (A:Matrix (Fin 2) (Fin 1) ℂ) (a:ℝ) :
    fwdSize ((a:ℂ)•A)=a^2*fwdSize A := by
  unfold fwdSize; rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem back_scale_size (B:Matrix (Fin 1) (Fin 2) ℂ) (a:ℝ) :
    backSize ((a:ℂ)•B)=a^2*backSize B := by
  unfold backSize; rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem inverse_scaled_pair (A:Matrix (Fin 2) (Fin 1) ℂ) (B:Matrix (Fin 1) (Fin 2) ℂ)
    (a:ℝ) (ha:0<a) :
    ((a:ℂ)•A)*(((a⁻¹:ℝ):ℂ)•B)=A*B := by
  rw [smul_mul,Matrix.mul_smul]
  simp [smul_smul,ne_of_gt ha,Complex.ofReal_ne_zero.mpr (ne_of_gt ha)]

theorem actual_rank_two_balance (A:Matrix (Fin 2) (Fin 1) ℂ) (B:Matrix (Fin 1) (Fin 2) ℂ)
    (hA:Function.Injective A.mulVecLin) {ρ:ℝ} (hρ:0<ρ) :
    ∃a:ℝ,0<a ∧
      -((a:ℂ)•A)ᴴ*((a:ℂ)•A)+(((a⁻¹:ℝ):ℂ)•B)*((((a⁻¹:ℝ):ℂ)•B)ᴴ) =
      (-(ρ:ℂ)) • (1:Matrix (Fin 1) (Fin 1) ℂ) := by
  obtain ⟨a,ha,hbal⟩:=rescale_exists (fwd_pos A hA) (show 0≤backSize B by unfold backSize;positivity) hρ
  refine ⟨a,ha,?_⟩
  rw [Matrix.neg_mul,norm_fwd,norm_back,fwd_scale_size,back_scale_size,←neg_smul,←add_smul]
  congr 1
  push_cast
  have h := congrArg Complex.ofReal hbal
  push_cast at h
  linear_combination -h

#print axioms actual_rank_two_balance
end AdS5CFT4.Localization.WallHiggs
