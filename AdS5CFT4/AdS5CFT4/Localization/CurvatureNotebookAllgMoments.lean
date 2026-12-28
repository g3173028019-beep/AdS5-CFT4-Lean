import AdS5CFT4.Localization.CurvatureNotebookAllgReflection
/-! True Fourier selection of the first two measured tilted Bessel
moments, with absolute majorant for the full all-g Laurent tail. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CuspLaurent
open AdS5CFT4.Localization.CurvatureContour (z zinv w jac int_char char_pow_nat zprod circle_int)
open AdS5CFT4.Localization.SchurGas (circle circle_mass)

theorem source_fourier(g φ:ℝ)(G:0<g)(H:|φ|<π)(d:ℤ):
    (∫t,char d t*sourceS g φ t ∂circle)=
      if 0<d then (sourceI d.toNat g φ:ℂ) else 0:=by
  let F:ℕ→ℝ→ℂ:=fun n t=>(sourceI (n+1) g φ:ℂ)*char (d-(n:ℤ)-1) t
  have I(n:ℕ):Integrable (F n) circle:=by unfold F;exact (circle_int _ (char_cont _)).const_mul _
  have S:Summable (fun n:ℕ=>∫t,‖F n t‖ ∂circle):=by
    have E(n:ℕ):(∫t,‖F n t‖ ∂circle)=‖(sourceI (n+1) g φ:ℂ)‖:=by
      unfold F
      simp_rw [norm_mul,char_norm,mul_one]
      simp [integral_const,measureReal_def,circle_mass]
    simp_rw [E]
    exact sourceS_abs_all G H
  have L(t:ℝ):char d t*sourceS g φ t=∑'n:ℕ,F n t:=by
    unfold sourceS
    rw [←tsum_mul_left]
    apply tsum_congr
    intro n
    unfold F
    rw [show d-(n:ℤ)-1=d+(-(n:ℤ)-1) by ring,char_add]
    ring
  simp_rw [L]
  rw [←integral_tsum_of_summable_integral_norm I S]
  have M(n:ℕ):(∫t,F n t ∂circle)=
      if d-(n:ℤ)-1=0 then (sourceI (n+1) g φ:ℂ) else 0:=by
    unfold F
    rw [integral_const_mul,int_char]
    split_ifs <;>simp
  simp_rw [M]
  by_cases D:0<d
  · rw [if_pos D]
    have P:0<d.toNat:=by omega
    have E:(d.toNat:ℤ)=d:=Int.toNat_of_nonneg D.le
    rw [tsum_eq_single (d.toNat-1)]
    · have A:d.toNat-1+1=d.toNat:=by omega
      have B:d-(↑(d.toNat-1):ℤ)-1=0:=by omega
      rw [if_pos B,A]
    · intro n N
      have C:d-(n:ℤ)-1≠0:=by intro E';apply N;omega
      rw [if_neg C]
  · rw [if_neg D]
    have E(n:ℕ):d-(n:ℤ)-1≠0:=by omega
    simp [E]

lemma r_fourier(g φ:ℝ)(G:0<g)(H:|φ|<π)(d:ℤ):
    (∫t,char d t*rAll g φ t ∂circle)=
      if 0<d then (sourceI d.toNat g φ:ℂ)/(sourceI 1 g φ:ℂ) else 0:=by
  unfold rAll
  simp_rw [div_eq_mul_inv,←mul_assoc]
  rw [integral_mul_const,source_fourier g φ G H d]
  split_ifs <;>simp [div_eq_mul_inv]

lemma r_moment_w(g φ:ℝ)(G:0<g)(H:|φ|<π):
    (∫t,w t*rAll g φ t ∂circle)=1:=by
  unfold w z zinv
  simp_rw [add_mul]
  have R:=rAll_cont G H
  have A:Integrable (fun t=>char 1 t*rAll g φ t) circle:=circle_int _ ((char_cont _).mul R)
  have B:Integrable (fun t=>char (-1) t*rAll g φ t) circle:=circle_int _ ((char_cont _).mul R)
  rw [integral_add A B,
    r_fourier g φ G H 1,r_fourier g φ G H (-1)]
  norm_num [sourceI1_ne G H]
lemma r_moment_j(g φ:ℝ)(G:0<g)(H:|φ|<π):
    (∫t,w t*jac t*rAll g φ t ∂circle)=rhoAll g φ:=by
  have E(t:ℝ):w t*jac t=char 2 t-char (-2) t:=by
    unfold w jac z zinv
    rw [show (char 1 t+char (-1) t)*(char 1 t-char (-1) t)=char 1 t*char 1 t-char (-1) t*char (-1) t by ring]
    rw [←char_add,←char_add]
    norm_num
  simp_rw [E,sub_mul]
  have R:=rAll_cont G H
  have A:Integrable (fun t=>char 2 t*rAll g φ t) circle:=circle_int _ ((char_cont _).mul R)
  have B:Integrable (fun t=>char (-2) t*rAll g φ t) circle:=circle_int _ ((char_cont _).mul R)
  rw [integral_sub A B,
    r_fourier g φ G H 2,r_fourier g φ G H (-2)]
  simp [rhoAll]

#print axioms source_fourier
#print axioms r_moment_j
end AdS5CFT4.Localization.CurvatureNotebookBessel
