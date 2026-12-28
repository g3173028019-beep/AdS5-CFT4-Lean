import AdS5CFT4.Perturbative.SevenNonplanar
import AdS5CFT4.Perturbative.TraceIdentities

/-! # Rank-four measurements exclude even-state eigenvector at *any* energy

One traceless witness could merely suggest a shifted eigenvalue. Two
independent traceless witnesses yield different ratios. This proves actual
mixing of the planar even representative without claiming that no different
even multitrace eigenvector can share the odd-state energy. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThreeMagnon.Seven
open Matrix
set_option linter.unusedSimpArgs false

theorem eval_xz (a b c : ℂ) : readAt shiftX (diagZ a b c) (obs XZ)=0 := by
  rw [obs_at]
  change (shiftX*(diagZ a b c*1)).trace=0
  rw [mul_one,←pow_one (diagZ a b c),shift_diag_power]
  simp [orbitM]

theorem eval_zz (a b c : ℂ) :
    readAt shiftX (diagZ a b c) (obs ZZ)=a^2+b^2+c^2+(a+b+c)^2 := by
  rw [obs_at]
  change (diagZ a b c*(diagZ a b c*1)).trace=_
  rw [mul_one,←pow_two]
  simp [diagZ,diagonal_pow,trace_diagonal,Fin.sum_univ_four]; ring

theorem eval_defect (a b c : ℂ) :
    readAt shiftX (diagZ a b c) residual =
      10*((a^2+b^2+c^2)-(a*b+b*c+c*a))*(a^2+b^2+c^2+(a+b+c)^2) := by
  simp only [residual,map_mul,map_sub,map_ofNat,eval_xz,mul_zero,sub_zero,eval_zz,XXXZZ,XXZXZ]
  change 10*((readAt shiftX _ (three 0 0 2)-readAt shiftX _ (three 0 1 1))*_) = _
  rw [probe_three,probe_three]
  ring

theorem probe_hom_kills (a b c : ℂ) (f : Bool) : readAt shiftX (diagZ a b c) (obs [f])=0 := by
  cases f <;> simp [obs_at,valueWord,trace_probe]
  exact (trace_probe a b c).1

theorem two_measured_residuals : readAt shiftX (diagZ 1 2 4) residual=4900 ∧
    readAt shiftX (diagZ 1 0 2) residual=420 := by norm_num [eval_defect]

theorem even_not_full_eigen (u : ℂ) :
    ¬TraceIdentities.agree (oneLoop (sevenEven three : Pol (Fin 4) ℂ))
      (MvPolynomial.C u*sevenEven three) := by
  intro H
  have E (a b c : ℂ) := H shiftX (diagZ a b c) (trace_probe a b c).1 (trace_probe a b c).2
  have V (a b c : ℂ) := (full_action (readAt shiftX (diagZ a b c)) (probe_hom_kills a b c)).2
  have h₁ := (V 1 2 4).symm.trans (E 1 2 4)
  have h₂ := (V 1 0 2).symm.trans (E 1 0 2)
  simp only [two_measured_residuals,sevenEven,map_add,map_sub,map_mul,map_ofNat,probe_three,
    Fintype.card_fin] at h₁ h₂
  simp only [readAt,MvPolynomial.eval_C] at h₁ h₂
  norm_num at h₁ h₂
  have h : (980:ℂ)=0 := by linear_combination h₁-28*h₂/3
  norm_num at h

end AdS5CFT4.Perturbative.ThreeMagnon.Seven
#print axioms AdS5CFT4.Perturbative.ThreeMagnon.Seven.even_not_full_eigen
