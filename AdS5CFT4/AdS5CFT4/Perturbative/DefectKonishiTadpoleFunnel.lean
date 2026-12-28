import AdS5CFT4.Perturbative.DefectKonishiTadpoleColor
import AdS5CFT4.Localization.RankJumpMoment

/-! Real rank-k Nahm matrices in the physical X=t1, Z=t3
polarization of arXiv:1611.04603 §6.2. Exact flavor-rotated
quadratic traces and selected nonprotected tree/amputated coefficient.
Only the nonzero k block contributes; zero spectator compression follows
the previously checked DefectFunnelMPS (historical receipt). -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectKonishi
open Matrix
open AdS5CFT4.Localization.RankJumpNahm (X Y Z comm XY YZ ZX)

theorem trace_bracket_invariance {ι:Type*}[Fintype ι][DecidableEq ι]
    (a b c:Matrix ι ι ℂ):
    ((a*b-b*a)*c).trace=(a*(b*c-c*b)).trace:=by
  have S:((b*a)*c).trace=(a*(c*b)).trace:=by
    calc
      _ = ((c*b)*a).trace := Matrix.trace_mul_cycle _ _ _
      _ = _ := Matrix.trace_mul_comm _ _
  simp only [sub_mul,mul_sub,Matrix.trace_sub,S,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc b a c,S]

theorem quadratic_rotation(k:ℕ):
    ((X k)*(X k)).trace=((Z k)*(Z k)).trace ∧
    ((Y k)*(Y k)).trace=((Z k)*(Z k)).trace:=by
  have H:=trace_bracket_invariance (X k) (Y k) (Z k)
  have J:=trace_bracket_invariance (Y k) (Z k) (X k)
  change (comm (X k) (Y k)*Z k).trace=(X k*comm (Y k) (Z k)).trace at H
  change (comm (Y k) (Z k)*X k).trace=(Y k*comm (Z k) (X k)).trace at J
  rw [XY,YZ,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul] at H
  rw [YZ,ZX,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul] at J
  have E:=mul_left_cancel₀ Complex.I_ne_zero H
  have F:=mul_left_cancel₀ Complex.I_ne_zero J
  exact ⟨E.symm,F.symm.trans E.symm⟩

theorem cartan_square(k:ℕ):((Z k)*(Z k)).trace=(k:ℂ)*((k:ℂ)^2-1)/12:=by
  simpa [AdS5CFT4.Localization.RankJumpNahm.phi,pow_two] using
    AdS5CFT4.Localization.RankJumpMoment.actual k 1

theorem literal_K_bracket {ι:Type*}[Fintype ι][DecidableEq ι]
    (a b:Matrix ι ι ℂ):
    ((a*b-b*a)*(a*b-b*a)).trace= -2*K a b:=by
  obtain ⟨E,F,G,H⟩:=trace_rotation_table a b
  have T:((a*b-b*a)*(a*b-b*a)).trace=
      tr4 a b a b-tr4 a b b a-tr4 b a a b+tr4 b a b a:=by
    simp only [sub_mul,mul_sub,Matrix.trace_sub,tr4,Matrix.mul_assoc]
    ring
  rw [T,E,G,H,K]
  ring

theorem true_K_XZ (k:ℕ):K (X k) (Z k)=(k:ℂ)*((k:ℂ)^2-1)/24:=by
  have E:comm (X k) (Z k)=(-Complex.I) • Y k:=by
    rw [neg_smul,←ZX]
    unfold AdS5CFT4.Localization.RankJumpNahm.comm
    abel
  have H:=literal_K_bracket (X k) (Z k)
  change (comm (X k) (Z k)*comm (X k) (Z k)).trace= _ at H
  rw [E,Matrix.smul_mul,Matrix.mul_smul,smul_smul,show
    (-Complex.I)*(-Complex.I)= -1 by rw [neg_mul_neg,Complex.I_mul_I],
    Matrix.trace_smul,neg_one_smul,(quadratic_rotation k).2,cartan_square] at H
  linear_combination (1/2:ℂ)*H

def fieldX(k:ℕ)(z:ℝ):Matrix (Fin k) (Fin k) ℂ :=
  (-(z:ℂ)⁻¹) • X k
def fieldZ(k:ℕ)(z:ℝ):Matrix (Fin k) (Fin k) ℂ :=
  (-(z:ℂ)⁻¹) • Z k
def treeK(k:ℕ)(z:ℝ):ℂ := K (fieldX k z) (fieldZ k z)

theorem tr4_smul {ι:Type*}[Fintype ι][DecidableEq ι]
    (r:ℂ)(a b c d:Matrix ι ι ℂ):
    tr4 (r•a) (r•b) (r•c) (r•d)=r^4*tr4 a b c d:=by
  simp only [tr4,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul]
  ring

theorem actual_treeK(k:ℕ)(z:ℝ)(hz:z≠0):
    treeK k z=(k:ℂ)*((k:ℂ)^2-1)/(24*(z:ℂ)^4):=by
  have H:=true_K_XZ k
  unfold treeK fieldX fieldZ K at *
  simp only [tr4_smul]
  rw [←mul_sub,H]
  field_simp [Complex.ofReal_ne_zero.mpr hz] <;> ring

def amputateK(k:ℕ)(z:ℝ):ℂ :=
  amputated (fieldX k z) (fieldZ k z) block-
    amputated (fieldX k z) (fieldZ k z) alternating
def commutedK(k:ℕ)(z:ℝ):ℂ :=
  commuted (fieldX k z) (fieldZ k z) block-
    commuted (fieldX k z) (fieldZ k z) alternating

theorem actual_amputateK(k:ℕ)(z:ℝ)(hz:z≠0):
    amputateK k z=4*(z:ℂ)^2*treeK k z:=by
  unfold amputateK
  rw [physical_amputation,actual_treeK k z hz]
  unfold fieldX fieldZ
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul,
    (quadratic_rotation k).1,cartan_square]
  field_simp [Complex.ofReal_ne_zero.mpr hz] <;> ring

theorem actual_commutedK(k:ℕ)(z:ℝ):
    commutedK k z=6*treeK k z:=physical_commutator _ _

#print axioms actual_treeK
#print axioms actual_amputateK
#print axioms actual_commutedK
end AdS5CFT4.Perturbative.DefectKonishi
