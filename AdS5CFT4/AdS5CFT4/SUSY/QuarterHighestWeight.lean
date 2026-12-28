import AdS5CFT4.SUSY.QuarterOneLoop
import AdS5CFT4.SUSY.ProtectedCentralBound
import AdS5CFT4.SUSY.KleinBivectors

/-! # Identify the actual one-loop kernel with the [2,0,2] highest-weight sector
Choose the adjacent bivectors e₀∧e₁ and e₀∧e₂ of the complex scalar six.
Under the entire upper triangular subgroup their quartic is multiplied by
g₀₀⁴g₁₁²g₂₂², hence all raising unipotents fix it and its three simple
coroot charges are (2,0,2). The same SU(2) rank null appears in the protected
Ward readout, conditionally on its stated short-sector input. -/
noncomputable section
namespace AdS5CFT4.SUSY.QuarterColor
open AdS5CFT4.Gauge AdS5CFT4.Perturbative AdS5CFT4.SUSY.CurrentWard Matrix Finset
open scoped Matrix

theorem mixed_bracket {N:ℕ} (Z W:Colour N ℂ) (a b c d:ℂ) :
    bracket (a • Z+b • W) (c • Z+d • W)=(a*d-b*c) • bracket Z W := by
  unfold bracket
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_sub,sub_smul]
  module

theorem corrected_flavor {N:ℕ} (Z W:Colour N ℂ) (a b c d:ℂ) :
    readAt (a • Z+b • W) (c • Z+d • W) (corrected N)=
      (a*d-b*c)^2*readAt Z W (corrected N) := by
  rw [eval_corrected,eval_corrected,flavor,mixed_bracket]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul];ring

abbrev SixField (N:ℕ) := Fin 4 → Fin 4 → Colour N ℂ
def rotated {N:ℕ} (φ:SixField N) (g:Matrix (Fin 4) (Fin 4) ℂ) (i j:Fin 4) :=
  ∑ a:Fin 4, ∑ b:Fin 4,(g a i*g b j) • φ a b
def topCharacter (g:Matrix (Fin 4) (Fin 4) ℂ) := (g 0 0)^4*(g 1 1)^2*(g 2 2)^2

theorem highest {N:ℕ} (φ:SixField N) (sk:φ 0 0=0) (g:Matrix (Fin 4) (Fin 4) ℂ)
    (tri : ∀ i j : Fin 4, j < i → g i j = 0) :
    readAt (rotated φ g 0 1) (rotated φ g 0 2) (corrected N)=
      topCharacter g*readAt (φ 0 1) (φ 0 2) (corrected N) := by
  have X:rotated φ g 0 1=(g 0 0*g 1 1) • φ 0 1+(0:ℂ) • φ 0 2 := by
    simp [rotated,Fin.sum_univ_four,sk,tri 1 0 (by decide),tri 2 0 (by decide),tri 3 0 (by decide),
      tri 2 1 (by decide),tri 3 1 (by decide)]
  have W:rotated φ g 0 2=(g 0 0*g 1 2) • φ 0 1+(g 0 0*g 2 2) • φ 0 2 := by
    simp [rotated,Fin.sum_univ_four,sk,tri 1 0 (by decide),tri 2 0 (by decide),tri 3 0 (by decide),
      tri 3 2 (by decide)]
  rw [X,W,corrected_flavor];unfold topCharacter;ring

theorem coroot_character {t:ℂ} (tn:t≠0) :
    topCharacter (Matrix.diagonal ![t,t⁻¹,1,1])=t^2 ∧
    topCharacter (Matrix.diagonal ![1,t,t⁻¹,1])=1 ∧
    topCharacter (Matrix.diagonal ![1,1,t,t⁻¹])=t^2 := by
  constructor
  · simp [topCharacter];field_simp [tn]
  · constructor <;> simp [topCharacter] <;> field_simp [tn]

/-- Independent consistency, not equality of two differently normalized
objects: on the same finite rank, the chiral projected coefficient vanishes
iff the one-loop [2,0,2] polynomial vanishes on *all* traceless inputs. -/
theorem coefficient_null_iff {N:ℕ} (N2:2≤N) {T B P:ℂ}
    (D:LowBranch (4/(AdS5CFT4.Gauge.Anomaly.adjointDim N:ℂ)) T 0 B P) :
    B=0 ↔ ∀Z W:Colour N ℂ,Z.trace=0 → W.trace=0 → readAt Z W (corrected N)=0 := by
  rw [(su_quarter N2 D).2]
  constructor
  · rintro rfl;exact kernel_null_at_two
  · intro all
    by_contra bad
    have N3:3≤N := by omega
    obtain ⟨_,_,Z,W,hz,hw,_,probe⟩:=nonzero_protected_candidate N3
    rw [all Z W hz hw] at probe
    have nz:(N:ℂ)≠0 := by exact_mod_cast (show N≠0 by omega)
    exact (mul_ne_zero (by norm_num) nz) probe.symm

#print axioms highest
#print axioms coefficient_null_iff
end AdS5CFT4.SUSY.QuarterColor
