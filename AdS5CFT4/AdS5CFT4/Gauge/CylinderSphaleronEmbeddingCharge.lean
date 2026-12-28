import AdS5CFT4.Gauge.CylinderSphaleronEmbeddingAction
/-! The literal alternating Chern–Simons wedge for the actual
finite-d matrices (the cubic is the sum of A_i[A_j,A_k]
over positive cycles). Identity of the topological normalization
with the energy Dynkin index; no claim of the full SU(d) barrier
minimizer or quantum tunnelling rate. -/
noncomputable section
namespace AdS5CFT4.Gauge.CylinderSphaleron.Embedding
open Matrix Complex Real
open scoped Matrix
abbrev br{d:ℕ}(A B:M d):M d:=AdS5CFT4.Localization.RankJumpNahm.comm A B
def aa(d:ℕ)(R f:ℝ)(i:Fin 3):M d:=(-Complex.I) • gaugeField d R f i
def csQuad(d:ℕ)(R f:ℝ):ℂ:=
   ∑i:Fin 3,(aa d R f i*(((2/R:ℝ):ℂ) • aa d R f i)).trace
def csCube(d:ℕ)(R f:ℝ):ℂ:=
   ∑i:Fin 3,(aa d R f i*br (aa d R f (cyc1 i)) (aa d R f (cyc2 i))).trace
theorem anti_read(d:ℕ)(R f:ℝ)(i:Fin 3):aa d R f i=(Complex.I*((f/R:ℝ):ℂ)) • J d i:=by
  unfold aa gaugeField
  rw [smul_smul]
  push_cast
  congr 1
  ring
private theorem raw_quad(d:ℕ)(R f:ℝ)(i:Fin 3):
    (aa d R f i*(((2/R:ℝ):ℂ) • aa d R f i)).trace=
        ((-4*index d*f^2/R^3:ℝ):ℂ):=by
  rw [anti_read,smul_smul,smul_mul_smul,Matrix.trace_smul,trace_square]
  simp only [smul_eq_mul]
  push_cast
  ring_nf <;>simp [Complex.I_sq] <;>ring
private theorem raw_cube(d:ℕ)(R f:ℝ)(i:Fin 3):
    (aa d R f i*br (aa d R f (cyc1 i)) (aa d R f (cyc2 i))).trace=
        ((4*index d*f^3/R^3:ℝ):ℂ):=by
  simp_rw [anti_read]
  unfold br AdS5CFT4.Localization.RankJumpNahm.comm
  rw [smul_mul_smul,smul_mul_smul,←smul_sub]
  change (_*(_ • AdS5CFT4.Localization.RankJumpNahm.comm (J d (cyc1 i)) (J d (cyc2 i)))).trace=_
  rw [comm_cycle,smul_smul,smul_mul_smul,Matrix.trace_smul,trace_square]
  simp only [smul_eq_mul]
  push_cast
  ring_nf <;>simp [Complex.I_sq] <;>ring
theorem embedded_quad(d:ℕ)(R f:ℝ):
    csQuad d R f=((-12*index d*f^2/R^3:ℝ):ℂ):=by
  unfold csQuad
  simp_rw [raw_quad]
  rw [←Complex.ofReal_sum]
  push_cast
  simp [Fin.sum_univ_three]
  ring
theorem embedded_cube(d:ℕ)(R f:ℝ):
    csCube d R f=((12*index d*f^3/R^3:ℝ):ℂ):=by
  unfold csCube
  simp_rw [raw_cube]
  rw [←Complex.ofReal_sum]
  push_cast
  simp [Fin.sum_univ_three]
  ring
def embeddedCS(d:ℕ)(R f:ℝ):ℝ:=
    -spatialVolume R/(8*π^2)*(csQuad d R f+2*csCube d R f/3).re
theorem embedded_CS(d:ℕ)(R f:ℝ)(hr:R≠0):
    embeddedCS d R f=index d*Ncs f:=by
  unfold embeddedCS spatialVolume Ncs
  rw [embedded_quad,embedded_cube]
  norm_num [Complex.add_re,Complex.mul_re,Complex.div_re]
  simp only [←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]
  field_simp [hr,pi_ne_zero] <;>ring
theorem two_flat_CS(d:ℕ)(R:ℝ)(hr:R≠0):
    embeddedCS d R 0=0∧embeddedCS d R 1=index d:=by
  rw [embedded_CS d R 0 hr,embedded_CS d R 1 hr]
  norm_num [Ncs]
theorem integer_index(d:ℕ):index d=((d+1).choose 3:ℝ):=by
  cases d with
  | zero=>norm_num [index, Nat.choose_eq_zero_of_lt (by decide:1<3)]
  | succ d=>
    have H:=Nat.descFactorial_eq_factorial_mul_choose (d+2) 3
    have A:(d+2).descFactorial 3=(d+2)*(d+1)*d:=by
      change (d+2-2)*((d+2-1)*((d+2-0)*1))=_
      rw [show d+2-2=d by omega,show d+2-1=d+1 by omega,Nat.sub_zero,mul_one]
      ring
    rw [A] at H
    norm_num [Nat.factorial] at H
    have H' : ((d:ℝ)+2)*((d:ℝ)+1)*(d:ℝ)=6*((d+2).choose 3:ℝ):=by
      exact_mod_cast H
    unfold index
    push_cast
    linear_combination H'/6
#print axioms integer_index
#print axioms embedded_CS
#print axioms two_flat_CS
end AdS5CFT4.Gauge.CylinderSphaleron.Embedding
