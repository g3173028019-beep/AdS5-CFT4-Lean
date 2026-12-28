import AdS5CFT4.Localization.BFHeisenberg
import AdS5CFT4.Localization.LineGlobalClassification
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! # Independent actual finite-color gauge baryon and center screening
The N-index epsilon contraction is the determinant of a matrix of
N fundamental color columns. Its gauge transformation and center
phase are calculated at finite N. The center screening rule is
a charge-selection statement, not the dynamical existence of an
interacting baryon state of local adjoint SYM without external
fundamental sources. The bulk N-F1 tadpole is independent.
-/
open ZMod Matrix AddChar Complex
noncomputable section
namespace AdS5CFT4.Localization.BaryonCenter
variable {N:ℕ}[NeZero N]
abbrev Color(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
def contraction(M:Color N):ℂ:=M.det
theorem gauge (U M:Color N)(H:U.det=1):contraction (U*M)=contraction M:=by unfold contraction;rw [Matrix.det_mul,H,one_mul]
theorem actual_nonzero:contraction (1:Color N)=1:=Matrix.det_one
theorem char_power(m:ℕ):(stdAddChar (1:ZMod N))^m=stdAddChar (m:ZMod N):=by
  rw [←map_nsmul_eq_pow,nsmul_eq_mul,mul_one]
theorem neutral(m:ℕ):(stdAddChar (1:ZMod N))^m=1↔N∣m:=by
  rw [char_power,←(stdAddChar (N:=N)).map_zero_eq_one,injective_stdAddChar.eq_iff]
  constructor
  · exact LineGlobalClassification.natDvd
  · rintro ⟨d,rfl⟩;rw [Nat.cast_mul,ZMod.natCast_self,zero_mul]
theorem baryon_center (M:Color N):contraction ((stdAddChar (1:ZMod N))•M)=contraction M:=by
  unfold contraction;rw [Matrix.det_smul,Fintype.card_fin,(neutral N).2 (dvd_refl _),one_mul]
#print axioms gauge
#print axioms neutral
#print axioms baryon_center
end AdS5CFT4.Localization.BaryonCenter
