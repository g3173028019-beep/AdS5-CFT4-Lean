import AdS5CFT4.Localization.MagneticChiralOrbit
import AdS5CFT4.Localization.ChiralQuadratic
/-! Selected traceless SU(2) charge-two operator. Independently
identify its sphere normal-order subtraction Q−3 with a fixed
linear combination of the two genuine degree-two excited Hermite
Slater waves. The same polynomial identity holds at complex pole
coordinates, not only on the real electric Cartan. -/
open Polynomial Matrix Complex Finset
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.MagneticChiral
open SelectedMagnetic MagneticHermite ChiralSlater
def rowOcc:Fin 2→ℕ:=![0,3]
def columnOcc:Fin 2→ℕ:=![1,2]
def cg(B:cartan 2)(z:ℂ)(x:cartan 2):ℂ:=
  ((x 1:ℂ)+z*(B 1:ℂ))-((x 0:ℂ)+z*(B 0:ℂ))
lemma H0:MagneticHermite.H 0=1:=by simp [MagneticHermite.H]
lemma H1real:hermiteR 1=X:=by rw [hermiteR_raise];simp
lemma H2real:hermiteR 2=X^2-1:=by rw [hermiteR_raise,H1real];simp;ring
lemma H3real:hermiteR 3=X^3-3*X:=by
  rw [hermiteR_raise,hermiteR_lower,H1real,H2real]
  simp only [Nat.cast_add,Nat.cast_one,map_add,map_one]
  ring
lemma H1:MagneticHermite.H 1=X:=by simp [MagneticHermite.H,H1real]
lemma H2:MagneticHermite.H 2=X^2-1:=by simp [MagneticHermite.H,H2real]
lemma H3:MagneticHermite.H 3=X^3-3*X:=by simp [MagneticHermite.H,H3real]
theorem charge2_polynomial(B:cartan 2)(z:ℂ)(x:cartan 2):
    (1/2:ℂ)*A rowOcc B z x-(3/2:ℂ)*A columnOcc B z x=
      (cg B z x^2/2-3)*A (vacOcc 2) B z x:=by
  simp [A,slaterC,shift,Matrix.det_fin_two,rowOcc,columnOcc,vacOcc,cg,H0,H1,H2,H3]
  ring

lemma Q_gap(x:cartan 2):ChiralQuadratic.Q x=(x 1-x 0)^2/2:=by
  unfold ChiralQuadratic.Q
  rw [Fin.sum_univ_two]
  simp [traceFree,Fin.sum_univ_two]
  ring

lemma real_combo(x:cartan 2):
    (1/2:ℝ)*S (wave rowOcc) x-(3/2:ℝ)*S (wave columnOcc) x=
      (ChiralQuadratic.Q x-3)*S (ground 2) x:=by
  have E:=charge2_polynomial (0:cartan 2) ((0:ℝ):ℂ) x
  rw [real_shift rowOcc,real_shift columnOcc,real_shift (vacOcc 2)] at E
  simp only [zero_mul,Pi.zero_apply,Complex.ofReal_zero,add_zero] at E
  have Z:(fun _ : Fin 2↦(0:ℝ))=(0:cartan 2):=rfl
  rw [Z,add_zero] at E
  rw [Q_gap]
  unfold cg at E
  simp only [zero_mul,add_zero,Pi.zero_apply] at E
  apply Complex.ofReal_injective
  push_cast
  exact E
theorem row_grade:(∑i:Fin 2,rowOcc i)=(∑i:Fin 2,i.val)+2:=by decide
theorem column_grade:(∑i:Fin 2,columnOcc i)=(∑i:Fin 2,i.val)+2:=by decide
#print axioms charge2_polynomial
#print axioms real_combo
end AdS5CFT4.Localization.MagneticChiral
