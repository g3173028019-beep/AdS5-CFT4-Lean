import AdS5CFT4.SUSY.D3WilsonFermionGaugeFix
import AdS5CFT4.SUSY.HooftLineSpinAdSPowers
/-! Neutral sphere spinor spectrum for the resulting massless
Dirac on the equal-radius open AdS2×S2 metric. Reuse the
already verified curved S² spin connection/Jacobi equations
at flux p=0, not the charged 't Hooft scalar/Higgs contribution.
For each level we construct a paired local mode at k=0.
Global completeness and multiplicities as in source App.C
remain the sphere-harmonic input. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.WilsonFermion
open AdS5CFT4.SUSY.HooftLine
open HooftSpin
def ell(n:ℕ):ℝ:=n+1/2
def neutralF(n:ℕ):ℝ→ℝ:=spinMinusMode 0 0 n
def neutralG(n:ℕ)(x:ℝ):ℝ:=spinFirst (-1) 0 (1/2) (neutralF n) x/(n+1)
lemma neutral_j(n:ℕ):j (-1) 0 n=ell n:=by
 unfold j shell a b ell;norm_num <;> ring
lemma neutral_eigenvalue(n:ℕ):spinSq 0 (j (0-1) 0 n)=((n:ℝ)+1)^2:=by
 rw [show (0:ℤ)-1= -1 by norm_num,neutral_j,spinSq,ell];ring
theorem actual_neutral_pair(n:ℕ){x:ℝ}(h:0<x)(q:x<1):
 spinFirst (-1) 0 (1/2) (neutralF n) x=(n+1:ℝ)*neutralG n x ∧
 spinFirst 1 0 (1/2) (neutralG n) x= -(n+1:ℝ)*neutralF n x:=by
 have H:=actual_paired_minus 0 0 n h q (n+1:ℝ) (neutral_eigenvalue n).symm (by positivity)
 have E:neutralG n=(fun y=>spinFirst (-1) 0 (1/2) (spinMinusMode 0 0 n) y/((n:ℝ)+1)):=by
  funext y;simp [neutralG,neutralF]
 rw [E,neutralF]
 simpa using H
def openRadius(L u:ℝ):ℝ:=L*Real.sinh u
def physicalMass(L u:ℝ)(n:ℕ):ℝ:=(n+1:ℝ)/openRadius L u
theorem mass_radius{L u:ℝ}(hL:0<L)(hu:0<u)(n:ℕ):
 physicalMass L u n*openRadius L u=ell n+1/2:=by
 unfold physicalMass openRadius ell
 field_simp [(Real.sinh_pos_iff.mpr hu).ne',hL.ne'];ring
theorem neutral_powers(n:ℕ):
 spinExponent 0 0 n 1=ell n+1 ∧ spinExponent 0 0 n (-1)= -ell n:=by
 unfold spinExponent mRad
 rw [show (0:ℤ)-1= -1 by norm_num,neutral_j]
 constructor <;>ring
theorem larger_dimension{L u:ℝ}(hL:0<L)(hu:0<u)(n:ℕ):
 1/2+physicalMass L u n*openRadius L u=ell n+1:=by rw [mass_radius hL hu];ring
#print axioms actual_neutral_pair
#print axioms mass_radius
#print axioms neutral_powers
#print axioms larger_dimension
end AdS5CFT4.SUSY.IIBSpin.WilsonFermion
