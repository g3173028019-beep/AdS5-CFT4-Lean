import Mathlib.Tactic
/-! # Literal rational partial fractions in squared radial variable
The four measured moment families (111,211,212,222) have only
simple and double poles. Define their explicit coefficients at
the three distinct negative squared distances. The polynomial
identities are checked by the kernel; nothing is evaluated by a
numerical CAS.
-/
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticZPartial
def sep(A B:ℝ):ℝ:=B-A
def c111(A B C:ℝ):ℝ:= -A/(sep A B*sep A C)
def e211(A B C:ℝ):ℝ:=A^2/(sep A B*sep A C)
def c211(A B C:ℝ):ℝ:= -2*A/(sep A B*sep A C)-e211 A B C*(1/sep A B+1/sep A C)
def s211(A B C:ℝ):ℝ:=A^2/(sep A B^2*sep A C)
def e212(A B C:ℝ):ℝ:=A^2/(sep A B*sep A C^2)
def c212(A B C:ℝ):ℝ:= -2*A/(sep A B*sep A C^2)-e212 A B C*(1/sep A B+2/sep A C)
def s212(A B C:ℝ):ℝ:=A^2/(sep A B^2*sep A C^2)
def e222(A B C:ℝ):ℝ:= -A^3/(sep A B^2*sep A C^2)
def c222(A B C:ℝ):ℝ:=3*A^2/(sep A B^2*sep A C^2)-e222 A B C*(2/sep A B+2/sep A C)

theorem frac111(w A B C:ℝ)(AB:A≠B)(AC:A≠C)(BC:B≠C)
    (WA:w+A≠0)(WB:w+B≠0)(WC:w+C≠0):
    w/((w+A)*(w+B)*(w+C))=c111 A B C/(w+A)+c111 B A C/(w+B)+c111 C A B/(w+C):=by
  unfold c111 sep
  field_simp [AB,AC,BC,sub_ne_zero.mpr AB,sub_ne_zero.mpr AB.symm,
    sub_ne_zero.mpr AC,sub_ne_zero.mpr AC.symm,sub_ne_zero.mpr BC,sub_ne_zero.mpr BC.symm,WA,WB,WC] <;>ring

theorem frac211(w A B C:ℝ)(AB:A≠B)(AC:A≠C)(BC:B≠C)
    (WA:w+A≠0)(WB:w+B≠0)(WC:w+C≠0):
    w^2/((w+A)^2*(w+B)*(w+C))=c211 A B C/(w+A)+e211 A B C/(w+A)^2+
      s211 B A C/(w+B)+s211 C A B/(w+C):=by
  unfold c211 e211 s211 sep
  field_simp [sub_ne_zero.mpr AB,sub_ne_zero.mpr AB.symm,sub_ne_zero.mpr AC,sub_ne_zero.mpr AC.symm,
    sub_ne_zero.mpr BC,sub_ne_zero.mpr BC.symm,WA,WB,WC] <;>ring

theorem frac212(w A B C:ℝ)(AB:A≠B)(AC:A≠C)(BC:B≠C)
    (WA:w+A≠0)(WB:w+B≠0)(WC:w+C≠0):
    w^2/((w+A)^2*(w+B)*(w+C)^2)=c212 A B C/(w+A)+e212 A B C/(w+A)^2+
      s212 B A C/(w+B)+c212 C B A/(w+C)+e212 C B A/(w+C)^2:=by
  unfold c212 e212 s212 sep
  field_simp [sub_ne_zero.mpr AB,sub_ne_zero.mpr AB.symm,sub_ne_zero.mpr AC,sub_ne_zero.mpr AC.symm,
    sub_ne_zero.mpr BC,sub_ne_zero.mpr BC.symm,WA,WB,WC] <;>ring

theorem frac222(w A B C:ℝ)(AB:A≠B)(AC:A≠C)(BC:B≠C)
    (WA:w+A≠0)(WB:w+B≠0)(WC:w+C≠0):
    w^3/((w+A)^2*(w+B)^2*(w+C)^2)=c222 A B C/(w+A)+e222 A B C/(w+A)^2+
      c222 B A C/(w+B)+e222 B A C/(w+B)^2+c222 C A B/(w+C)+e222 C A B/(w+C)^2:=by
  unfold c222 e222 sep
  field_simp [sub_ne_zero.mpr AB,sub_ne_zero.mpr AB.symm,sub_ne_zero.mpr AC,sub_ne_zero.mpr AC.symm,
    sub_ne_zero.mpr BC,sub_ne_zero.mpr BC.symm,WA,WB,WC] <;>ring
#print axioms frac111
#print axioms frac211
#print axioms frac212
#print axioms frac222
end AdS5CFT4.Localization.DefectQuarticZPartial
