import AdS5CFT4.Gauge.IIBShearReflection
import AdS5CFT4.Gauge.IIBShearEuler
/-! # Compatibility of the arbitrary four-index and sectional Weyl maps
Only the zero-clock slice is diagonal. The equality below ensures that
the value on that slice is exactly the independently varied action. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open AdS5CFT4.Localization BlackStringCartan BlackR4Contraction Finset
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
theorem Ric4_diagonal (k:Weight ι ℝ) (z:∀i,k i i=0) (a b:ι):Ric4 (diagonal k) a b=if a=b then Ric k a else 0:=by
  have e (j:ι):diagonal k a j b j=if a=b then k a j else 0:=by
    by_cases h:a=b
    · subst b;by_cases g:a=j <;>simp [diagonal,g,z]
    · by_cases g:a=j <;>simp [diagonal,h,g,z] <;>aesop
  unfold Ric4;simp_rw [e];by_cases h:a=b <;>simp [h,Ric]
theorem scalar4_diagonal (k:Weight ι ℝ) (z:∀i,k i i=0):scalar4 (diagonal k)=Sc k:=by
  unfold Sc scalar4;simp only [Ric4_diagonal _ z,if_true]
def shEntry (d:ℝ) (k:Weight ι ℝ) (a:ι):=(Ric k a-Sc k/(2*(d-1)))/(d-2)
theorem sch4_diagonal (d:ℝ) (k:Weight ι ℝ) (z:∀i,k i i=0) (a b:ι):
    sch4 d (diagonal k) a b=if a=b then shEntry d k a else 0:=by
  unfold sch4;rw [Ric4_diagonal _ z,scalar4_diagonal _ z];by_cases h:a=b <;>simp [shEntry,h]
theorem weyl4_diagonal (d:ℝ) (k:Weight ι ℝ) (z:∀i,k i i=0):Weyl4 d (diagonal k)=diagonal (weyl d k):=by
  funext a b c e;unfold Weyl4;simp_rw [sch4_diagonal d k z]
  by_cases ac:a=c <;>by_cases be:b=e <;>by_cases ae:a=e <;>by_cases bc:b=c
  all_goals try subst_vars
  all_goals simp_all [diagonal,weyl,shEntry,div_eq_mul_inv,mul_inv_rev] <;>ring
#print axioms weyl4_diagonal
end AdS5CFT4.Gauge.IIBShear
