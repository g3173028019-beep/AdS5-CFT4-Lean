import AdS5CFT4.Localization.MassBarnes
import AdS5CFT4.Localization.Center
/-! # Round S⁴ mass insertion, before averaging
This is the perturbative log determinant, with the U(1) neutral factor H(m)
appropriate to SU(N). Instantons are not set equal to this determinant. -/
open Real Filter Set Finset
noncomputable section
namespace AdS5CFT4.Localization.MassAction
open MassKernel

def gap {N} (s : ℝ) (x : cartan N) (i j : Fin N) := s*(x i-x j)
def L {N} (s : ℝ) (x : cartan N) (m : ℝ) :=
  ell m+∑ i,∑ j, (ell (gap s x i j)-ell (gap s x i j + m))
def L1 {N} (s : ℝ) (x : cartan N) (m : ℝ) :=
  slope m-∑ i,∑ j,slope (gap s x i j + m)
def L2 {N} (s : ℝ) (x : cartan N) (m : ℝ) :=
  -kernel m+∑ i,∑ j,kernel (gap s x i j + m)
def insert {N} (s : ℝ) (x : cartan N) := ∑ i,∑ j,kernel (gap s x i j)

theorem first {N} (s : ℝ) (x : cartan N) (m : ℝ) :
    HasDerivAt (L s x) (L1 s x m) m := by
  have H (i j : Fin N) := (ell_deriv (gap s x i j+m)).comp m ((hasDerivAt_id' m).const_add (gap s x i j))
  have D := (ell_deriv m).fun_add (HasDerivAt.fun_sum (u:=univ) (fun i _ ↦
    HasDerivAt.fun_sum (u:=univ) (fun j _ ↦ (H i j).const_sub (ell (gap s x i j)))))
  unfold L L1
  simpa [Function.comp_def,sub_eq_add_neg] using D

theorem second {N} (s : ℝ) (x : cartan N) (m : ℝ) :
    HasDerivAt (L1 s x) (L2 s x m) m := by
  have H (i j : Fin N) := (slope_deriv (gap s x i j+m)).comp m ((hasDerivAt_id' m).const_add (gap s x i j))
  have D := (slope_deriv m).fun_sub (HasDerivAt.fun_sum (u:=univ) (fun i _ ↦
    HasDerivAt.fun_sum (u:=univ) (fun j _ ↦ H i j)))
  unfold L1 L2
  simpa [Function.comp_def,sub_eq_add_neg] using D

@[simp] theorem L_zero {N} (s : ℝ) (x : cartan N) : L s x 0=0 := by simp [L]
@[simp] theorem L1_zero {N} (s : ℝ) (x : cartan N) : L1 s x 0=0 := by
  have O (i j : Fin N) : slope (gap s x j i)= -slope (gap s x i j) := by
    rw [←slope_odd];congr 1;unfold gap;ring
  have S : (∑ i,∑ j,slope (gap s x i j))= -(∑ i,∑ j,slope (gap s x i j)) := by
    calc _=∑ j,∑ i,slope (gap s x i j) := sum_comm
         _= _ := by rw [←sum_neg_distrib];apply sum_congr rfl;intro i _;rw [←sum_neg_distrib];exact sum_congr rfl (fun j _ ↦O i j)
  simp [L1,show (∑ i,∑ j,slope (gap s x i j))=0 by linarith]
@[simp] theorem L2_zero {N} (s : ℝ) (x : cartan N) : L2 s x 0=insert s x := by simp [L2,insert]
theorem tracefree {N} (s : ℝ) (x : cartan N) (m : ℝ) : L s (traceFree x) m=L s x m := by
  have G (i j : Fin N) : gap s (traceFree x) i j=gap s x i j := by unfold gap traceFree;ring
  simp [L,G]
theorem measurable_kernel : Measurable kernel := by
  have S : Measurable (deriv slope) := measurable_deriv _
  have T : Measurable (fun x ↦ -(deriv slope x)) := S.neg
  convert T using 1;funext x;rw [(slope_deriv x).deriv,neg_neg]
#print axioms second
#print axioms tracefree
end AdS5CFT4.Localization.MassAction
