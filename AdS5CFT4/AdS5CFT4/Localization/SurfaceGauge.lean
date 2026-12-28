import Mathlib
/-! # Gukov--Witten defect in four-dimensional Yang--Mills
The definition is by singular field boundary conditions, not a local
operator or a sourced abelian gauge potential on the whole plane.  This
file treats the U(N) Levi-sector background on the punctured plane. -/
open Real Complex Matrix Finset
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.SurfaceGauge
variable {m:ℕ} (n:Fin m→ℕ)
abbrev Slot:=Σ i:Fin m, Fin (n i)
abbrev Mat:=Matrix (Slot n) (Slot n) ℂ
def monodromy (α:Fin m→ℝ):Mat n:=diagonal (fun i ↦Complex.exp (2*π*α i.1*I))
def transport (α:Fin m→ℝ) (t:ℝ):Mat n:=diagonal (fun i ↦Complex.exp ((t:ℂ)*α i.1*I))
theorem parallel (α:Fin m→ℝ) (i j:Slot n) (t:ℝ):
    HasDerivAt (fun h:ℝ ↦transport n α h i j) ((α i.1*I)*transport n α t i j) t := by
  classical
  by_cases H:i=j
  · subst j;simp only [transport,diagonal_apply_eq]
    convert (((Complex.ofRealCLM.hasFDerivAt.hasDerivAt.mul_const (α i.1:ℂ)).mul_const I).cexp) using 1 <;>simp <;>ring
  · simpa [transport,diagonal_apply_ne _ H] using hasDerivAt_const t (0:ℂ)
theorem holonomy (α:Fin m→ℝ):transport n α (2*π)=monodromy n α := by
  unfold transport monodromy;push_cast;rfl
def residue (b:Fin m→ℂ) : Mat n:=diagonal (fun i ↦b i.1)
def phi (b:Fin m→ℂ) (z:ℂ):Mat n:=diagonal (fun i ↦b i.1/((√2:ℝ)*z))
theorem scalar (b:Fin m→ℂ) {z:ℂ} (Z:z≠0) (i:Slot n):
    HasDerivAt (fun z:ℂ ↦phi n b z i i) (-(b i.1)/((√2:ℝ)*z^2)) z := by
  simp only [phi,diagonal_apply_eq]
  have S:(↑(√2:ℝ):ℂ)≠0:=by exact_mod_cast (show (√2:ℝ)≠0 by positivity)
  convert (hasDerivAt_const z (b i.1)).fun_div ((hasDerivAt_id' z).const_mul (↑(√2:ℝ):ℂ)) (mul_ne_zero S Z) using 1
  simp only [mul_one,zero_mul,zero_sub];field_simp [S,Z] <;>ring
/-- Exactly those gauge transformations that mix equal residue blocks commute
with the scalar residue. Distinct complex residues give the usual Levi blocks;
for coincident residues the holonomies can refine the grouping. -/
theorem stabilizer (b:Fin m→ℂ) (U:Mat n):
    Commute (residue n b) U ↔∀i j:Slot n,b i.1≠b j.1→U i j=0 := by
  classical
  change (residue n b)*U=U*(residue n b) ↔_
  constructor
  · intro H i j ne;have E:=congrArg (fun M:Mat n ↦M i j) H
    simp only [residue,diagonal_mul,mul_diagonal] at E
    exact (mul_eq_zero.mp (show (b i.1-b j.1)*U i j=0 by linear_combination E)).resolve_left (sub_ne_zero.mpr ne)
  · intro H;ext i j;simp only [residue,diagonal_mul,mul_diagonal]
    by_cases E:b i.1=b j.1
    · rw [E,mul_comm]
    · simp [H i j E]
theorem chiral (b:Fin m→ℂ) (z:ℂ) (J:ℕ):
    Matrix.trace ((phi n b z)^J)=∑i:Fin m,(n i:ℂ)*(b i/((√2:ℝ)*z))^J := by
  classical
  simp [phi,Matrix.diagonal_pow,Matrix.trace,Fintype.sum_sigma]
#print axioms parallel
#print axioms stabilizer
#print axioms chiral
end AdS5CFT4.Localization.SurfaceGauge


