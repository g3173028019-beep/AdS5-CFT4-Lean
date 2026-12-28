import AdS5CFT4.Gauge.CenterSplit
import Mathlib.Data.Matrix.Basis

/-! # Independent finite-rank obstruction for the two-flavour quarter-BPS scalar
The determinant of the 2×2 colour-trace Gram tensor is a gauge-invariant
quartic with flavour GL₂ character det². At N=2 it is exactly a commutator
descendant; at every N≥3 it is nonzero on an explicit commuting traceless
pair. Thus the classical holomorphic chiral-ring diagnostic does not rely on
a chiral-algebra OPE table. No full interacting cohomology identification
is asserted. -/
noncomputable section
namespace AdS5CFT4.SUSY.QuarterColor
open AdS5CFT4.Gauge Matrix
open scoped Matrix

def trPair {N:ℕ} (Z W:Colour N ℂ) := (Z*W).trace
def quartic {N:ℕ} (Z W:Colour N ℂ) := trPair Z Z*trPair W W-(trPair Z W)^2

theorem flavor {N:ℕ} (Z W:Colour N ℂ) (a b c d:ℂ) :
    quartic (a • Z+b • W) (c • Z+d • W)=(a*d-b*c)^2*quartic Z W := by
  unfold quartic trPair
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,
    smul_eq_mul,Matrix.trace_mul_comm W Z]
  ring

theorem gauge_invariant {N:ℕ} (G T Z W:Colour N ℂ) (inv:T*G=1) :
    quartic (G*Z*T) (G*W*T)=quartic Z W := by
  have Q (A B:Colour N ℂ) : trPair (G*A*T) (G*B*T)=trPair A B := by
    unfold trPair
    rw [show (G*A*T)*(G*B*T)=G*(A*(T*G)*B)*T by noncomm_ring,inv,mul_one,
      Matrix.trace_mul_comm (G*(A*B)) T,← Matrix.mul_assoc,inv,one_mul]
  rw [quartic,Q,Q,Q];rfl

theorem two_colour_descendant (Z W:Colour 2 ℂ) (z:Z.trace=0) (w:W.trace=0) :
    (bracket Z W*bracket Z W).trace= -2*quartic Z W := by
  have zz:Z 1 1= -(Z 0 0) := by simpa only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,eq_neg_iff_add_eq_zero,add_comm] using z
  have ww:W 1 1= -(W 0 0) := by simpa only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,eq_neg_iff_add_eq_zero,add_comm] using w
  simp only [bracket,quartic,trPair,Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.mul_apply,Matrix.sub_apply,zz,ww]
  ring

theorem two_colour_flat (Z W:Colour 2 ℂ) (z:Z.trace=0) (w:W.trace=0) (flat:bracket Z W=0) :
    quartic Z W=0 := by
  have Q:=two_colour_descendant Z W z w;rw [flat,zero_mul,Matrix.trace_zero] at Q;linear_combination Q/2

def root {N:ℕ} (i j:Fin N) : Colour N ℂ := Matrix.single i i 1-Matrix.single j j 1

theorem two_roots {N:ℕ} {i j k:Fin N} (ij:i≠j) (ik:i≠k) (jk:j≠k) :
    (root i j).trace=0 ∧ (root j k).trace=0 ∧ bracket (root i j) (root j k)=0 ∧
      quartic (root i j) (root j k)=3 := by
  have pair (a b:Fin N) : trPair (Matrix.single a a 1) (Matrix.single b b 1)=if a=b then 1 else 0 := by
    by_cases e:a=b
    · subst b;simp [trPair]
    · rw [trPair,Matrix.single_mul_single_of_ne 1 a a b e 1,trace_zero,if_neg e]
  have mixed (a b c e:Fin N) : trPair (root a b) (root c e)=
      (if a=c then 1 else 0)-(if a=e then 1 else 0)-(if b=c then 1 else 0)+(if b=e then 1 else 0) := by
    unfold root;unfold trPair at *
    simp only [sub_mul,mul_sub,Matrix.trace_sub,pair];ring
  have commute (a b:Fin N) : (Matrix.single a a (1:ℂ))*(Matrix.single b b 1)=
      Matrix.single b b 1*Matrix.single a a 1 := by
    by_cases e:a=b
    · rw [e]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ e,Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm e)]
  refine ⟨by simp [root],by simp [root],?_,?_⟩
  · unfold bracket root
    simp only [sub_mul,mul_sub,commute i j,commute i k,commute j k]; noncomm_ring
  · rw [quartic,mixed,mixed,mixed]
    norm_num [ij,ik,jk,ij.symm,ik.symm,jk.symm]

theorem three_or_more {N:ℕ} (N3:3≤N) : ∃Z W:Colour N ℂ,
    Z.trace=0 ∧ W.trace=0 ∧ bracket Z W=0 ∧ quartic Z W=3 := by
  let i:Fin N:=⟨0,by omega⟩;let j:Fin N:=⟨1,by omega⟩;let k:Fin N:=⟨2,by omega⟩
  exact ⟨root i j,root j k,two_roots (by simp [i,j,Fin.ext_iff]) (by simp [i,k,Fin.ext_iff]) (by simp [j,k,Fin.ext_iff])⟩

#print axioms flavor
#print axioms two_colour_descendant
#print axioms three_or_more
end AdS5CFT4.SUSY.QuarterColor
