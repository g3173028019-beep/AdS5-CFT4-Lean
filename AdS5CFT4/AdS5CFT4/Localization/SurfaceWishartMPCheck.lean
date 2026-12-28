import AdS5CFT4.Localization.SurfaceWishartLimit
import AdS5CFT4.Localization.SurfaceWishartMPDensity
import AdS5CFT4.Protected.PlanarTraceLimit
/-! Independent first two moment agreement with the actual MP density,
and exact finite-degree polynomial readout of all remaining moments.
The full Narayana enumeration of planar permutations remains a
separate combinatorial gap, not silently built into the density
or the Gaussian measurement. -/
noncomputable section
open Finset
open scoped Classical
namespace AdS5CFT4.Localization.SurfaceWishart
open AdS5CFT4.Protected ColorLoops Planar

lemma oneCycleCount(n:ℕ):cycles (1:Equiv.Perm (Fin n))=n:=(Planar.maximal_loops _).mpr rfl
lemma rot1:finRotate 1=(1:Equiv.Perm (Fin 1)):=by apply Equiv.ext;intro i;exact Subsingleton.elim _ _
theorem planar_first(α β:ℝ):planarMoment 1 α β=α*β:=by
  unfold planarMoment
  rw [sum_eq_single (1:Equiv.Perm (Fin 1))]
  · have R:rowPerm 1 (1:Equiv.Perm (Fin 1))=1:=by unfold rowPerm;rw [rot1,inv_one,mul_one]
    rw [R,oneCycleCount];norm_num
  · intro p _ P
    exfalso
    apply P
    apply Equiv.ext
    intro i
    exact Subsingleton.elim _ _
  · simp
lemma rot2_zero:finRotate 2 (0:Fin 2)=1:=by decide
lemma rot2_one:finRotate 2 (1:Fin 2)=0:=by decide
lemma rot2_inv:((finRotate 2)⁻¹:Equiv.Perm (Fin 2))=finRotate 2:=by ext i;fin_cases i <;> decide
lemma rot2_ne_one:finRotate 2≠(1:Equiv.Perm (Fin 2)):=by
  intro E
  have X:=congrArg (fun p:Equiv.Perm (Fin 2)↦p 0) E
  rw [rot2_zero] at X
  exact (by decide: (1:Fin 2)≠0) X
lemma perm2_cases(p:Equiv.Perm (Fin 2)):p=1∨p=finRotate 2:=by
  have H:p 0=0∨p 0=1:=by
    have V:(p 0).val=0∨(p 0).val=1:=by have L:=(p 0).isLt;omega
    rcases V with V|V
    · left;exact Fin.ext V
    · right;exact Fin.ext V
  have J:p 1=0∨p 1=1:=by
    have V:(p 1).val=0∨(p 1).val=1:=by have L:=(p 1).isLt;omega
    rcases V with V|V
    · left;exact Fin.ext V
    · right;exact Fin.ext V
  rcases H with A|A <;> rcases J with B|B
  · exact False.elim ((by decide:(0:Fin 2)≠1) (p.injective (A.trans B.symm)))
  · left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact A
    · exact B
  · right
    apply Equiv.ext
    intro i
    fin_cases i
    · change p 0=finRotate 2 0;rw [rot2_zero];exact A
    · change p 1=finRotate 2 1;rw [rot2_one];exact B
  · exact False.elim ((by decide:(0:Fin 2)≠1) (p.injective (A.trans B.symm)))
theorem planar_second(α β:ℝ):planarMoment 2 α β=α*β*(α+β):=by
  have U:(univ:Finset (Equiv.Perm (Fin 2)))={1,finRotate 2}:=by
    ext p
    simp [perm2_cases p]
  have C:cycles (finRotate 2)=1:=rotate_cycles (by decide)
  unfold planarMoment
  rw [U,sum_insert (by simpa [Ne.symm rot2_ne_one]),sum_singleton]
  have R:rowPerm 2 (1:Equiv.Perm (Fin 2))=finRotate 2:=by rw [rowPerm,one_mul,rot2_inv]
  have S:rowPerm 2 (finRotate 2)=1:=by simp [rowPerm]
  simp [oneCycleCount,R,S,C]
  ring
theorem first_second_match{α β:ℝ}(H:0<α)(K:0<β):
    planarMoment 1 α β=mpMoment α β 1 ∧ planarMoment 2 α β=mpMoment α β 2:=by
  rw [planar_first,planar_second,mp_first H K,mp_second H K]
  simp
#print axioms first_second_match
end AdS5CFT4.Localization.SurfaceWishart
