import AdS5CFT4.SUSY.FullMixedAngularMarkBridge
import AdS5CFT4.SUSY.HarmonicIntegratedCharges
/-! The parity-even assumption on a measured finite density is
automatic for an actual correctly graded occupation mark.
No artificial parity projection is imposed on its matrix. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarkedAngular
open FullMixed
open scoped Classical

def paritySign (b:Bool) : ℂ := if b then -1 else 1

lemma pair_parity_coord (o:HarmonicPair.Occ) :
    (HarmonicPair.basis.coord o).comp HarmonicPair.fermionParity=
      ((-1:ℂ)^o.2.card) • HarmonicPair.basis.coord o := by
  apply HarmonicPair.basis.ext
  intro t
  simp only [LinearMap.comp_apply,HarmonicPair.fermionParity_basis,map_smul,LinearMap.smul_apply,
    Module.Basis.coord_apply,Module.Basis.repr_self_apply]
  by_cases E:t=o <;> simp [E]

lemma vector_parity {K L:ℕ} (M:Mark K L) (u:LPair K L) :
    HarmonicPair.fermionParity (vector M u)=(-1:ℂ)^(M.read u).2.card • vector M u := by
  unfold vector
  rw [map_smul,HarmonicPair.fermionParity_basis,smul_smul,smul_smul,mul_comm]

lemma dual_parity {K L:ℕ} (M:Mark K L) (u:LPair K L) (x:HarmonicPair.PairFock) :
    dual M u (HarmonicPair.fermionParity x)=(-1:ℂ)^(M.read u).2.card*dual M u x := by
  have E:=LinearMap.congr_fun (pair_parity_coord (M.read u)) x
  change HarmonicPair.basis.coord (M.read u) (HarmonicPair.fermionParity x)=
    (-1:ℂ)^(M.read u).2.card • HarmonicPair.basis.coord (M.read u) x at E
  simp only [dual,LinearMap.smul_apply,smul_eq_mul]
  rw [E,smul_eq_mul]
  ring

theorem measured_density_even {K L:ℕ} (M:Mark K L)
    (P:∀u,(-1:ℂ)^(M.read u).2.card=paritySign (pairParity u)) :
    spinEven (fun u v=>matrixRead M HarmonicPair.integratedH u v) := by
  intro u v H
  have E:=congrArg (fun A:HarmonicPair.PairOp=>dual M u (A (vector M v))) HarmonicPair.integrated_fermionParity
  change dual M u (HarmonicPair.integratedH (HarmonicPair.fermionParity (vector M v)))=
    dual M u (HarmonicPair.fermionParity (HarmonicPair.integratedH (vector M v))) at E
  rw [vector_parity,map_smul,map_smul,dual_parity] at E
  simp only [P,smul_eq_mul] at E
  change dual M u (HarmonicPair.integratedH (vector M v))=0
  by_contra Q
  have R:=mul_right_cancel₀ Q E
  cases U:pairParity u <;> cases V:pairParity v <;> simp [U,V] at H <;> norm_num [U,V,paritySign] at R

theorem angular_graded_mark_Ward {K L N:ℕ} (M:Mark K L) (i j:HarmonicPair.SI)
    (g:Label K L→Label K L→ℂ)
    (PH:closed M HarmonicPair.integratedH) (PG:closed M (HarmonicPair.totalE i j))
    (Gread:matrixRead M (HarmonicPair.totalE i j)=pairGenerator g)
    (P:∀u,(-1:ℂ)^(M.read u).2.card=paritySign (pairParity u)) :
    comm (finiteLetterGenerator (N:=N) g) (Hlinear (matrixRead M HarmonicPair.integratedH))=0 :=
  angular_finite_color_Ward M i j g PH PG Gread (measured_density_even M P)

#print axioms measured_density_even
#print axioms angular_graded_mark_Ward
end AdS5CFT4.SUSY.MarkedAngular
