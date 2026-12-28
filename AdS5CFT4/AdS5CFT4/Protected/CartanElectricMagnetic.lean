import AdS5CFT4.Protected.CartanSphereCoframe
import AdS5CFT4.Protected.CartanRawField
/-! # Self-dual five-form gives the mixed Cartan source, not free Maxwell
On the 4-spatial × 2-angular chart the full unwarped F₅ ansatz at T=I
has exactly two coordinate five-form coefficients. Keeping both *before*
taking the alternating exterior derivative yields the sourced Maxwell equation.
A=0 at the bulk origin; dA and d(*dA) there are independently nonzero. -/
noncomputable section
namespace AdS5CFT4.Protected.CartanFlux
open Matrix BigOperators
abbrev Sheet:=Fin 6→ℝ
def extPoint (x:Sheet):Space:=![0,x 0,x 1,x 2,x 3]
/-- Evaluation of the oriented elementary five-form missing coordinate k
on the five spatial/hemisphere tangents missing coordinate i. -/
def minor5 (k i:Fin 6):ℝ:=(Matrix.of (fun a b:Fin 5=>if k.succAbove a=i.succAbove b then (1:ℝ) else 0)).det
lemma minor_delete (k i:Fin 6):minor5 k i=if i=k then 1 else 0:=by
  by_cases h:i=k
  · subst i;simp only [minor5,if_pos rfl,Fin.succAbove_right_inj]
    exact Matrix.det_one
  · rw [if_neg h];unfold minor5
    obtain ⟨b,hb⟩:∃ b:Fin 5,i.succAbove b=k:=by
      have R:=Fin.exists_iff_succAbove (P:=fun a:Fin 6=>a=k) i
      rcases R.mp ⟨k,rfl⟩ with z|z
      · exact (h z).elim
      · exact z
    apply Matrix.det_eq_zero_of_column_eq_zero b
    intro a;change (if k.succAbove a=i.succAbove b then (1:ℝ) else 0)=0
    rw [hb,if_neg (Fin.succAbove_ne _ _)]
def electricCoeff (P f q g:ℝ) (i:Fin 6) (x:Sheet):ℝ:=
  -g⁻¹^2*hodgeOn P f q 0 (extPoint x) 0 1 1*minor5 0 i
def magneticCoeff (P f q g:ℝ) (i:Fin 6) (x:Sheet):ℝ:=
  let p := x 4
  let z := x 5
  let s := north p z
  (-g⁻¹^3)*rawF P f q 1 (extPoint x) 1 2*
    sourceContraction unit34a unit34b (D4 (g*fieldA P f q 2 (extPoint x) 4*s))
      (dP (deriv (fun a=>north a z) p)) (dQ (deriv (fun a=>north p a) z)) (mu p z s)*minor5 2 i
lemma electric_read (P f q g:ℝ) (i:Fin 6) (x:Sheet):
    electricCoeff P f q g i x= -g⁻¹^2*(P*x 0)*minor5 0 i:=by
  rw [electricCoeff,(star_on_spatial ..).1];rfl
lemma magnetic_read {g:ℝ} (P f q:ℝ) (i:Fin 6) (x:Sheet) (hg:g≠0) (disk:(x 4)^2+(x 5)^2<1):
    magneticCoeff P f q g i x= -g⁻¹^2*(f*q*x 2)*minor5 2 i:=by
  unfold magneticCoeff
  dsimp only
  rw [real_patch disk,(literal_field ..).2.1]
  norm_num [fieldA,extPoint,wedgePair]
  field_simp <;> simp
def fullFive (P f q g:ℝ) (i:Fin 6) (x:Sheet):ℝ:=electricCoeff P f q g i x+magneticCoeff P f q g i x
def dFive (F:Fin 6→Sheet→ℝ) (x:Sheet):ℝ:=
  ∑ j:Fin 6,(-1:ℝ)^(j:ℕ)*deriv (fun r=>F j (Function.update x j r)) (x j)
lemma empty_slot (P f q g:ℝ) {i:Fin 6} (a:i≠0) (b:i≠2) (x:Sheet):fullFive P f q g i x=0:=by
  unfold fullFive electricCoeff magneticCoeff;simp [minor_delete,a,b]
lemma first_slot (P f q g:ℝ) (x:Sheet):fullFive P f q g 0 x= -g⁻¹^2*(P*x 0):=by
  rw [fullFive,electric_read];simp [magneticCoeff,minor_delete]
lemma third_slot {g:ℝ} (P f q:ℝ) (x:Sheet) (hg:g≠0) (disk:(x 4)^2+(x 5)^2<1):
    fullFive P f q g 2 x= -g⁻¹^2*(f*q*x 2):=by
  rw [fullFive,electric_read,magnetic_read P f q 2 x hg disk];simp [minor_delete]
theorem sourced_Bianchi {g:ℝ} (P f q:ℝ) (x:Sheet) (hg:g≠0) (disk:(x 4)^2+(x 5)^2<1):
    dFive (fullFive P f q g) x= -g⁻¹^2*(P+f*q):=by
  have E (r:ℝ):fullFive P f q g 0 (Function.update x 0 r)= -g⁻¹^2*(P*r):=by simp [first_slot]
  have M (r:ℝ):fullFive P f q g 2 (Function.update x 2 r)= -g⁻¹^2*(f*q*r):=by
    rw [third_slot P f q _ hg (by simpa [Function.update_apply] using disk)];simp
  unfold dFive
  simp only [Fin.sum_univ_succ];norm_num [empty_slot,deriv_const,E]
  simp_rw [M];norm_num;ring
theorem Maxwell_from_H5 {g:ℝ} (P f q:ℝ) (x:Sheet) (hg:g≠0) (disk:(x 4)^2+(x 5)^2<1):
    dFive (fullFive P f q g) x=0 ↔ P= -(f*q):=by
  rw [sourced_Bianchi P f q x hg disk];simp [hg,add_eq_zero_iff_eq_neg]
end AdS5CFT4.Protected.CartanFlux
#print axioms AdS5CFT4.Protected.CartanFlux.Maxwell_from_H5
