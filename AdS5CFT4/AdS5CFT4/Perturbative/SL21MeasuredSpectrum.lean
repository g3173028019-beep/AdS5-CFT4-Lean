import AdS5CFT4.Perturbative.SL21PhysicalGram

/-! Physical finite two-site matrix extracted from the original
harmonic action, actual measured Gram, and independent spectrum.
The coefficient vector ordering is (s,t)=00,01,10,11 with
the canonical c₂-first exterior ordering. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HarmonicCut.SL21
open Complex Matrix Finset HarmonicCut

def label(i:Fin 4):Bool×Bool:= ![(false,false),(false,true),(true,false),(true,true)] i
def node(i:Fin 4):Graded:=basisState (label i).1 (label i).2
def inputWord(i:Fin 4):List Leg:=basisWord (label i).1 (label i).2

def coeffMatrix:Matrix (Fin 4) (Fin 4) ℂ:=fun i j=>
  entry (label j).1 (label j).2 (label i).1 (label i).2

def synth(v:Fin 4→ℂ):Graded:=∑i,v i • node i
def physicalAction(v:Fin 4→ℂ):Graded:=∑i,v i • action (inputWord i)

theorem measured_column(j:Fin 4):
    action (inputWord j)=∑i:Fin 4,coeffMatrix i j • node i:=by
  unfold inputWord
  rw [expansion]
  simp [coeffMatrix,node,label,Fin.sum_univ_succ]
  abel

theorem actual_matrix_action(v:Fin 4→ℂ):
    physicalAction v=synth (coeffMatrix.mulVec v):=by
  unfold physicalAction synth
  simp_rw [measured_column,Finset.smul_sum,smul_smul,Matrix.mulVec,dotProduct,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (v j)]

def actualMatrix:Matrix (Fin 4) (Fin 4) ℂ:=
  !![2,-1,1,0;-1/2,3/2,1/2,1/2;1/2,1/2,3/2,-1/2;0,1,-1,2]

theorem matrix_readout:coeffMatrix=actualMatrix:=by
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [coeffMatrix,actual_table,tableRat,label,actualMatrix]

def metric:Matrix (Fin 4) (Fin 4) ℂ:=fun i j=>
  pairGram (label i).1 (label i).2 (label j).1 (label j).2

theorem physical_metric:metric=!![1,0,0,0;0,2,0,0;0,0,2,0;0,0,0,1]:=by
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [metric,measured_gram,gramDiag,label]

theorem measured_self_adjoint:coeffMatrix.conjTranspose*metric=metric*coeffMatrix:=by
  rw [matrix_readout,physical_metric]
  ext i j
  have E2:(starRingEnd ℂ) 2=2:=map_ofNat _ _
  have E3:(starRingEnd ℂ) 3=3:=map_ofNat _ _
  fin_cases i <;>fin_cases j <;>norm_num [actualMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,E2,E3]

def vProtected:Fin 4→ℂ:=![1,1,-1,-1]
def vDescendant:Fin 4→ℂ:=![1,1,1,1]
def vPrimary2:Fin 4→ℂ:=![-2,1,1,-2]
def vPrimary3:Fin 4→ℂ:=![2,-1,1,-2]

theorem vector_spectrum:
    coeffMatrix.mulVec vProtected=0 ∧
    coeffMatrix.mulVec vDescendant=(2:ℂ) • vDescendant ∧
    coeffMatrix.mulVec vPrimary2=(2:ℂ) • vPrimary2 ∧
    coeffMatrix.mulVec vPrimary3=(3:ℂ) • vPrimary3:=by
  rw [matrix_readout]
  refine ⟨?_,?_,?_,?_⟩ <;>funext i <;>fin_cases i <;>
    norm_num [actualMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,vProtected,
      vDescendant,vPrimary2,vPrimary3,Pi.smul_apply,smul_eq_mul]

theorem actual_spectrum:
    physicalAction vProtected=0 ∧
    physicalAction vDescendant=(2:ℂ) • synth vDescendant ∧
    physicalAction vPrimary2=(2:ℂ) • synth vPrimary2 ∧
    physicalAction vPrimary3=(3:ℂ) • synth vPrimary3:=by
  obtain ⟨A,B,C,D⟩:=vector_spectrum
  rw [actual_matrix_action,A,actual_matrix_action,B,actual_matrix_action,C,actual_matrix_action,D]
  simp [synth,Pi.smul_apply,smul_smul,Finset.smul_sum]

theorem independent_spectrum(a b c d:ℂ)
    (H:a • vProtected+b • vDescendant+c • vPrimary2+d • vPrimary3=0):
    a=0∧b=0∧c=0∧d=0:=by
  have E0:=congrArg (fun w:Fin 4→ℂ=>w 0) H
  have E1:=congrArg (fun w:Fin 4→ℂ=>w 1) H
  have E2:=congrArg (fun w:Fin 4→ℂ=>w 2) H
  have E3:=congrArg (fun w:Fin 4→ℂ=>w 3) H
  norm_num [vProtected,vDescendant,vPrimary2,vPrimary3,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at E0 E1 E2 E3
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (E0+2*E1-2*E2-E3)/6
  · linear_combination (E0+2*E1+2*E2+E3)/6
  · linear_combination (-E0+E1+E2-E3)/6
  · linear_combination (E0-E1+E2-E3)/6

#print axioms actual_matrix_action
#print axioms measured_self_adjoint
#print axioms actual_spectrum
#print axioms independent_spectrum
end AdS5CFT4.Perturbative.HarmonicCut.SL21
