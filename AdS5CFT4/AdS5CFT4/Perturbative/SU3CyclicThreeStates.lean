import AdS5CFT4.Perturbative.SU3WordRow

/-! A genuine small periodic trace sector containing the two
different holomorphic impurities: one X, one Y and two Z's.
Three cyclic orbits have two nonprotected combinations of
different flavor exchange parity, absent from a single flavor. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SU3Chain
open Matrix

def nearXY:Word:=[0,0,1,2]
def separatedXY:Word:=[0,1,0,2]
def nearYX:Word:=[0,0,2,1]

def cyclicRead(f:Word→ℂ):Prop:=∀a w,f (a::w)=f (w++[a])

theorem nearXY_row (f:Word→ℂ)(h:cyclicRead f):
    closedRow nearXY f=3*f nearXY-f nearYX-2*f separatedXY:=by
  unfold nearXY nearYX separatedXY
  simp [closedRow,openRow,seam]
  have E:f [2,0,1,0]=f [0,1,0,2]:=h 2 [0,1,0]
  rw [E]
  ring

theorem nearYX_row (f:Word→ℂ)(h:cyclicRead f):
    closedRow nearYX f=3*f nearYX-f nearXY-2*f separatedXY:=by
  unfold nearXY nearYX separatedXY
  simp [closedRow,openRow,seam]
  have E:f [0,2,0,1]=f [0,1,0,2]:=(h 0 [2,0,1]).trans (h 2 [0,1,0])
  have F:f [1,0,2,0]=f [0,2,0,1]:=h 1 [0,2,0]
  rw [F,E]
  ring

theorem separatedXY_row (f:Word→ℂ)(h:cyclicRead f):
    closedRow separatedXY f=4*f separatedXY-2*f nearXY-2*f nearYX:=by
  unfold nearXY nearYX separatedXY
  simp [closedRow,openRow,seam]
  have E:f [1,0,0,2]=f [0,0,2,1]:=h 1 [0,0,2]
  have F:f [0,1,2,0]=f [0,0,1,2]:=(h 0 [0,1,2]).symm
  have G:f [2,1,0,0]=f [0,0,2,1]:=(h 2 [1,0,0]).trans E
  rw [E,F,G]
  ring

theorem three_actual_eigenrows(f:Word→ℂ)(h:cyclicRead f):
    closedRow nearXY f+closedRow nearYX f+closedRow separatedXY f=0 ∧
    closedRow nearXY f-closedRow nearYX f=4*(f nearXY-f nearYX) ∧
    closedRow nearXY f+closedRow nearYX f-2*closedRow separatedXY f=
      6*(f nearXY+f nearYX-2*f separatedXY):=by
  rw [nearXY_row f h,nearYX_row f h,separatedXY_row f h]
  exact ⟨by ring,by ring,by ring⟩

variable {ι:Type*}[Fintype ι][DecidableEq ι]
def wordProduct (Y:Flavor→Matrix ι ι ℂ):Word→Matrix ι ι ℂ
  | []=>1
  | a::w=>Y a*wordProduct Y w

theorem product_append(Y:Flavor→Matrix ι ι ℂ)(p q:Word):
    wordProduct Y (p++q)=wordProduct Y p*wordProduct Y q:=by
  induction p with
  | nil=>simp [wordProduct]
  | cons a p ih=>simp [wordProduct,ih,Matrix.mul_assoc]

def traceRead(Y:Flavor→Matrix ι ι ℂ)(w:Word):ℂ:=(wordProduct Y w).trace

theorem trace_read_cyclic(Y:Flavor→Matrix ι ι ℂ):cyclicRead (traceRead Y):=by
  intro a w
  unfold traceRead
  rw [product_append,wordProduct,wordProduct,wordProduct,Matrix.mul_one,Matrix.trace_mul_comm]

theorem trace_sector (Y:Flavor→Matrix ι ι ℂ):
    closedRow nearXY (traceRead Y)-closedRow nearYX (traceRead Y)=
      4*(traceRead Y nearXY-traceRead Y nearYX) ∧
    closedRow nearXY (traceRead Y)+closedRow nearYX (traceRead Y)-2*closedRow separatedXY (traceRead Y)=
      6*(traceRead Y nearXY+traceRead Y nearYX-2*traceRead Y separatedXY):=
  (three_actual_eigenrows (traceRead Y) (trace_read_cyclic Y)).2

#print axioms trace_sector
end AdS5CFT4.Perturbative.SU3Chain
