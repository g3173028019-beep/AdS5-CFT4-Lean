import AdS5CFT4.SUSY.BMNCohomologyReadout
/-! Sparse integer certificate for the projected φ²ψ⁵f⁰ coefficient.
The 23 rows were sought by exact rational elimination, but are
verified here purely by Lean's ordinary decidable integer/list
normalization. No theorem about physics follows from these data
alone: the actual coefficient-readout soundness is proved separately.
The key uses literal scalar monomial exponent lists and ordered
exterior probe lists. -/
namespace AdS5CFT4.SUSY.BMNCohomology
structure WTerm where
 sign:ℤ
 bos:List Slot
 odd:List Slot
deriving DecidableEq
def witness:List WTerm:=
 [⟨1,[0,0],[0,1,2,4,7]⟩,⟨-1,[0,1],[0,1,2,3,7]⟩,
  ⟨1,[0,4],[1,2,3,4,6]⟩,⟨1,[0,5],[0,1,3,4,7]⟩,
  ⟨1,[0,6],[1,2,4,6,7]⟩,⟨1,[0,7],[0,2,4,6,7]⟩,
  ⟨-1,[0,7],[1,2,3,6,7]⟩,⟨-1,[1,1],[0,1,2,3,6]⟩,
  ⟨1,[1,3],[1,2,3,4,6]⟩,⟨-2,[1,4],[0,1,3,5,6]⟩,
  ⟨1,[1,4],[0,2,3,4,6]⟩,⟨-2,[1,6],[0,1,5,6,7]⟩,
  ⟨1,[1,6],[0,2,4,6,7]⟩,⟨-1,[1,7],[0,2,3,6,7]⟩,
  ⟨1,[1,8],[0,1,3,6,7]⟩,⟨1,[2,4],[0,1,3,4,6]⟩,
  ⟨1,[2,6],[0,1,4,6,7]⟩,⟨1,[3,3],[1,3,4,5,7]⟩,
  ⟨-2,[3,4],[1,3,4,5,6]⟩,⟨2,[3,6],[1,4,5,6,7]⟩,
  ⟨-1,[3,7],[1,3,5,6,7]⟩,⟨1,[3,8],[1,3,4,6,7]⟩,
  ⟨1,[5,7],[0,3,4,6,7]⟩]
def slots:List Slot:=[0,1,2,3,4,5,6,7,8]
def colors:List I:=[0,1,2]
def Kpiece(w:WTerm)(j a b:Slot)(sg:ℤ):List WTerm:=
 match strip a w.bos with
 | none=>[]
 | some l=>
  match strip b l with
  | none=>[]
  | some t=>[⟨w.sign*sg*(push j w.odd).1,t,(push j w.odd).2⟩]
def Kpieces(w:WTerm)(j:Slot):List WTerm:=
 let (m,c):=lab j
 Kpiece w j (idx (m+1,c+1)) (idx (m+2,c+2)) 1 ++
 Kpiece w j (idx (m+1,c+2)) (idx (m+2,c+1)) (-1)
def compileK(ts:List WTerm):List WTerm:=ts.flatMap (fun w=>slots.flatMap (Kpieces w))
def Fpiece(w:WTerm)(r:Removal)(c a:I):List WTerm:=
 match strip (idx ((lab r.j).1,a)) w.bos with
 | none=>[]
 | some l=>[⟨w.sign*r.sign*eps c a (lab r.j).2,l,r.rest⟩]
def compileF(c:I)(ts:List WTerm):List WTerm:=
 ts.flatMap (fun w=>(removals w.odd).flatMap (fun r=>colors.flatMap (Fpiece w r c)))
def addTerm(w:WTerm):List WTerm→List WTerm
 | []=>if w.sign=0 then [] else [w]
 | j::l=>if w.bos=j.bos∧w.odd=j.odd then
   let s:=w.sign+j.sign
   if s=0 then l else ⟨s,j.bos,j.odd⟩::l
   else j::addTerm w l
def compress(ts:List WTerm):List WTerm:=ts.foldr addTerm []
theorem K_certificate:compress (compileK witness)=[]:=by decide
theorem F_certificate(c:I):compress (compileF c witness)=[]:=by
 fin_cases c <;>decide
#print axioms K_certificate
#print axioms F_certificate
end AdS5CFT4.SUSY.BMNCohomology
