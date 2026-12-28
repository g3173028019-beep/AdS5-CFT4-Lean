import AdS5CFT4.Perturbative.CorrelatorNullTripleOrbit
import Mathlib.Data.List.Perm.Basic

/-! Independent physical null numerator graph topologies: one box times
a double-box, a three-box ladder, and tennis-court with the extra
numerator spoke. The 48 entries correspond to two diagonal channels,
six insertion labelings, and the two tennis-court orientations.
The small exact matching certificate uses the genuine doubled edge and
five-cycle graph keys (including repeated edges). -/
namespace AdS5CFT4.Perturbative.CorrelatorNullTriple
open Finset
abbrev Edge:=Fin 7×Fin 7

def sortedEdge(a b:Fin 7):Edge:=(min a b,max a b)

def repEdges(a:Fin 21)(b:Fin 12):List Edge:=
  let x:=repCycle a b
  let e:=sortedEdge (pairRow a 0) (pairRow a 1)
  [e,e,sortedEdge (x 0) (x 1),sortedEdge (x 1) (x 2),
    sortedEdge (x 2) (x 3),sortedEdge (x 3) (x 4),sortedEdge (x 4) (x 0)]

def nullEdges:Finset Edge:={(0,1),(1,2),(2,3),(0,3)}

def dead(a:Fin 21)(b:Fin 12):Bool:=(repEdges a b).any (fun e=>decide (e∈nullEdges))

def ins : Fin 6→Fin 7×Fin 7×Fin 7 :=
  ![(4,5,6),(4,6,5),(5,4,6),(5,6,4),(6,4,5),(6,5,4)]

def boxLadderEdges(a b c d i j k:Fin 7):List Edge:=
 [sortedEdge a b,sortedEdge c d,sortedEdge c d,sortedEdge b j,sortedEdge a k,
  sortedEdge i j,sortedEdge i k]

def ladderEdges(a b c d i j k:Fin 7):List Edge:=
 [sortedEdge c d,sortedEdge c d,sortedEdge b i,sortedEdge a j,sortedEdge b j,
  sortedEdge a k,sortedEdge i k]

def tennisEdges(a b c d i j k:Fin 7):List Edge:=
 [sortedEdge c d,sortedEdge a k,sortedEdge a k,sortedEdge b i,sortedEdge d i,
  sortedEdge b j,sortedEdge c j]

def sourceEdges(t:Fin 8)(p:Fin 6):List Edge:=
  let (i,j,k):=ins p
  match t with
  | 0=>boxLadderEdges 0 2 1 3 i j k
  | 1=>ladderEdges 0 2 1 3 i j k
  | 2=>tennisEdges 0 2 1 3 i j k
  | 3=>tennisEdges 2 0 1 3 i j k
  | 4=>boxLadderEdges 1 3 0 2 i j k
  | 5=>ladderEdges 1 3 0 2 i j k
  | 6=>tennisEdges 1 3 0 2 i j k
  | _=>tennisEdges 3 1 0 2 i j k

def sourceIndexRow:Fin 8→Fin 6→Fin 21×Fin 12 :=
 ![![(7,2),(7,4),(7,0),(7,5),(7,1),(7,3)],
  ![(7,10),(7,11),(7,6),(7,8),(7,7),(7,9)],
  ![(5,8),(4,8),(5,9),(3,8),(4,9),(3,9)],
  ![(14,11),(13,11),(14,10),(12,11),(13,10),(12,10)],
  ![(1,2),(1,4),(1,0),(1,5),(1,1),(1,3)],
  ![(1,10),(1,11),(1,6),(1,8),(1,7),(1,9)],
  ![(10,2),(9,2),(10,4),(8,2),(9,4),(8,4)],
  ![(17,8),(16,8),(17,9),(15,8),(16,9),(15,9)]]

def sourceIndex(p:Fin 8×Fin 6):Fin 21×Fin 12:=sourceIndexRow p.1 p.2

theorem source_match(t:Fin 8):∀p:Fin 6,
    List.Perm (repEdges (sourceIndexRow t p).1 (sourceIndexRow t p).2) (sourceEdges t p):=by
  fin_cases t <;> decide

theorem sourceIndex_inj:Function.Injective sourceIndex:=by decide

def liveSet:Finset (Fin 21×Fin 12):=univ.filter (fun p=>dead p.1 p.2=false)

theorem actual_live_set:liveSet=univ.image sourceIndex:=by decide

#print axioms source_match
#print axioms actual_live_set
end AdS5CFT4.Perturbative.CorrelatorNullTriple
