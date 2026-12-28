import AdS5CFT4.Perturbative.TraceCutCertificate

/-! # Actual double reconnection of finite-rank two-loop spin bits

Bellucci–Casteill–Morales–Sochichiu, hep-th/0411261 eqs.(2.1),(2.4),(3.7).
Use the incoming-end form of the chain transposition: with next(k)=γ(k)
the transposition at labels a,b replaces outgoing values a↔b, i.e.
exchanges *which* slots join those two incoming ends. The two twists
Σ_{k γ(l)} Σ_{l γ(m)} act right-to-left, with their labels computed
on the initial linking permutation. At coincident endpoints there is
no change of links and a factor N from the extra closed color index.
The source's physical two-loop normal-ordered-vertex reduction to
(3.7) is an input, not derived from a two-loop path integral here.

We focus on six fields with three of each scalar, a different sector
from the earlier two-impurity length-six one-loop result.
-/
namespace AdS5CFT4.Perturbative.TwoLoopSpinBit
open TraceCut

abbrev Packet := List Word
abbrev Links := List Nat
abbrev Sites := List (List Nat)

def flavorSwap (s : Word) (k l : Nat) : Word :=
  (List.range s.length).map fun i=>s[if i=k then l else if i=l then k else i]?.getD false

def relink (g : Links) (a b : Nat) : Links :=
  g.map fun i=>if i=a then b else if i=b then a else i

def atLink (g : Links) (a : Nat) : Nat := g[a]?.getD 0

def walk (g : Links) (origin : Nat) : Nat→Nat→List Nat
  | 0,_ => []
  | n+1,a => a::if atLink g a=origin then [] else walk g origin n (atLink g a)

def orbit (g : Links) (a : Nat) := walk g a g.length a

def cycles (g : Links) : Sites :=
  (List.range g.length).filterMap fun a=>
    let c:=orbit g a
    if c.all (a≤·) then some c else none

def rotateSites (l : List Nat) : List Nat :=
  match l with | []=>[] | x::xs=>xs++[x]

/-- This check reads the *actual* complete partition of bit slots:
each site exactly once and the next label around each cycle is the
given outgoing color-index connection. -/
def validCycles (g : Links) : Bool :=
  ((cycles g).flatten.length == g.length) &&
    (List.range g.length).all (fun a=>(cycles g).flatten.count a == 1) &&
    (cycles g).flatten.all (·<g.length) &&
    (cycles g).all fun c=> !c.isEmpty &&
      (c.zip (rotateSites c)).all (fun ab=>atLink g ab.1 == ab.2)

def packetWords (s : Word) (g : Links) : Packet :=
  (cycles g).map fun c=>c.map (fun i=>s[i]?.getD false)

def insertWord (u : Word) : Packet→Packet
  | []=>[u]
  | v::vs=>if code u≤code v then u::v::vs else v::insertWord u vs

def sortWords : Packet→Packet
  | []=>[]
  | u::us=>insertWord u (sortWords us)

def normalize (w : Packet) : Packet :=
  sortWords (w.map canon)

def packetOf (s : Word) (g : Links) : Packet :=
  normalize (packetWords s g)

/-- Exact labels for the two twists, with independent N powers. -/
def twoLinks (g : Links) (k l m : Nat) : Links :=
  relink (relink g l (atLink g m)) k (atLink g l)

def loops (g : Links) (k l m : Nat) : Nat :=
  (if l=atLink g m then 1 else 0)+(if k=atLink g l then 1 else 0)

/-- Triple labels are all allowed as in the source's SU(N) form (3.7);
the singleton trace terms are removed only after explicit traceless
evaluation. -/
def triples (L : Nat) : List (Nat×Nat×Nat) :=
  (List.range L).flatMap fun k=>(List.range L).flatMap fun l=>
    (List.range L).map fun m=>(k,l,m)

def singleTrace : Links := [1,2,3,4,5,0]
def doubleTrace : Links := [1,2,3,0,5,4]

def validOutputs (g : Links) : Bool :=
  validCycles g && (triples g.length).all (fun t=>validCycles (twoLinks g t.1 t.2.1 t.2.2))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
theorem actual_single_cycles : validOutputs singleTrace=true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
theorem actual_double_cycles : validOutputs doubleTrace=true := by decide

end AdS5CFT4.Perturbative.TwoLoopSpinBit

#print axioms AdS5CFT4.Perturbative.TwoLoopSpinBit.actual_single_cycles
#print axioms AdS5CFT4.Perturbative.TwoLoopSpinBit.actual_double_cycles
