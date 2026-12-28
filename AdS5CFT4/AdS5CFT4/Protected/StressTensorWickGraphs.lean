import Mathlib

/-! # Free stress-tensor primary: enumerate the literal eight-leg Wick pairings
Each of four normal-ordered quadratic insertions owns legs 2i and 2i+1.
Pairing the least unmatched leg with every remaining choice enumerates all
perfect matchings once. Self-edges disappear because the polarisation is
null (equivalently normal ordering). Edges keep their distinct endpoints;
the six graph monomials are an output of this contraction, not assumed. -/
namespace AdS5CFT4.Protected.StressWick
def matchings : ℕ → List ℕ → List (List (ℕ×ℕ))
  | 0, [] => [[]]
  | 0, _::_ => []
  | _+1, [] => []
  | n+1,i::js => js.flatMap (fun j=>(matchings n (js.erase j)).map (fun m=>(i,j)::m))

def viable (m:List (ℕ×ℕ)) := m.all (fun p=>p.1/2!=p.2/2)
def graphs : Multiset (Multiset ℕ) := ↑(((matchings 4 (List.range 8)).filter viable).map
  (fun m=>(↑(m.map (fun p=>4*(p.1/2)+(p.2/2))) : Multiset ℕ)))

def abcd : Multiset ℕ := ↑[1,1,11,11]
def acbd : Multiset ℕ := ↑[2,2,7,7]
def adbc : Multiset ℕ := ↑[3,3,6,6]
def mixST : Multiset ℕ := ↑[1,2,7,11]
def mixSU : Multiset ℕ := ↑[1,3,6,11]
def mixTU : Multiset ℕ := ↑[2,3,6,7]

theorem enumeration : (matchings 4 (List.range 8)).length=105 ∧
    graphs=Multiset.replicate 4 abcd+Multiset.replicate 4 acbd+Multiset.replicate 4 adbc+
      Multiset.replicate 16 mixST+Multiset.replicate 16 mixSU+Multiset.replicate 16 mixTU := by
  set_option maxRecDepth 4500 in
  set_option maxHeartbeats 2000000 in
  decide

variable {R:Type*} [CommSemiring R]
/-- Product of all four actual edge propagators for each matching. -/
def pairingSum (g:ℕ→R) := (graphs.map (fun es=>(es.map g).prod)).sum

theorem pairing_formula (g:ℕ→R) :
    pairingSum g=4*((g 1*g 11)^2+(g 2*g 7)^2+(g 3*g 6)^2)+
      16*((g 1*g 11)*(g 2*g 7)+(g 1*g 11)*(g 3*g 6)+(g 2*g 7)*(g 3*g 6)) := by
  unfold pairingSum;rw [enumeration.2]
  simp [abcd,acbd,adbc,mixST,mixSU,mixTU] <;> ring
end AdS5CFT4.Protected.StressWick
#print axioms AdS5CFT4.Protected.StressWick.pairing_formula
