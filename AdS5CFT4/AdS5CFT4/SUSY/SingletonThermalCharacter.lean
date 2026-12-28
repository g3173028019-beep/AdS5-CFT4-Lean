import AdS5CFT4.SUSY.SingletonLetterCounting
import AdS5CFT4.Moduli.SphereThermalTrace

/-! Independent exact identification of the actual C=0 Bargmann
occupation count with the previously constructed free on-shell
S³ translation shells. Each fixed derivative order agrees,
including the fermionic both-helicity factors, before summing.
The resulting convergent character is a one-color free thermal
trace, not a graded index or interacting finite-N partition. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton

def boseCharacter(y:ℝ)(k:ℕ):ℝ:=
 ((Nat.card (Slice k k 2):ℝ)*y^2+
  ((Nat.card (Slice (k+2) k 0)+Nat.card (Slice k (k+2) 4):ℕ):ℝ)*y^4)*(y^2)^k

def fermiCharacter(y:ℝ)(k:ℕ):ℝ:=
 ((Nat.card (Slice (k+1) k 1)+Nat.card (Slice k (k+1) 3):ℕ):ℝ)*y^3*(y^2)^k

theorem actual_shells(y:ℝ)(k:ℕ):
 boseCharacter y k=AdS5CFT4.Moduli.Letters.bosonShell y k ∧
 fermiCharacter y k=AdS5CFT4.Moduli.Letters.fermionShell y k:=by
 obtain ⟨a,b,c,d,e⟩:=tower_counts k
 obtain ⟨A,B,C⟩:=AdS5CFT4.Moduli.Letters.free_shells k
 constructor
 · unfold boseCharacter AdS5CFT4.Moduli.Letters.bosonShell
   rw [a,c,e,A,C]
   push_cast
   ring
 · unfold fermiCharacter AdS5CFT4.Moduli.Letters.fermionShell
   rw [b,d,B]
   push_cast
   ring

theorem actual_character {y:ℝ}(y0:0≤y)(y1:y<1):
 HasSum (boseCharacter y) ((6*y^2+12*y^4-2*y^6)/(1-y^2)^3) ∧
 HasSum (fermiCharacter y) (16*y^3/(1-y^2)^3):=by
 have H:=AdS5CFT4.Moduli.Letters.true_single_particle y0 y1
 exact ⟨H.1.congr_fun (fun k=>(actual_shells y k).1),
   H.2.congr_fun (fun k=>(actual_shells y k).2)⟩

#print axioms actual_shells
#print axioms actual_character
end AdS5CFT4.SUSY.Singleton
