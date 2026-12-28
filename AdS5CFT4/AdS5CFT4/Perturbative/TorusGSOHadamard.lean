import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! Actual parity-preserving Hadamard rotation of the four integer
fermion charge lattice. The Jacobi abstruse identity is based on this
explicit bijection, not a theta identity supplied as an axiom.
Write half-integer vectors as 2z+1 in doubled integer coordinates. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GSO

abbrev Z4 := (ℤ×ℤ)×(ℤ×ℤ)
def sum4 (z:Z4):ℤ:=z.1.1+z.1.2+z.2.1+z.2.2
def energyInteger(z:Z4):ℤ:=z.1.1^2+z.1.2^2+z.2.1^2+z.2.2^2
def energyHalf4(z:Z4):ℤ:=(2*z.1.1+1)^2+(2*z.1.2+1)^2+(2*z.2.1+1)^2+(2*z.2.2+1)^2

abbrev EvenLattice:= {z:Z4 // sum4 z % 2=0}
abbrev OddLattice:= {z:Z4 // sum4 z % 2=1}

def H (z:Z4):Z4:=
  ((z.1.1+z.1.2+z.2.1+z.2.2,z.1.1+z.1.2-z.2.1-z.2.2),
    (z.1.1-z.1.2+z.2.1-z.2.2,z.1.1-z.1.2-z.2.1+z.2.2))

def halfOfOdd (z:Z4):Z4 :=
  ((((H z).1.1-1)/2,((H z).1.2-1)/2),(((H z).2.1-1)/2,((H z).2.2-1)/2))

def oddOfHalf (z:Z4):Z4 :=
  ((((H z).1.1+2)/2,(H z).1.2/2),((H z).2.1/2,(H z).2.2/2))

theorem doubled_half {z:Z4}(hz:sum4 z%2=1):
    2*(halfOfOdd z).1.1+1=(H z).1.1 ∧
    2*(halfOfOdd z).1.2+1=(H z).1.2 ∧
    2*(halfOfOdd z).2.1+1=(H z).2.1 ∧
    2*(halfOfOdd z).2.2+1=(H z).2.2:=by
  unfold halfOfOdd H sum4 at *
  dsimp
  constructor
  · omega
  constructor
  · omega
  constructor <;>omega

theorem doubled_odd {z:Z4}(hz:sum4 z%2=0):
    2*(oddOfHalf z).1.1=(H z).1.1+2 ∧
    2*(oddOfHalf z).1.2=(H z).1.2 ∧
    2*(oddOfHalf z).2.1=(H z).2.1 ∧
    2*(oddOfHalf z).2.2=(H z).2.2:=by
  unfold oddOfHalf H sum4 at *
  dsimp
  constructor
  · omega
  constructor
  · omega
  constructor <;>omega

theorem half_even (z:OddLattice):sum4 (halfOfOdd z.val)%2=0:=by
  obtain ⟨A,B,C,D⟩:=doubled_half z.property
  have S:sum4 (halfOfOdd z.val)=2*z.val.1.1-2:=by
    unfold H at A B C D
    dsimp at A B C D
    unfold sum4
    omega
  omega

theorem integer_odd (z:EvenLattice):sum4 (oddOfHalf z.val)%2=1:=by
  obtain ⟨A,B,C,D⟩:=doubled_odd z.property
  have S:sum4 (oddOfHalf z.val)=2*z.val.1.1+1:=by
    unfold H at A B C D
    dsimp at A B C D
    unfold sum4
    omega
  omega

theorem hadamard_energy(z:Z4):energyInteger (H z)=4*energyInteger z:=by
  unfold H energyInteger
  dsimp
  ring

theorem half_energy (z:OddLattice):energyHalf4 (halfOfOdd z.val)=4*energyInteger z.val:=by
  obtain ⟨A,B,C,D⟩:=doubled_half z.property
  unfold energyHalf4
  rw [A,B,C,D]
  exact hadamard_energy z.val

theorem inverse_odd (z:OddLattice):oddOfHalf (halfOfOdd z.val)=z.val:=by
  obtain ⟨A,B,C,D⟩:=doubled_half z.property
  obtain ⟨U,V,W,Y⟩:=doubled_odd (half_even z)
  unfold H at A B C D U V W Y
  dsimp at A B C D U V W Y
  apply Prod.ext <;>apply Prod.ext <;>omega

theorem inverse_half (z:EvenLattice):halfOfOdd (oddOfHalf z.val)=z.val:=by
  obtain ⟨A,B,C,D⟩:=doubled_odd z.property
  obtain ⟨U,V,W,Y⟩:=doubled_half (integer_odd z)
  unfold H at A B C D U V W Y
  dsimp at A B C D U V W Y
  apply Prod.ext <;>apply Prod.ext <;>omega

/-- H/2 maps odd-sum integer lattice to one parity half-integer
sublattice, with actual energy preservation and explicit inverse. -/
def oddHalfEquiv:OddLattice≃EvenLattice where
  toFun z:=⟨halfOfOdd z.val,half_even z⟩
  invFun z:=⟨oddOfHalf z.val,integer_odd z⟩
  left_inv z:=Subtype.ext (inverse_odd z)
  right_inv z:=Subtype.ext (inverse_half z)

def flip (z:Z4):Z4:=((-z.1.1-1,z.1.2),z.2)

theorem flip_twice(z:Z4):flip (flip z)=z:=by
  unfold flip
  rcases z with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp

theorem flip_energy(z:Z4):energyHalf4 (flip z)=energyHalf4 z:=by
  unfold energyHalf4 flip
  dsimp
  ring

theorem flip_even_to_odd(z:EvenLattice):sum4 (flip z.val)%2=1:=by
  have h:=z.property
  unfold sum4 flip at *
  dsimp at *
  omega

theorem flip_odd_to_even(z:OddLattice):sum4 (flip z.val)%2=0:=by
  have h:=z.property
  unfold sum4 flip at *
  dsimp at *
  omega

def halfParityEquiv:EvenLattice≃OddLattice where
  toFun z:=⟨flip z.val,flip_even_to_odd z⟩
  invFun z:=⟨flip z.val,flip_odd_to_even z⟩
  left_inv z:=Subtype.ext (flip_twice z.val)
  right_inv z:=Subtype.ext (flip_twice z.val)

#print axioms oddHalfEquiv
#print axioms half_energy
#print axioms halfParityEquiv
#print axioms flip_energy
end AdS5CFT4.Perturbative.GSO
