import Mathlib.Tactic
/-! ## Full half-BPS KK short multiplet: one-loop spectrum input
Source: Beccaria–Tseytlin, arXiv:1410.3273, Appendix E Table 6,
https://arxiv.org/pdf/1410.3273 . The complete table of irreducible
SO(2,4) × SU(4) representations of the linearized IIB spectrum is a
physical input; it is not derived by imposing the desired anomaly.
Labels dL,dR are 2j_L+1,2j_R+1, shiftHalf is twice the energy shift
above p, Dynkin labels (a,p-bShift,c). 'copies=2' counts the CP partner,
including when the displayed SU(4) labels themselves are self-conjugate.
# Spectrum starts at p=2 (the gauged-away p=1 doubleton is absent).
The p=2 arrows marked gauge are the massless vector, gravitino and
graviton null-descendant subtraction, not extra physical states. -/
namespace AdS5CFT4.Moduli.KKWeyl

structure Row where
  shiftHalf : ℕ
  dL : ℕ
  dR : ℕ
  a : ℕ
  bShift : ℕ
  c : ℕ
  copies : ℕ
  gaugeAtTwo : Bool
deriving DecidableEq

def fromTwo : List Row :=
  [⟨0,1,1,0,0,0,1,false⟩,  -- scalar (0,p,0), E=p
   ⟨1,2,1,0,1,1,2,false⟩,  -- spinor
   ⟨2,3,1,0,1,0,2,false⟩,  -- chiral two-form
   ⟨2,1,1,0,2,2,2,false⟩,
   ⟨4,1,1,0,2,0,2,false⟩,  -- complex scalar (axio-dilaton tower)
   ⟨3,2,1,0,2,1,2,false⟩,
   ⟨2,2,2,1,2,1,1,true⟩,   -- vector
   ⟨3,3,2,1,2,0,2,true⟩,   -- gravitino
   ⟨4,3,3,0,2,0,1,true⟩]   -- graviton

def fromThree : List Row :=
  [⟨3,2,1,2,3,1,2,false⟩,
   ⟨5,2,1,0,3,1,2,false⟩,
   ⟨4,2,2,1,3,1,2,false⟩,
   ⟨4,3,1,2,3,0,2,false⟩,
   ⟨6,3,1,0,3,0,2,false⟩,
   ⟨5,3,2,1,3,0,2,false⟩]

def fromFour : List Row :=
  [⟨4,1,1,2,4,2,1,false⟩,
   ⟨6,1,1,0,4,2,2,false⟩,
   ⟨8,1,1,0,4,0,1,false⟩,
   ⟨5,2,1,2,4,1,2,false⟩,
   ⟨7,2,1,0,4,1,2,false⟩,
   ⟨6,2,2,1,4,1,1,false⟩]

def rowsAt (p:ℕ) : List Row :=
  if p<2 then [] else
  if p=2 then fromTwo else
  if p=3 then fromTwo++fromThree else fromTwo++fromThree++fromFour

def delta (p:ℚ)(r:Row):ℚ:=p+(r.shiftHalf:ℚ)/2

/-- SU(4) Weyl dimension formula, specialized to Dynkin labels. -/
def su4Dimension (a b c:ℚ):ℚ:=
  (a+1)*(b+1)*(c+1)*(a+b+2)*(b+c+2)*(a+b+c+3)/12

def multiplicity (p:ℚ)(r:Row):ℚ:=
  r.copies*su4Dimension r.a (p-r.bShift) r.c

theorem tower_rows_ge_four {p:ℕ}(hp:4≤p):
    rowsAt p=fromTwo++fromThree++fromFour:=by
  simp [rowsAt,show ¬ p<2 by omega,show p≠2 by omega,show p≠3 by omega]

theorem doubleton_absent : rowsAt 1=[]:=rfl

/-- Every retained middle Dynkin label is nonnegative. -/
theorem admissible {p:ℕ}{r:Row}(h:r∈rowsAt p):r.bShift≤p ∧ 0<r.dL ∧ 0<r.dR:=by
  unfold rowsAt at h
  split at h
  · simp at h
  split at h
  · subst p
    simp [fromTwo] at h
    rcases h with h|h|h|h|h|h|h|h|h <;> subst r <;> decide
  split at h
  · subst p
    simp [fromTwo,fromThree] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> decide
  · rename_i hp hp2 hp3
    have hp4:4≤p:=by omega
    simp [fromTwo,fromThree,fromFour] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
      subst r <;> (simp <;> omega)

/-- Actual massless threshold Δ=2+j_L+j_R, with both Lorentz spins nonzero. -/
def nullDescendant (p:ℕ)(r:Row):Prop:=
  1<r.dL ∧ 1<r.dR ∧ 2*p+r.shiftHalf=r.dL+r.dR+2

theorem physical_ghost_criterion {p:ℕ}{r:Row}(h:r∈rowsAt p):
    nullDescendant p r ↔ p=2 ∧ r.gaugeAtTwo=true:=by
  unfold rowsAt at h
  split at h
  · simp at h
  split at h
  · subst p
    simp [fromTwo] at h
    rcases h with h|h|h|h|h|h|h|h|h <;> subst r <;> simp [nullDescendant]
  split at h
  · subst p
    simp [fromTwo,fromThree] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> simp [nullDescendant]
  · rename_i hp hp2 hp3
    have hp4:4≤p:=by omega
    simp [fromTwo,fromThree,fromFour] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
      subst r <;> (simp [nullDescendant] <;> omega)

#print axioms admissible
#print axioms physical_ghost_criterion
end AdS5CFT4.Moduli.KKWeyl
