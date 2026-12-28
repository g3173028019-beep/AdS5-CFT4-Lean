import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic
/-! # Genuine rank-one line spectra from center charges and mutual locality
For the su(2) Lie algebra on a spin manifold the weight and coweight
centers are both Z/2. Their alternating Dirac pairing, not the Lie algebra
by itself, determines which fundamental line operators can coexist.
The identification of weights modulo screening with these center charges
is the physical input. Cf. Aharony–Seiberg–Tachikawa §1. -/
namespace AdS5CFT4.Localization.LineGlobalForm
abbrev Charge := ZMod 2 × ZMod 2
inductive Form | su | plus | minus deriving DecidableEq, Fintype
def electric : Charge := (1,0)
def magnetic : Charge := (0,1)
def dyon : Charge := (1,1)
def spectrum : Form → Finset Charge
  | .su => {0,electric}
  | .plus => {0,magnetic}
  | .minus => {0,dyon}
def pair (c d : Charge) := c.1*d.2-c.2*d.1
def compatible (s : Finset Charge) := ∀c∈s,∀d∈s,pair c d=0
instance (s : Finset Charge) : Decidable (compatible s) := by unfold compatible;infer_instance
def maximal (s : Finset Charge) := compatible s ∧ ∀t : Finset Charge,compatible t→s⊆t→s=t
instance (s : Finset Charge) : Decidable (maximal s) := by unfold maximal;infer_instance
theorem classification (s : Finset Charge) : maximal s ↔ ∃! f : Form,s=spectrum f := by unfold ExistsUnique;decide +revert

def S (c : Charge) : Charge := (-c.2,c.1)
def T (c : Charge) : Charge := (c.1+c.2,c.2)
def Sform : Form → Form | .su => .plus | .plus => .su | .minus => .minus
def Tform : Form → Form | .su => .su | .plus => .minus | .minus => .plus
theorem transformations (f : Form) :
    (spectrum f).image S=spectrum (Sform f) ∧ (spectrum f).image T=spectrum (Tform f) := by decide +revert
theorem dirac (c d : Charge) : pair (S c) (S d)=pair c d ∧ pair (T c) (T d)=pair c d := by decide +revert
def charge (p q : ℤ) : Charge := (p,q)
def allowed (f : Form) (p q : ℤ) := charge p q∈spectrum f
theorem S_relabel (p q : ℤ) : charge (-q) p=S (charge p q) := by simp [charge,S]
theorem T_relabel (p q : ℤ) : charge (p+q) q=T (charge p q) := by simp [charge,T]
theorem genuine : allowed .su 1 0 ∧ ¬allowed .su 0 1 ∧ allowed .plus 0 1 ∧ ¬allowed .plus 1 0 ∧
    allowed .minus 1 1 ∧ ¬allowed .minus 0 1 ∧ ¬allowed .minus 1 0 := by unfold allowed;decide

#print axioms classification
#print axioms transformations
#print axioms genuine
end AdS5CFT4.Localization.LineGlobalForm
