import AdS5CFT4.Perturbative.CyclicBonds

/-! # Arbitrary-separation planar dynamics for the physical two-impurity traces -/
namespace AdS5CFT4.Perturbative.BMN
open Matrix
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def zs (n : ℕ) : Word := List.replicate n true
def twoWord (r s : ℕ) : Word := (false::zs r) ++ (false::zs s)
noncomputable def two (r s : ℕ) : Pol ι R := obs (twoWord r s)

@[simp] theorem zs_zero : zs 0 = [] := rfl
theorem zs_succ (a : ℕ) : zs (a+1) = true::zs a := List.replicate_succ
theorem zs_append (a b : ℕ) : zs a ++ zs b = zs (a+b) := (List.replicate_add ..).symm
theorem zs_snoc (a : ℕ) : zs a ++ [true] = zs (a+1) := zs_append a 1

theorem two_flip (r s : ℕ) : (two r s : Pol ι R) = two s r :=
  obs_rotate (false::zs r) (false::zs s)

theorem observe_wrapped (a r b : ℕ) :
    (obs (zs a ++ twoWord r b) : Pol ι R) = two r (b+a) := by
  rw [obs_rotate (zs a) (twoWord r b)]
  simp [two,twoWord,List.append_assoc,zs_append]

theorem scan_zblock (u w : Word) (n : ℕ) :
    (scan u (zs (n+1)++w) : Pol ι R) = localBond true (w++(u++zs n)) +
      scan (u++zs (n+1)) w := by
  rw [zs,scan_run,scan]
  change localBond true (w++(u++zs n)) + scan ((u++zs n)++[true]) w = _
  rw [List.append_assoc u (zs n) [true], zs_snoc]
  rfl

theorem scan_last_z (u : Word) (n : ℕ) :
    (scan u (zs (n+1)) : Pol ι R) = localBond true (u++zs n) := by
  simpa only [List.append_nil,List.nil_append,scan,add_zero] using
    (scan_zblock (ι:=ι) (R:=R) u [] n)

/-- The four unlike cyclic bonds when both Z gaps are positive. -/
theorem four_contacts (r s : ℕ) :
    (planarH (twoWord (r+1) (s+1)) : Pol ι R) =
      localBond false (zs (r+1) ++ (false::zs (s+1))) +
      (localBond true ((false::zs (s+1)) ++ (false::zs r)) +
      (localBond false (zs (s+1) ++ (false::zs (r+1))) +
       localBond true ((false::zs (r+1)) ++ (false::zs s)))) := by
  rw [planarH_scan,twoWord,List.cons_append,scan,scan_zblock,scan,scan_last_z]
  simp [List.append_assoc]

/-- At a collision the neighboring equal flavors give zero and only the
two outer bonds survive, with the cyclic seam treated as a real bond. -/
theorem two_contacts (s : ℕ) :
    (planarH (twoWord 0 (s+1)) : Pol ι R) =
      localBond false (zs (s+1) ++ [false]) + localBond true (false::false::zs s) := by
  rw [planarH_scan,twoWord,zs_zero,List.cons_append,List.nil_append,scan,scan,scan_last_z]
  simp [localBond,List.append_assoc]

/-- X at the start of a nonempty gap: swapping the adjacent XZ moves one
unit of Z length from the first gap to the second. -/
theorem x_contact (r s : ℕ) :
    (localBond false (zs (r+1) ++ (false::zs s)) : Pol ι R) =
      two (r+1) s - two r (s+1) := by
  rw [zs_succ,List.cons_append,localBond]
  have U := observe_wrapped (ι:=ι) (R:=R) 1 r s
  simpa [two,twoWord,zs_succ] using U

/-- Z just before an X, reading cyclically. -/
theorem z_contact (s r : ℕ) :
    (localBond true ((false::zs s)++(false::zs r)) : Pol ι R) =
      two s (r+1) - two (s+1) r := by
  rw [List.cons_append,localBond]
  have U := observe_wrapped (ι:=ι) (R:=R) 1 s r
  simpa [two,twoWord,zs_succ] using U

theorem bulk_recurrence (r s : ℕ) :
    (planarH (twoWord (r+1) (s+1)) : Pol ι R) =
      4*two (r+1) (s+1) - 2*two r (s+2) - 2*two (r+2) s := by
  rw [four_contacts, x_contact,z_contact,x_contact,z_contact,
    two_flip (s+1) (r+1),two_flip (s+2) r,two_flip s (r+2)]
  ring

theorem collision_recurrence (s : ℕ) :
    (planarH (twoWord 0 (s+1)) : Pol ι R) = 2*two 0 (s+1) - 2*two 1 s := by
  rw [two_contacts]
  change localBond false (zs (s+1) ++ (false::zs 0)) +
    localBond true ((false::zs 0)++(false::zs s)) = _
  rw [x_contact,z_contact,two_flip (s+1) 0,two_flip s 1]
  ring

theorem collision_reverse (s : ℕ) :
    (planarH (twoWord (s+1) 0) : Pol ι R) = 2*two 0 (s+1) - 2*two 1 s := by
  rw [planarH_scan,twoWord,List.cons_append,scan,scan_zblock,scan]
  simp only [zs_zero,List.append_nil,List.nil_append,List.singleton_append,List.cons_append,scan,add_zero]
  have X := x_contact (ι:=ι) (R:=R) s 0
  have Z := z_contact (ι:=ι) (R:=R) 0 s
  simp only [zs_zero,List.cons_append,List.nil_append,List.append_nil] at X Z
  rw [X,Z,two_flip (s+1) 0,two_flip s 1]
  simp [localBond]
  ring

end AdS5CFT4.Perturbative.BMN
#print axioms AdS5CFT4.Perturbative.BMN.bulk_recurrence
#print axioms AdS5CFT4.Perturbative.BMN.collision_recurrence
