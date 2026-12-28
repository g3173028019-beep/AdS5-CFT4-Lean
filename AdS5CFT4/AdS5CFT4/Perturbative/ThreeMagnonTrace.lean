import AdS5CFT4.Perturbative.BMNCyclicTrace

/-! # Three impurities: exact cyclic hopping from the color operator

There is no auxiliary three-body potential: a positive gap has exactly
two moving ends, while a zero gap contributes nothing. This is proved by
scanning the three actual trace blocks and identifying each swapped trace. -/
namespace AdS5CFT4.Perturbative.ThreeMagnon
open BMN
set_option linter.unusedSimpArgs false
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
def block (r : ℕ) : Word := false::zs r
def word3 (r s t : ℕ) : Word := block r ++ (block s ++ block t)
noncomputable def three (r s t : ℕ) : Pol ι R := obs (word3 r s t)

theorem three_rot (r s t : ℕ) : (three r s t : Pol ι R)=three s t r := by
  simpa only [three,word3,List.append_assoc] using
    (obs_rotate (ι:=ι) (R:=R) (block r) (block s++block t))

noncomputable def boundary (r : ℕ) (rest : Word) : Pol ι R :=
  if r=0 then 0 else localBond false (zs r++rest)+localBond true (rest++block (r-1))

theorem scan_block (u v : Word) (r : ℕ) (rest : Word) (h : v++u=false::rest) :
    (scan u (block r++v) : Pol ι R) =
      boundary r (v++u) + scan (u++block r) v := by
  cases r with
  | zero => simp [block,scan,boundary,h,localBond]
  | succ r =>
    simp only [block,List.cons_append,scan,scan_zblock,boundary,Nat.succ_ne_zero,
      ite_false,Nat.add_sub_cancel]
    simp only [List.append_assoc,List.singleton_append]
    abel

theorem grouped (r s t : ℕ) :
    (planarH (word3 r s t) : Pol ι R) =
      boundary r (block s++block t)+boundary s (block t++block r)+boundary t (block r++block s) := by
  rw [planarH_scan,word3]
  rw [scan_block [] _ r (zs s++block t) (by simp [block])]
  rw [List.nil_append,scan_block (block r) (block t) s (zs t++block r) (by simp [block])]
  conv_lhs => rw [show block t=block t++[] by rw [List.append_nil] at *]
  -- The last block wraps through the already scanned prefix.
  rw [scan_block (block r++block s) [] t (zs r++block s) (by simp [block])]
  simp [scan,add_assoc]

theorem rotate_z (r s t : ℕ) :
    (obs (true::word3 r s t) : Pol ι R) = three r s (t+1) := by
  have H := obs_rotate (ι:=ι) (R:=R) [true] (word3 r s t)
  simpa [word3,three,block,List.append_assoc,zs_snoc] using H

theorem gap_x (a s t : ℕ) :
    (localBond false (zs (a+1)++(block s++block t)) : Pol ι R) =
      three (a+1) s t-three a s (t+1) := by
  rw [zs_succ,List.cons_append,localBond]
  change (three (a+1) s t : Pol ι R)-obs (true::word3 a s t) = _
  rw [rotate_z]

theorem gap_z (a s t : ℕ) :
    (localBond true ((block s++block t)++block a) : Pol ι R) =
      three (a+1) s t-three a (s+1) t := by
  rw [List.append_assoc]
  change obs (true::word3 s t a)-(three (s+1) t a : Pol ι R) = _
  rw [rotate_z,three_rot (a+1) s t,three_rot a (s+1) t]

noncomputable def jump (r s t : ℕ) : Pol ι R :=
  if r=0 then 0 else 2*three r s t-three (r-1) (s+1) t-three (r-1) s (t+1)

theorem boundary_jump (r s t : ℕ) :
    (boundary r (block s++block t) : Pol ι R) = jump r s t := by
  cases r with
  | zero => simp [boundary,jump]
  | succ a =>
    simp only [boundary,jump,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,gap_x,gap_z]
    ring

theorem three_body_action (r s t : ℕ) :
    (planarH (word3 r s t) : Pol ι R) = jump r s t+jump s t r+jump t r s := by
  simp [grouped,boundary_jump]

end AdS5CFT4.Perturbative.ThreeMagnon
#print axioms AdS5CFT4.Perturbative.ThreeMagnon.three_body_action
