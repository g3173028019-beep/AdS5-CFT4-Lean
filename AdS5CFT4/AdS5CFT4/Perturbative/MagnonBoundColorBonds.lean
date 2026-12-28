import AdS5CFT4.Perturbative.MagnonBoundGeometry

/-! # From literal exchanges of two scalar colors to the arbitrary-charge gap row

Use all ordered particle positions, and for each particle inspect both
neighbour sites for an opposite color. Exactly one oriented
particle→vacancy move contributes per unequal-color bond, and like-color
transpositions are identities. Pullback to gaps reproduces the full
contact row used to construct the bound eigenwave. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Cluster
open scoped BigOperators
set_option linter.unusedSimpArgs false
abbrev Spots (n : ℕ) := Fin (n+1)→ℤ
def pos {n} (c : Conf n) : Spots n:=fun k=>site c k
def decode {n} (xs : Spots n) : Conf n:=⟨xs 0,fun i=>(xs i.succ-xs i.castSucc-1).toNat⟩
theorem decode_pos {n} (c : Conf n) : decode (pos c)=c:=by
  ext i
  · simp [decode,pos,site]
  · simp only [decode,pos,Fin.val_succ,Fin.val_castSucc,site_succ];omega

theorem ordered {n} (c : Conf n) : StrictMono (pos c):=by
  apply Fin.strictMono_iff_lt_succ.2;intro i
  change site c i.val<site c (i.val+1)
  rw [site_succ];omega

abbrev freeAt {n} (xs : Spots n) (a : ℤ) :=∀k,xs k≠a
theorem outer_free {n} (c : Conf n) :
    freeAt (pos c) (pos c 0-1) ∧ freeAt (pos c) (pos c (Fin.last n)+1):=by
  constructor <;> intro k
  · have H:=(ordered c).monotone (Fin.zero_le k);omega
  · have H:=(ordered c).monotone (Fin.le_last k);omega

theorem hole_free {n} (c : Conf n) (i : Fin n) :
    (freeAt (pos c) (pos c i.castSucc+1) ↔ 0<c.gap i) ∧
    (freeAt (pos c) (pos c i.succ-1) ↔ 0<c.gap i):=by
  have E : pos c i.succ=pos c i.castSucc+1+c.gap i:=site_succ c i
  have splitK (k:Fin (n+1)) : k ≤ i.castSucc ∨ i.succ≤k:=by
    change k.val ≤ i.val ∨ i.val+1≤k.val;omega
  constructor
  · constructor
    · intro H;have U:=H i.succ;omega
    · intro H k;rcases splitK k with K|K
      · have V:=(ordered c).monotone K;omega
      · have V:=(ordered c).monotone K;omega
  · constructor
    · intro H;have U:=H i.castSucc;omega
    · intro H k;rcases splitK k with K|K
      · have V:=(ordered c).monotone K;omega
      · have V:=(ordered c).monotone K;omega

def hop {n} (xs : Spots n) (k : Fin (n+1)) (d : ℤ) : Spots n:=
  fun j=>xs j+if j=k then d else 0

theorem outer_hops {n} (c : Conf n) :
    pos (outerL c)=hop (pos c) 0 (-1) ∧ pos (outerR c)=hop (pos c) (Fin.last n) 1:=by
  constructor <;> funext k
  · rw [hop,pos,(outer_sites c k).1];change _=site c k+_
    by_cases H : k=0
    · subst k;simp [sub_eq_add_neg]
    · simp [H,show k.val≠0 from fun q=>H (Fin.ext q)]
  · rw [hop,pos,(outer_sites c k).2];change _=site c k+_
    by_cases H : k=Fin.last n
    · subst k;simp [sub_eq_add_neg]
    · simp [H,show k.val≠n from fun q=>H (Fin.ext q)]

theorem inner_hops {n} (c : Conf n) (i : Fin n) (I : 0<c.gap i) :
    pos (holeL c i)=hop (pos c) i.castSucc 1 ∧ pos (holeR c i)=hop (pos c) i.succ (-1):=by
  constructor <;> funext k
  · rw [hop,pos,(hole_sites c i I k).1];change _=site c k+_
    by_cases H : k=i.castSucc
    · subst k;simp [sub_eq_add_neg]
    · simp [H,show k.val≠i.val from fun q=>H (Fin.ext q)]
  · rw [hop,pos,(hole_sites c i I k).2];change _=site c k+_
    by_cases H : k=i.succ
    · subst k;simp [sub_eq_add_neg]
    · simp [H,show k.val≠i.val+1 from fun q=>H (Fin.ext q)]

def bondTerm {n} (f : Spots n→ℂ) (xs : Spots n) (k : Fin (n+1)) (d : ℤ) :=
  if freeAt xs (xs k+d) then f xs-f (hop xs k d) else 0

def colorHamiltonian {n} (f : Spots n→ℂ) (xs : Spots n) :=
  (∑k,bondTerm f xs k (-1)) + ∑k,bondTerm f xs k 1

theorem exact_gap_row {n} (f : Spots n→ℂ) (c : Conf n) :
    colorHamiltonian f (pos c)=lap (fun c=>f (pos c)) c:=by
  unfold colorHamiltonian lap
  rw [Fin.sum_univ_succ (f:=fun k=>bondTerm f (pos c) k (-1)),
    Fin.sum_univ_castSucc (fun k=>bondTerm f (pos c) k 1)]
  simp only [bondTerm,←sub_eq_add_neg,if_pos (outer_free c).1,if_pos (outer_free c).2,
    (outer_hops c).1,(outer_hops c).2]
  rw [show f (pos c)-f (hop (pos c) 0 (-1))+(∑i : Fin n,
      if freeAt (pos c) (pos c i.succ-1) then f (pos c)-f (hop (pos c) i.succ (-1)) else 0)+
      ((∑i : Fin n,if freeAt (pos c) (pos c i.castSucc+1) then f (pos c)-f (hop (pos c) i.castSucc 1) else 0)+
      (f (pos c)-f (hop (pos c) (Fin.last n) 1)))=
      (2*f (pos c)-f (hop (pos c) 0 (-1))-f (hop (pos c) (Fin.last n) 1))+
      ((∑i : Fin n,if freeAt (pos c) (pos c i.castSucc+1) then f (pos c)-f (hop (pos c) i.castSucc 1) else 0)+
       ∑i : Fin n,if freeAt (pos c) (pos c i.succ-1) then f (pos c)-f (hop (pos c) i.succ (-1)) else 0) by ring,
    ←Finset.sum_add_distrib]
  congr 1;apply Finset.sum_congr rfl;intro i _
  by_cases I : 0<c.gap i
  · simp [(hole_free c i).1,(hole_free c i).2,I,(inner_hops c i I).1,(inner_hops c i I).2];ring
  · simp [(hole_free c i).1,(hole_free c i).2,I]

end AdS5CFT4.Perturbative.MagnonRep.Cluster
#print axioms AdS5CFT4.Perturbative.MagnonRep.Cluster.exact_gap_row
