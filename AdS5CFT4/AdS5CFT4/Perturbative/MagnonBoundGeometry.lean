import AdS5CFT4.Perturbative.MagnonPlanarDispersion

/-! # Actual nearest-neighbour hops of any finite magnon cluster on ℤ

A configuration records the first occupied site and all vacant distances
between consecutive occupied sites. Its elementary moves are identified
site by site. They include touching clusters and the one-particle sector. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Cluster
open scoped BigOperators
set_option linter.unusedSimpArgs false

@[ext] structure Conf (n : ℕ) where
  left : ℤ
  gap : Fin n→ℕ

def shift {n} (c : Conf n) (a : ℤ) : Conf n:=⟨c.left+a,c.gap⟩
def inc {n} (c : Conf n) (i : Fin n) : Conf n:=
  ⟨c.left,fun j=>c.gap j+if j=i then 1 else 0⟩
def dec {n} (c : Conf n) (i : Fin n) : Conf n:=
  ⟨c.left,fun j=>c.gap j-(if j=i then 1 else 0)⟩
/-- Suffix displacement; j=0 translates everything, j=n+1 moves nothing. -/
def push {n} (j : ℕ) (c : Conf n) : Conf n:=
  match j with
  | 0=>shift c 1
  | j+1=>if h:j<n then inc c ⟨j,h⟩ else c

theorem undo {n} (c : Conf n) (i : Fin n) (h : 0<c.gap i) : push (i.val+1) (dec c i)=c:=by
  ext j
  · simp [push,i.isLt,inc,dec]
  · by_cases J : j=i
    · subst j;simp [push,i.isLt,inc,dec];omega
    · simp [push,i.isLt,inc,dec,J]

def site {n} (c : Conf n) (k : ℕ) : ℤ:=c.left+k+∑i : Fin n,if i.val<k then (c.gap i:ℤ) else 0

theorem site_succ {n} (c : Conf n) (i : Fin n) :
    site c (i.val+1)=site c i.val+1+c.gap i:=by
  have E (j : Fin n) : (if j.val < i.val+1 then (c.gap j:ℤ) else 0)=
      (if j.val < i.val then (c.gap j:ℤ) else 0)+(if j=i then (c.gap j:ℤ) else 0):=by
    by_cases A : j=i
    · subst j;simp
    · have B : j.val≠i.val:=fun h=>A (Fin.ext h)
      by_cases C : j.val < i.val <;> simp [A,C,show (j.val < i.val+1)↔j.val < i.val by omega]
  simp only [site,E,Finset.sum_add_distrib];simp;ring

theorem site_shift {n} (c : Conf n) (a : ℤ) (k : ℕ) : site (shift c a) k=site c k+a:=by
  simp only [site,shift];ring

theorem site_inc {n} (c : Conf n) (i : Fin n) (k : ℕ) :
    site (inc c i) k=site c k+(if i.val<k then 1 else 0):=by
  have E (j : Fin n) :
    (if j.val<k then ((inc c i).gap j:ℤ) else 0)=(if j.val<k then (c.gap j:ℤ) else 0)+
      if j=i then (if i.val<k then 1 else 0) else 0:=by
    by_cases A : j=i
    · subst j;by_cases H : i.val<k <;> simp [inc,H]
    · by_cases H : j.val<k <;> simp [inc,A,H]
  simp only [site,E,Finset.sum_add_distrib];simp [inc];ring

theorem site_push {n} (c : Conf n) (j k : ℕ) (K : k≤n) :
    site (push j c) k=site c k+(if j≤k then 1 else 0):=by
  cases j with
  | zero=>simp [push,site_shift]
  | succ j=>by_cases J : j<n
            · simp [push,J,site_inc,Nat.succ_le_iff]
            · simp [push,J,show ¬j+1≤k by omega]

def outerL {n} (c : Conf n) :=push 1 (shift c (-1))
def outerR {n} (c : Conf n) :=push n c
def holeL {n} (c : Conf n) (i : Fin n) :=push i.val (dec c i)
def holeR {n} (c : Conf n) (i : Fin n) :=push (i.val+2) (dec c i)

theorem outer_sites {n} (c : Conf n) (k : Fin (n+1)) :
    site (outerL c) k=site c k-(if k.val=0 then 1 else 0) ∧
    site (outerR c) k=site c k+(if k.val=n then 1 else 0):=by
  have K := k.isLt
  rw [outerL,outerR,site_push _ _ _ (by omega),site_push _ _ _ (by omega),site_shift]
  split_ifs <;> omega

theorem hole_sites {n} (c : Conf n) (i : Fin n) (I : 0<c.gap i) (k : Fin (n+1)) :
    site (holeL c i) k=site c k+(if k.val=i.val then 1 else 0) ∧
    site (holeR c i) k=site c k-(if k.val=i.val+1 then 1 else 0):=by
  have K : k.val≤n:=by exact Nat.le_of_lt_succ k.isLt
  have E:=site_push (dec c i) (i.val+1) k K
  rw [undo c i I] at E
  rw [holeL,holeR,site_push _ _ _ K,site_push _ _ _ K]
  split_ifs at * <;> omega

/-- Sum of the active 1−P exchanges: two exterior bonds, and two more
for each genuine hole. Across touching defects the swap is the identity. -/
def lap {n} (f : Conf n→ℂ) (c : Conf n) : ℂ:=
  2*f c-f (outerL c)-f (outerR c)+∑i : Fin n,
    if 0<c.gap i then 2*f c-f (holeL c i)-f (holeR c i) else 0

end AdS5CFT4.Perturbative.MagnonRep.Cluster
#print axioms AdS5CFT4.Perturbative.MagnonRep.Cluster.hole_sites
