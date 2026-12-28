import AdS5CFT4.Perturbative.MagnonBoundDictionary
import AdS5CFT4.Perturbative.MagnonBoundThreshold

/-! # Exact Dirichlet calibration for the infinite color chain

Advance an occupied cluster by a lattice site, moving its particles
right-to-left. Every step is a real opposite-color exchange, each right
bond belongs to exactly one such path for that particle label. The Bloch
boundary condition fixes the total amplitude difference along the path.
Subtracting its mean gives a sharp local sum-of-squares identity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Cluster
open Complex Real
open scoped BigOperators
set_option linter.unusedSimpArgs false

theorem dec_inc {n} (c : Conf n) (i : Fin n) : dec (inc c i) i=c:=by
  ext j
  · rfl
  · by_cases I : j=i <;>simp [dec,inc,I]

theorem shift_path_hop {n} (c : Conf n) (k : Fin (n+1)) :
    pos (push k.val c)=hop (pos (push (k.val+1) c)) k 1:=by
  funext j
  have J : j.val≤n:=Nat.le_of_lt_succ j.isLt
  simp only [pos,hop,site_push _ _ _ J]
  by_cases E : j=k
  · subst j;simp
  · have N : j.val≠k.val:=fun h=>E (Fin.ext h)
    split_ifs <;>omega

theorem path_bond_iff {n} (d : Conf n) (k : Fin (n+1)) :
    (∃!c : Conf n,push (k.val+1) c=d) ↔ freeAt (pos d) (pos d k+1):=by
  by_cases H : k.val<n
  · let i : Fin n:=⟨k.val,H⟩
    have E : k=i.castSucc:=Fin.ext rfl
    rw [E,(hole_free d i).1]
    constructor
    · rintro ⟨c,L,_⟩;rw [←L];simp [push,inc,i.isLt]
    · intro I;refine ⟨dec d i,undo d i I,?_⟩
      intro c C;have V:=congrArg (fun y=>dec y i) C
      simpa only [Fin.val_castSucc,push,dif_pos i.isLt,dec_inc] using V
  · have E : k=Fin.last n:=Fin.ext (by change k.val=n;have:=k.isLt;omega)
    subst k;simp [push];exact (outer_free d).2

theorem finite_variance {q : ℕ} (d : Fin q→ℂ) (m : ℂ) (H : ∑i,d i=(q:ℂ)*m) :
    ∑i,normSq (d i)=(q:ℝ)*normSq m+∑i,normSq (d i-m):=by
  have R:=congrArg Complex.re H
  have I:=congrArg Complex.im H
  simp only [Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
    zero_mul,add_zero,sub_zero] at R I
  have E (k : Fin q) : normSq (d k-m)=normSq (d k)+normSq m-
      (2*((d k).re*m.re)+2*((d k).im*m.im)):=by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im];ring
  simp only [E,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.mul_sum,←Finset.sum_mul,R,I,Complex.normSq_apply];ring

def diff {n} (f : Conf n→ℂ) (c : Conf n) (j : ℕ) :=f (push j c)-f (push (j+1) c)
def cell {n} (f : Conf n→ℂ) (c : Conf n) :=∑i : Fin (n+1),normSq (diff f c i)
def Bloch {n} (z : ℂ) (f : Conf n→ℂ) :=∀c,f (shift c 1)=z*f c
def mean {n} (z : ℂ) (f : Conf n→ℂ) (c : Conf n) :=(z-1)*f c/((n:ℂ)+1)

theorem boundary {n} {z : ℂ} {f : Conf n→ℂ} (B : Bloch z f) (c : Conf n) :
    ∑i : Fin (n+1),diff f c i=((n+1:ℕ):ℂ)*mean z f c:=by
  rw [Fin.sum_univ_eq_sum_range]
  have T:=Finset.sum_range_sub' (fun j=>f (push j c)) (n+1)
  unfold diff
  rw [T,show push 0 c=shift c 1 by rfl,show push (n+1) c=c by simp [push],B c,mean];push_cast
  field_simp [nonzeroQ]

theorem cell_square {n} {z : ℂ} {f : Conf n→ℂ} (B : Bloch z f) (c : Conf n) :
    cell f c=band ((n:ℝ)+1) z*normSq (f c)+
      ∑i : Fin (n+1),normSq (diff f c i-mean z f c):=by
  have T:=finite_variance (fun i : Fin (n+1)=>diff f c i) (mean z f c) (boundary B c)
  rw [cell,T]
  congr 1
  rw [mean,map_div₀,map_mul,show z-1= -(1-z) by ring,Complex.normSq_neg,←Complex.ofReal_natCast,
    ←Complex.ofReal_one,←Complex.ofReal_add,Complex.normSq_ofReal,band]
  push_cast;field_simp

theorem cell_bound {n} {z : ℂ} {f : Conf n→ℂ} (B : Bloch z f) (c : Conf n) :
    band ((n:ℝ)+1) z*normSq (f c)≤cell f c:=by
  rw [cell_square B];exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _=>normSq_nonneg _))

theorem sharp_cell {n} {z : ℂ} (Z : z≠0) (c : Conf n) :
    cell (psi z) c=band ((n:ℝ)+1) z*normSq (psi z c):=by
  have W : Bloch z (psi (n:=n) z):=fun c=>by simpa using wave_shift Z c 1
  rw [cell_square W,Finset.sum_eq_zero (fun i _=>?_),add_zero]
  have I:=i.isLt
  rw [diff,wave_push Z _ _ (by omega),wave_push Z _ _ (by omega),mean]
  simp only [weight,Nat.cast_add,Nat.cast_one]
  rw [show (z+(i.val:ℂ)/((n:ℂ)+1)*(1-z))*psi z c-
      (z+((i.val:ℂ)+1)/((n:ℂ)+1)*(1-z))*psi z c-(z-1)*psi z c/((n:ℂ)+1)=0 by ring,map_zero]

end AdS5CFT4.Perturbative.MagnonRep.Cluster
#print axioms AdS5CFT4.Perturbative.MagnonRep.Cluster.path_bond_iff
#print axioms AdS5CFT4.Perturbative.MagnonRep.Cluster.cell_square
#print axioms AdS5CFT4.Perturbative.MagnonRep.Cluster.sharp_cell
