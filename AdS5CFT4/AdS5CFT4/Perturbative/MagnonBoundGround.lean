import AdS5CFT4.Perturbative.MagnonBoundFiber

/-! # Uniqueness of the bound state at the sharp one-loop fiber bottom

Zero Dirichlet excess forces every difference along every real exchange
path to equal its mean. Therefore adding a vacancy multiplies the
wavefunction by one specific suffix character, even when that character
vanishes. Induction on total vacancy number fixes the entire relative
wave up to the single amplitude of a completely adjacent cluster. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Cluster
open Complex Real
open scoped BigOperators
set_option linter.unusedSimpArgs false

theorem equality_suffix {n} {z : ℂ} {f : Conf n→ℂ} (B : Bloch z f) (H : Hilbert f)
    (E : form f=band ((n:ℝ)+1) z*size f) (r : Fin n→ℕ) (j : ℕ) (J : j≤n+1) :
    f (push j (origin r))=weight n z j*f (origin r):=by
  induction j with
  | zero=>rw [weight0];exact B _
  | succ j ih=>
    have D:=equality_cells B H E r (⟨j,by omega⟩:Fin (n+1))
    simp only [diff,Fin.val_mk,mean] at D
    rw [ih (by omega)] at D
    simp only [weight,Nat.cast_add,Nat.cast_one] at D ⊢
    linear_combination -D

theorem every_gap_induction {n} (c : Conf n) (i : Fin n) (H : 0<c.gap i) :
    (∑j,(dec c i).gap j)+1=∑j,c.gap j:=by
  calc
    (∑j,(dec c i).gap j)+1=∑j,(inc (dec c i) i).gap j:=by
      simp [inc,Finset.sum_add_distrib]
    _ = ∑j,c.gap j:=by
      have E:=undo c i H;simp only [push,dif_pos i.isLt] at E;rw [E]

theorem ground_unique {n} {z : ℂ} (Z : z≠0) {f : Conf n→ℂ} (B : Bloch z f) (H : Hilbert f)
    (E : form f=band ((n:ℝ)+1) z*size f) (r : Fin n→ℕ) :
    f (origin r)=f (origin (fun _=>0))*psi z (origin r):=by
  suffices U : ∀m : ℕ,∀s : Fin n→ℕ,(∑i,s i)=m→
      f (origin s)=f (origin (fun _=>0))*psi z (origin s) from U _ r rfl
  intro m;induction m using Nat.strong_induction_on with
  | ind m ih=>
    intro s S
    by_cases T : ∃i,0<s i
    · obtain ⟨i,I⟩:=T
      let b:=dec (origin s) i
      have D : origin b.gap=b:=rfl
      have R : push (i.val+1) b=origin s:=undo _ _ I
      have N : (∑j,b.gap j)<m:=by have K:=every_gap_induction (origin s) i I;change (∑j,b.gap j)+1=∑j,s j at K;omega
      have V:=ih _ N b.gap rfl
      have J:=equality_suffix B H E b.gap (i.val+1) (by have:=i.isLt;omega)
      rw [D,R] at J;rw [D] at V
      have L:=wave_push Z b (i.val+1) (by have:=i.isLt;omega)
      rw [R] at L
      rw [J,V,L];ring
    · have V : s=(fun _=>0):=by funext i;have K : ¬0<s i:=fun h=>T ⟨i,h⟩;omega
      subst s;simp [origin,nonzero_wave]

end AdS5CFT4.Perturbative.MagnonRep.Cluster
#print axioms AdS5CFT4.Perturbative.MagnonRep.Cluster.ground_unique
