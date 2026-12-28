import AdS5CFT4.SUSY.StableColorGL
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.EquivFin
/-! Simultaneous permutation of paired color slots is classified
by the actual multiplicities of each ordered color pair. This
holds also when the number of slots exceeds the color rank. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open Matrix Finset
open scoped Classical BigOperators

abbrev PairWord (N m:ℕ) := ColorWord N m × ColorWord N m

def pairAt {N m:ℕ} (p:PairWord N m) (i:Fin m) : Fin N×Fin N := (p.1 i,p.2 i)

def histogram {N m:ℕ} (p:PairWord N m) : (Fin N×Fin N)→₀ℕ :=
  ∑i:Fin m,Finsupp.single (pairAt p i) 1

lemma histogram_count {N m:ℕ} (p:PairWord N m) (c:Fin N×Fin N) :
    histogram p c=(univ.filter (fun i=>pairAt p i=c)).card := by
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  unfold histogram
  induction (univ:Finset (Fin m)) using Finset.induction_on with
  | empty=>simp
  | insert i s hi IH=>rw [sum_insert hi,sum_insert hi,Finsupp.add_apply,IH,Finsupp.single_apply];simp [eq_comm]

theorem histogram_permutation {N m:ℕ} (p q:PairWord N m) (H:histogram p=histogram q) :
    ∃π:Equiv.Perm (Fin m),p.1=q.1∘π∧p.2=q.2∘π := by
  have E (c:Fin N×Fin N):Fintype.card {i//pairAt p i=c}=Fintype.card {i//pairAt q i=c} := by
    rw [Fintype.card_subtype,Fintype.card_subtype,←histogram_count,←histogram_count,H]
  let e (c:Fin N×Fin N):{i//pairAt p i=c}≃{i//pairAt q i=c}:=Fintype.equivOfCardEq (E c)
  let π:Equiv.Perm (Fin m):=Equiv.ofFiberEquiv e
  have J (i:Fin m):pairAt q (π i)=pairAt p i:=Equiv.ofFiberEquiv_map e i
  refine ⟨π,?_,?_⟩
  · funext i;exact (congrArg Prod.fst (J i)).symm
  · funext i;exact (congrArg Prod.snd (J i)).symm

lemma perm_left_general {N m:ℕ} (π:Equiv.Perm (Fin m)) (T:ColorTensor N m) (x y:ColorWord N m) :
    ((permMatrix π*T):ColorTensor N m) x y=T (x∘π.symm) y := by
  rw [Matrix.mul_apply,sum_eq_single (x∘π.symm)]
  · have E:x=(x∘π.symm)∘π := by funext i;simp [Function.comp_def]
    simp only [permMatrix,Matrix.of_apply,if_pos E,one_mul]
  · intro z _ H
    have E:x≠z∘π := by
      intro C
      apply H
      funext i
      have E:=congrFun C (π.symm i)
      simpa [Function.comp_def] using E.symm
    simp only [permMatrix,Matrix.of_apply,if_neg E,zero_mul]
  · simp

lemma perm_right_general {N m:ℕ} (π:Equiv.Perm (Fin m)) (T:ColorTensor N m) (x y:ColorWord N m) :
    ((T*permMatrix π):ColorTensor N m) x y=T x (y∘π) := by
  rw [Matrix.mul_apply,sum_eq_single (y∘π)]
  · simp [permMatrix]
  · intro z _ H
    simp [permMatrix,H]
  · simp

def permCommutant {N m:ℕ} (T:ColorTensor N m) : Prop :=
  ∀π:Equiv.Perm (Fin m),Commute T (permMatrix π)

theorem commutant_histogram {N m:ℕ} (T:ColorTensor N m) (H:permCommutant T)
    (p q:PairWord N m) (E:histogram p=histogram q) :
    T p.1 p.2=T q.1 q.2 := by
  obtain ⟨π,U,V⟩:=histogram_permutation p q E
  have J:=congrArg (fun M:ColorTensor N m=>M q.1 p.2) ((H π.symm).eq)
  rw [perm_right_general,perm_left_general,Equiv.symm_symm,←U] at J
  have E:p.2∘π.symm=q.2:=by rw [V];funext i;simp [Function.comp_def]
  rw [E] at J
  exact J.symm

#print axioms histogram_permutation
#print axioms commutant_histogram
end AdS5CFT4.SUSY.StableColor
