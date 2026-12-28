import AdS5CFT4.Localization.EllipsoidInstantonSectors
/-! # Complete charge-one coloured Young-diagram enumeration
At exactly one instanton there is no rectangle or all-Young conjecture:
the actual finite down-closed sector consists of one singleton box in
exactly one colour. All original arm/leg values and physical b=1 shifted
mass fixed-point factors are evaluated explicitly on this genuine sector.
-/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.OneBox
open EllipsoidInstantonCorner EllipsoidInstantonSectors

def singleton {N:ℕ}(i:Fin N):Fin N→Diagram:=fun j↦if j=i then {(0,0)} else ∅

theorem singleton_young{N:ℕ}(i j:Fin N):young (singleton i j):=by
  by_cases H:j=i
  · simp only [singleton,H,if_true,young,mem_singleton]
    intro p E r c R C
    subst p
    exact Prod.ext (by omega) (by omega)
  · simp [singleton,H,young]

theorem singleton_degree{N:ℕ}(i:Fin N):degree (singleton i)=1:=by
  unfold degree singleton
  simp_rw [apply_ite Finset.card]
  simp

theorem singleton_injective(N:ℕ):Function.Injective (@singleton N):=by
  intro i j E
  by_contra H
  have G:=congrArg (fun Y:Fin N→Diagram↦Y i) E
  simp [singleton,H] at G

theorem single_labels{N:ℕ}(Y:Fin N→Diagram)(H:Y∈sector N 1):
    ∃i:Fin N,Y=singleton i:=by
  have D:=((all_labels Y).mp H).1
  have Young:=((all_labels Y).mp H).2
  obtain ⟨i,I⟩:=exists_nonempty Y (by decide:0<(1:ℕ)) D
  have Card(j:Fin N):(Y j).card≤1:=by
    rw [←D,degree]
    exact single_le_sum (f:=fun l:Fin N↦(Y l).card) (fun _ _↦Nat.zero_le _) (mem_univ j)
  have Box(j:Fin N):∀p∈Y j,p=(0,0):=by
    intro p P
    have A:=row_bound (Young j) P
    have B:=col_bound (Young j) P
    exact Prod.ext (by have :=Card j;omega) (by have :=Card j;omega)
  have EqI:Y i={(0,0)}:=by
    obtain ⟨p,P⟩:=I
    have E:=Box i p P
    subst p
    ext q
    simp only [mem_singleton]
    exact ⟨Box i q,fun H↦by rwa [H]⟩
  refine ⟨i,?_⟩
  funext j
  by_cases H:j=i
  · subst j
    simpa [singleton] using EqI
  · have Z:(Y j).card=0:=by
      have T:degree Y=(∑l∈univ.erase i,(Y l).card)+(Y i).card:=by
        unfold degree
        exact (sum_erase_add _ (fun l:Fin N↦(Y l).card) (mem_univ i)).symm
      rw [EqI,card_singleton,D] at T
      have M:(Y j).card≤∑l∈univ.erase i,(Y l).card:=
        single_le_sum (f:=fun l:Fin N↦(Y l).card) (fun _ _↦Nat.zero_le _) (mem_erase.mpr ⟨H,mem_univ j⟩)
      omega
    rw [card_eq_zero.mp Z,singleton,if_neg H]

theorem sector_one(N:ℕ):sector N 1=univ.image (@singleton N):=by
  classical
  ext Y
  constructor
  · intro H
    obtain ⟨i,rfl⟩:=single_labels Y H
    exact mem_image_of_mem _ (mem_univ i)
  · intro H
    obtain ⟨i,_,rfl⟩:=mem_image.mp H
    exact (all_labels _).mpr ⟨singleton_degree i,singleton_young i⟩

theorem coefficient_one{N:ℕ}(a:Fin N→ℝ)(e1 e2:ℝ)(m:ℂ):
    coefficient a e1 e2 m 1=∑i:Fin N,fixedPoint a (singleton i) e1 e2 m:=by
  unfold coefficient
  rw [sector_one,sum_image (singleton_injective N).injOn]

theorem actual_arm{N:ℕ}(j:Fin N):arm (singleton j j) (0,0)=0:=by
  simp [singleton,arm,rowWidth,filter_singleton]
theorem actual_leg{N:ℕ}(i j:Fin N):
    leg (singleton i j) (0,0)=if j=i then 0 else -1:=by
  by_cases H:j=i
  · simp [singleton,H,leg,colHeight,filter_singleton]
  · simp [singleton,H,leg,colHeight,filter_singleton]

theorem actual_weight{N:ℕ}(a:Fin N→ℝ)(i j:Fin N):
    weight a (singleton i) 1 1 i j (0,0)=if j=i then 1 else 2+Complex.I*((a i-a j:ℝ):ℂ):=by
  unfold weight
  rw [actual_arm,actual_leg]
  by_cases H:j=i
  · subst j
    simp
  · simp [H]
    ring

#print axioms sector_one
#print axioms coefficient_one
#print axioms actual_weight
end AdS5CFT4.Localization.OneBox
