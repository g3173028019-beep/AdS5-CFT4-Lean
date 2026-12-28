import AdS5CFT4.SUSY.StableColorTensor
/-! Stable range N≥m. The actual centralizer column on a
distinct-color tensor contains only permutations of those
m distinct colors. No classification of small-rank trace
relations or full invariant theory is assumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open Finset Matrix
open scoped Classical BigOperators

def standard {N m:ℕ} (h:m≤N) : ColorWord N m := Fin.castLE h

lemma standard_injective {N m:ℕ} (h:m≤N) : Function.Injective (standard h) := by
  intro i j H
  exact Fin.ext (congrArg (fun k:Fin N=>k.val) H)

lemma count_one {N m:ℕ} (x:ColorWord N m) (I:Function.Injective x) (i:Fin m) :
    countColor (x i) x=1 := by
  unfold countColor
  have E:((univ:Finset (Fin m)).filter fun j=>x j=x i)={i}:=by
    ext j
    simp [I.eq_iff]
  rw [E,card_singleton]

lemma count_zero_of_nohit {N m:ℕ} (x:ColorWord N m) (t:Fin N) (H:∀i,x i≠t) :
    countColor t x=0 := by
  unfold countColor
  rw [card_eq_zero]
  exact filter_eq_empty_iff.mpr (fun i _=>H i)

lemma count_pos_of_hit {N m:ℕ} (x:ColorWord N m) (i:Fin m) : 0<countColor (x i) x := by
  exact card_pos.mpr ⟨i,by simp⟩

theorem count_standard_perm {N m:ℕ} (h:m≤N) (x:ColorWord N m)
    (H:∀t,countColor t x=countColor t (standard h)) :
    ∃π:Equiv.Perm (Fin m),x=standard h∘π := by
  have hit(i:Fin m) : ∃j,standard h j=x i := by
    by_contra! E
    have A:=count_zero_of_nohit (standard h) (x i) E
    have B:=count_pos_of_hit x i
    rw [H,A] at B
    omega
  let f:Fin m→Fin m:=fun i=>Classical.choose (hit i)
  have hf(i:Fin m):standard h (f i)=x i:=Classical.choose_spec (hit i)
  have xinj:Function.Injective x:=by
    intro i j E
    have A:countColor (x i) x=1 := by rw [H,←hf i,count_one _ (standard_injective h)]
    have B:=card_eq_one.mp A
    obtain ⟨t,ht⟩:=B
    have I:i∈(univ:Finset (Fin m)).filter (fun k=>x k=x i):=by simp
    have J:j∈(univ:Finset (Fin m)).filter (fun k=>x k=x i):=by simp [E]
    rw [ht,mem_singleton] at I J
    exact I.trans J.symm
  have fi:Function.Injective f:=fun i j E=>xinj (by rw [←hf i,←hf j,E])
  let π:=Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
  exact ⟨π,funext (fun i=>(hf i).symm)⟩

def permMatrix {N m:ℕ} (π:Equiv.Perm (Fin m)) : ColorTensor N m :=
  Matrix.of (fun x y=>if x=y∘π then 1 else 0)

def seedCoeff {N m:ℕ} (h:m≤N) (T:ColorTensor N m) (π:Equiv.Perm (Fin m)) : ℂ :=
  T (standard h∘π) (standard h)

lemma seed_perm_inj {N m:ℕ} (h:m≤N) :
    Function.Injective (fun π:Equiv.Perm (Fin m)=>standard h∘π) := by
  intro π ρ E
  apply Equiv.ext
  intro i
  exact standard_injective h (congrFun E i)

theorem seed_column {N m:ℕ} (h:m≤N) (T:ColorTensor N m) (C:centralizesAll T)
    (x:ColorWord N m) :
    T x (standard h)=∑π:Equiv.Perm (Fin m),seedCoeff h T π*permMatrix π x (standard h) := by
  by_cases E:∃π:Equiv.Perm (Fin m),x=standard h∘π
  · obtain ⟨π,rfl⟩:=E
    rw [sum_eq_single π]
    · simp [seedCoeff,permMatrix]
    · intro ρ _ H
      have J:standard h∘π≠standard h∘ρ:=fun E=>H (seed_perm_inj h E).symm
      simp [permMatrix,J]
    · simp
  · have Z:T x (standard h)=0 := by
      by_contra F
      apply E
      exact count_standard_perm h x (nonzero_preserves_counts T C x (standard h) F)
    rw [Z]
    symm
    apply sum_eq_zero
    intro π _
    have H:x≠standard h∘π:=fun e=>E ⟨π,e⟩
    simp [permMatrix,H]

#print axioms count_standard_perm
#print axioms seed_column
end AdS5CFT4.SUSY.StableColor
