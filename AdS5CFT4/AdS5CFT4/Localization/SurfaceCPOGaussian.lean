import AdS5CFT4.Protected.AdjointGaussian

/-! A genuine finite-rank complex Gaussian realization of the
renormalized off-Levi scalar contractions of arXiv:2406.08541 (4.74).
Before multiplying by an imaginary scale for the physical negative
propagator, a single independent circular Gaussian per unordered color
pair supplies conjugate Hermitian entries. Whole-block/diagonal entries
are zero, rather than random independent eigenvalues.
The identification of this covariance as the renormalized 2d local
CPO propagator is the explicit physical input.
-/
noncomputable section
open MeasureTheory Finset Matrix Complex
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.SurfaceCPO
open AdS5CFT4.Protected.Gaussian

variable {I : Type*} [Fintype I] [LinearOrder I]
abbrev Edge (I : Type*) := I×I
abbrev State (I : Type*) := Edge I → ℂ

def key (e : Edge I) : Edge I := if e.1<e.2 then e else e.swap
def upper (e : Edge I) : Prop := e.1<e.2
instance (e : Edge I) : Decidable (upper e) := by unfold upper;infer_instance

def raw (z : State I) (e : Edge I) : ℂ :=
  if upper e then z (key e) else conj (z (key e))

def fluct {L : Type*} [DecidableEq L] (b : I→L) (σ : ℂ) (z : State I) (i j : I) : ℂ :=
  if b i=b j then 0 else σ*raw z (i,j)

theorem raw_reverse (z : State I) {i j : I} (H : i≠j) :
    raw z (j,i)=conj (raw z (i,j)) := by
  rcases lt_or_gt_of_ne H with h|h
  · simp [raw,key,upper,h,h.not_gt]
  · simp [raw,key,upper,h,h.not_gt]

theorem fluct_diag {L : Type*} [DecidableEq L] (b : I→L) (σ : ℂ) (z : State I) (i : I) :
    fluct b σ z i i=0 := by simp [fluct]

theorem key_reverse {i j : I} (H : i≠j) : key (i,j)=key (j,i) := by
  rcases lt_or_gt_of_ne H with h|h
  · simp [key,h,h.not_gt]
  · simp [key,h,h.not_gt]

theorem key_eq_iff (e f : Edge I) : key e=key f ↔ e=f ∨ e=f.swap := by
  rcases e with ⟨i,j⟩;rcases f with ⟨k,l⟩
  constructor
  · unfold key
    split_ifs <;>simp only [Prod.swap_prod_mk,Prod.mk.injEq] <;>aesop
  · intro H
    rcases H with H|H
    · exact congrArg key H
    · simp only [Prod.swap_prod_mk,Prod.mk.injEq] at H
      rcases H with ⟨rfl,rfl⟩
      by_cases K:i=j
      · subst j;rfl
      · exact key_reverse K

theorem wave_add (a b : Edge I→₀ℕ) (z : State I) :
    wave (a+b) z=wave a z*wave b z := by
  simp [wave,pow_add,Finset.prod_mul_distrib]

theorem wave_single (e : Edge I) (z : State I) : wave (Finsupp.single e 1) z=z e := by
  unfold wave
  rw [prod_eq_single e]
  · simp
  · intro f _ h;simp [Finsupp.single_eq_of_ne h]
  · simp

@[simp] theorem wave_zero (z : State I) : wave (0:Edge I→₀ℕ) z=1:=by simp [wave]

def plus : List (Edge I)→Edge I→₀ℕ
  | []=>0
  | e::w=>(if upper e then Finsupp.single (key e) 1 else 0)+plus w

def minus : List (Edge I)→Edge I→₀ℕ
  | []=>0
  | e::w=>(if upper e then 0 else Finsupp.single (key e) 1)+minus w

def rawWord (z : State I) (w : List (Edge I)) : ℂ := (w.map (raw z)).prod

theorem word_waves (z : State I) (w : List (Edge I)) :
    rawWord z w=conj (wave (minus w) z)*wave (plus w) z := by
  induction w with
  | nil => simp [rawWord,minus,plus,wave]
  | cons e w ih =>
    change raw z e*rawWord z w=_
    rw [ih]
    simp only [minus,plus,raw,wave_add,map_mul]
    split_ifs <;>simp only [wave_single,wave_zero,map_one,one_mul] <;>ring

theorem word_i (w : List (Edge I)) :
    Integrable (fun z ↦rawWord z w) (ensemble (Edge I)) := by
  simp_rw [word_waves]
  exact integrable_wave _ _

theorem word_moment (w : List (Edge I)) :
    (∫z,rawWord z w ∂ensemble (Edge I)) =
      if minus w=plus w then (multiplicity (minus w):ℂ) else 0 := by
  simp_rw [word_waves]
  by_cases H:minus w=plus w <;> simpa only [H,if_true,if_false] using wave_moment (minus w) (plus w)

theorem degree_count (w : List (Edge I)) :
    (∑ e,plus w e)+(∑e,minus w e)=w.length := by
  induction w with
  | nil=>simp [plus,minus]
  | cons e w ih=>
    simp only [plus,minus,List.length_cons,Finsupp.add_apply,Finset.sum_add_distrib]
    split_ifs <;>simp_all [Finsupp.single_apply] <;>omega

theorem odd_moment (w : List (Edge I)) (H : Odd w.length) :
    (∫z,rawWord z w ∂ensemble (Edge I))=0 := by
  rw [word_moment,if_neg]
  intro E
  have F:=degree_count w
  rw [E] at F
  obtain ⟨k,K⟩:=H
  omega

def maskedWord {L : Type*} [DecidableEq L] (b : I→L) (σ : ℂ) (z : State I) (w : List (Edge I)) : ℂ :=
  (w.map (fun e↦fluct b σ z e.1 e.2)).prod

def allOff {L : Type*} (b : I→L) (w : List (Edge I)) : Prop :=
  ∀e∈w,b e.1≠b e.2

instance {L : Type*} [DecidableEq L] (b : I→L) (w : List (Edge I)) :
    Decidable (allOff b w) := by unfold allOff;infer_instance

theorem masked_word_read {L : Type*} [DecidableEq L] (b : I→L) (σ : ℂ) (z : State I)
    (w : List (Edge I)) :
    maskedWord b σ z w=if allOff b w then σ^w.length*rawWord z w else 0 := by
  classical
  induction w with
  | nil => simp [maskedWord,rawWord,allOff]
  | cons e w ih =>
    change fluct b σ z e.1 e.2*maskedWord b σ z w=_
    rw [ih]
    have E : allOff b (e::w) ↔ b e.1≠b e.2 ∧ allOff b w := by simp [allOff]
    simp only [E]
    by_cases P:b e.1=b e.2
    · simp [fluct,P]
    · by_cases Q:allOff b w
      · simp only [P,Q,fluct,if_false,if_true,not_false_eq_true,and_self,and_true,List.length_cons,pow_succ]
        rw [if_pos P]
        change σ*raw z e*(σ^w.length*rawWord z w)=σ^w.length*σ*(raw z e*rawWord z w)
        ring
      · simp [Q]

theorem masked_word_i {L : Type*} [DecidableEq L] (b : I→L) (σ : ℂ) (w : List (Edge I)) :
    Integrable (fun z ↦ maskedWord b σ z w) (ensemble (Edge I)) := by
  classical
  simp_rw [masked_word_read]
  split_ifs
  · exact (word_i w).const_mul _
  · exact integrable_zero _ _ _

theorem masked_odd {L : Type*} [DecidableEq L] (b : I→L) (σ : ℂ) (w : List (Edge I))
    (H : Odd w.length) : (∫z,maskedWord b σ z w ∂ensemble (Edge I))=0 := by
  classical
  simp_rw [masked_word_read]
  split_ifs
  · rw [integral_const_mul,odd_moment w H,mul_zero]
  · simp

#print axioms word_moment
#print axioms masked_odd
end AdS5CFT4.Localization.SurfaceCPO
