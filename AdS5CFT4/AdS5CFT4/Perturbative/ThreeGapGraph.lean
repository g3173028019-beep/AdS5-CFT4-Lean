import AdS5CFT4.Perturbative.ThreeMagnonTrace

/-! # Self-transpose hopping on the finite three-gap simplex

An undirected bond corresponds to taking a common configuration of J−1
background letters and putting the remaining letter in either of two gaps.
This counts every allowed endpoint, also at a vanishing gap, without
assuming a gauge-theory Gram is diagonal. The transpose is with respect
to *coefficient counting* and is used to construct an eigenpolynomial. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThreeMagnon
open scoped BigOperators
set_option linter.unusedSimpArgs false
@[ext] structure Config (J : ℕ) where
  r : ℕ
  s : ℕ
  t : ℕ
  total : r+s+t=J
deriving DecidableEq

instance (J : ℕ) : Fintype (Config J) := Fintype.ofInjective
  (fun x : Config J => (⟨x.r,by have := x.total;omega⟩,⟨x.s,by have := x.total;omega⟩) : Config J → Fin (J+1) × Fin (J+1))
  (by intro a b h; have h₁ := congrArg (fun v : Fin (J+1) × Fin (J+1) => v.1.val) h
      have h₂ := congrArg (fun v : Fin (J+1) × Fin (J+1) => v.2.val) h
      have ha := a.total; have hb := b.total
      dsimp only at h₁ h₂;ext <;> omega)

inductive Leg | R | S | T deriving DecidableEq
def atLeg {J : ℕ} (i : Leg) (a : Config J) :=
  match i with | .R=>a.r | .S=>a.s | .T=>a.t

def inc {J : ℕ} (i : Leg) (a : Config J) : Config (J+1) :=
  match i with
  | .R => ⟨a.r+1,a.s,a.t,by have := a.total;omega⟩
  | .S => ⟨a.r,a.s+1,a.t,by have := a.total;omega⟩
  | .T => ⟨a.r,a.s,a.t+1,by have := a.total;omega⟩

def dec {J : ℕ} (i : Leg) (a : Config (J+1)) (h : 0<atLeg i a) : Config J :=
  match i with
  | .R => ⟨a.r-1,a.s,a.t,by have := a.total; simp [atLeg] at h;omega⟩
  | .S => ⟨a.r,a.s-1,a.t,by have := a.total; simp [atLeg] at h;omega⟩
  | .T => ⟨a.r,a.s,a.t-1,by have := a.total; simp [atLeg] at h;omega⟩

theorem pos_inc {J : ℕ} (i : Leg) (a : Config J) : 0<atLeg i (inc i a) := by cases i <;> simp [atLeg,inc]
theorem inc_dec {J : ℕ} (i : Leg) (a : Config (J+1)) (h : 0<atLeg i a) : inc i (dec i a h)=a := by
  cases i with
  | R => have h' : 0<a.r := h; ext <;> simp [inc,dec] <;> omega
  | S => have h' : 0<a.s := h; ext <;> simp [inc,dec] <;> omega
  | T => have h' : 0<a.t := h; ext <;> simp [inc,dec] <;> omega
theorem inc_inj {J : ℕ} (i : Leg) : Function.Injective (inc (J:=J) i) := by
  intro a b h
  have hr := congrArg Config.r h
  have hs := congrArg Config.s h
  have ht := congrArg Config.t h
  cases i <;> ext <;> simp [inc] at * <;> omega

variable {K : Type*} [CommRing K]
def edgeHalf {J : ℕ} (i j : Leg) (F : Config (J+1)→K) (x : Config (J+1)) : K :=
  ∑ a : Config J, if x=inc i a then F (inc i a)-F (inc j a) else 0

theorem edge_value {J : ℕ} (i j : Leg) (F : Config (J+1)→K) (x : Config (J+1)) :
    edgeHalf i j F x = if h:0<atLeg i x then F x-F (inc j (dec i x h)) else 0 := by
  unfold edgeHalf
  split
  next h =>
    rw [Finset.sum_eq_single (dec i x h)]
    · simp [inc_dec]
    · intro a _ ha
      rw [if_neg]
      intro e
      exact ha (inc_inj i (e.symm.trans (inc_dec i x h).symm))
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro a _
    rw [if_neg]
    rintro rfl
    exact h (pos_inc ..)

def edge {J : ℕ} (i j : Leg) (F : Config (J+1)→K) (x : Config (J+1)) :=
  edgeHalf i j F x + edgeHalf j i F x

def graphH {J : ℕ} (F : Config (J+1)→K) (x : Config (J+1)) :=
  edge .R .S F x+edge .S .T F x+edge .T .R F x

theorem sum_half {J : ℕ} (f v : Config (J+1)→K) (i j : Leg) :
    ∑ x, f x*edgeHalf i j v x = ∑ a : Config J,f (inc i a)*(v (inc i a)-v (inc j a)) := by
  simp only [edgeHalf,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (inc i a)]
  · simp
  · intro x _ hx; simp [hx]
  · simp

theorem sum_edge {J : ℕ} (f v : Config (J+1)→K) (i j : Leg) :
    ∑ x, f x*edge i j v x =
      ∑ a : Config J,(f (inc i a)-f (inc j a))*(v (inc i a)-v (inc j a)) := by
  simp only [edge,mul_add,Finset.sum_add_distrib]
  rw [sum_half,sum_half,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem graph_symmetric {J : ℕ} (f v : Config (J+1)→K) :
    ∑ x, f x*graphH v x = ∑ x,v x*graphH f x := by
  simp only [graphH,mul_add,Finset.sum_add_distrib,sum_edge]
  ac_rfl

end AdS5CFT4.Perturbative.ThreeMagnon
#print axioms AdS5CFT4.Perturbative.ThreeMagnon.graph_symmetric
