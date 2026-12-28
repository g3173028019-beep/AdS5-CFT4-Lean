import Mathlib

/-! Finite-support labeled fermion occupation waves for the circular Haar
problem. Each coordinate is shifted with unit weight (not the Gaussian
Bargmann derivative). Actual alternating Slater realization follows
independently. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Finsupp Finset

abbrev Tuple (N:ℕ) := Fin N → ℕ
abbrev State (N:ℕ) := Tuple N →₀ ℂ

noncomputable def basis {N:ℕ} (a:Tuple N) : State N := Finsupp.single a 1

noncomputable def lift {N:ℕ} {V:Type*} [AddCommMonoid V] [Module ℂ V]
    (f:Tuple N→V) : State N→ₗ[ℂ] V :=
  Finsupp.lsum ℂ (fun a => LinearMap.toSpanSingleton ℂ V (f a))

@[simp] theorem lift_basis {N:ℕ} {V:Type*} [AddCommMonoid V] [Module ℂ V]
    (f:Tuple N→V) (a:Tuple N) : lift f (basis a)=f a := by
  rw [lift,basis,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one]

def raiseAt {N:ℕ} (i:Fin N) (l:ℕ) (a:Tuple N) : Tuple N :=
  Function.update a i (a i+l)

def lowerAt {N:ℕ} (i:Fin N) (k:ℕ) (a:Tuple N) : Tuple N :=
  Function.update a i (a i-k)

noncomputable def Uone {N:ℕ} (i:Fin N) (l:ℕ) : State N→ₗ[ℂ] State N :=
  lift (fun a => basis (raiseAt i l a))

noncomputable def Done {N:ℕ} (i:Fin N) (k:ℕ) : State N→ₗ[ℂ] State N :=
  lift (fun a => if k≤a i then basis (lowerAt i k a) else 0)

noncomputable def U (N l:ℕ) : State N→ₗ[ℂ] State N :=
  ∑ i:Fin N,Uone i l

noncomputable def D (N k:ℕ) : State N→ₗ[ℂ] State N :=
  ∑ i:Fin N,Done i k

@[simp] theorem Uone_basis {N:ℕ} (i:Fin N) (l:ℕ) (a:Tuple N) :
    Uone i l (basis a)=basis (raiseAt i l a) := lift_basis _ _

@[simp] theorem Done_basis {N:ℕ} (i:Fin N) (k:ℕ) (a:Tuple N) :
    Done i k (basis a)=if k≤a i then basis (lowerAt i k a) else 0 := lift_basis _ _

theorem U_basis {N:ℕ} (l:ℕ) (a:Tuple N) :
    U N l (basis a)=∑ i:Fin N,basis (raiseAt i l a) := by
  simp [U,LinearMap.sum_apply]

theorem D_basis {N:ℕ} (k:ℕ) (a:Tuple N) :
    D N k (basis a)=∑ i:Fin N,if k≤a i then basis (lowerAt i k a) else 0 := by
  simp [D,LinearMap.sum_apply]

theorem cross_coords {N:ℕ} {i j:Fin N} (hij:i≠j) (k l:ℕ) (a:Tuple N) :
    Done i k (Uone j l (basis a))=Uone j l (Done i k (basis a)) := by
  rw [Uone_basis,Done_basis,Done_basis]
  have H : (raiseAt j l a) i=a i := by simp [raiseAt,hij]
  rw [H]
  by_cases h : k≤a i
  · simp only [if_pos h,Uone_basis]
    congr 1
    funext s
    by_cases h1:s=i
    · subst s; simp [lowerAt,raiseAt,hij]
    by_cases h2:s=j
    · subst s; simp [lowerAt,raiseAt,hij.symm]
    · simp [lowerAt,raiseAt,h1,h2]
  · simp [h]

theorem same_coord {N:ℕ} (i:Fin N) (k l:ℕ) (a:Tuple N) :
    Done i k (Uone i l (basis a))-Uone i l (Done i k (basis a)) =
      if a i<k ∧ k≤a i+l then basis (Function.update a i (a i+l-k)) else 0 := by
  rw [Uone_basis,Done_basis,Done_basis]
  have H : (raiseAt i l a) i=a i+l := by simp [raiseAt]
  rw [H]
  have HA : lowerAt i k (raiseAt i l a)=Function.update a i (a i+l-k) := by
    funext s; by_cases h:s=i <;> simp [lowerAt,raiseAt,h]
  rw [HA]
  by_cases hk:k≤a i
  · have hl:k≤a i+l:=by omega
    have H2 : raiseAt i l (lowerAt i k a)=Function.update a i (a i+l-k) := by
      funext s; by_cases h:s=i
      · subst s; simp [lowerAt,raiseAt]; omega
      · simp [lowerAt,raiseAt,h]
    simp [hk,hl,H2,not_lt_of_ge hk]
  · have hh:a i<k:=by omega
    by_cases hl:k≤a i+l <;> simp [hk,hl,hh]

theorem comm_basis {N:ℕ} (k l:ℕ) (a:Tuple N) :
    D N k (U N l (basis a))-U N l (D N k (basis a)) =
      ∑ i:Fin N, if a i<k ∧ k≤a i+l then basis (Function.update a i (a i+l-k)) else 0 := by
  simp only [U,D,LinearMap.sum_apply,map_sum]
  rw [show (∑ i:Fin N,∑ j:Fin N,Done j k (Uone i l (basis a))) =
      ∑ i:Fin N,∑ j:Fin N,Done i k (Uone j l (basis a)) from sum_comm]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [←sum_sub_distrib,Finset.sum_eq_single i]
  · exact same_coord i k l a
  · intro j hj hne
    rw [cross_coords hne.symm,sub_self]
  · simp

#print axioms comm_basis
end AdS5CFT4.Localization.IndexHaarStable
