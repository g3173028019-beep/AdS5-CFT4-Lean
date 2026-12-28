import AdS5CFT4.Perturbative.BMNCyclicTrace

/-! # Literal rooted cyclic cuts of a two-impurity color word

The cut list counts positions, not distinct substrings. These identities
are used to collapse the exact two-matrix differential vertex to a finite
sum over the length of the detached vacuum trace. -/
namespace AdS5CFT4.Perturbative.BMN
open scoped BigOperators
variable {S : Type*} [AddCommMonoid S]
def cutSum (f : Bool) (w : Word) (F : Word → Word → S) : S :=
  ((cuts f w).map fun p => F p.1 p.2).sum

theorem cut_cons (f g : Bool) (w : Word) (F : Word → Word → S) :
    cutSum f (g::w) F = (if g=f then F [] w else 0) + cutSum f w (fun a b=> F (g::a) b) := by
  by_cases h : g=f <;> simp [cutSum,cuts,h,List.sum_append,Function.comp_def]

theorem cut_append (f : Bool) (u v : Word) (F : Word → Word → S) :
    cutSum f (u++v) F = cutSum f u (fun a b=> F a (b++v)) + cutSum f v (fun a b=>F (u++a) b) := by
  induction u generalizing F with
  | nil => simp [cutSum,cuts]
  | cons g u ih =>
    simp only [List.cons_append,cut_cons,ih]
    ac_rfl

theorem cut_zero (f : Bool) (w : Word) : cutSum f w (fun _ _=> (0:S))=0 := by
  induction w with
  | nil => rfl
  | cons g w ih => simp [cut_cons,ih]

theorem cut_z_empty (r : ℕ) (F : Word → Word → S) : cutSum false (zs r) F=0 := by
  induction r generalizing F with
  | zero => rfl
  | succ r ih => simp [zs_succ,cut_cons,ih]

theorem cut_z_actual (r : ℕ) (F : Word → Word → S) :
    cutSum true (zs r) F = ∑ a ∈ Finset.range r, F (zs a) (zs (r-1-a)) := by
  induction r generalizing F with
  | zero => simp [cutSum,cuts]
  | succ r ih =>
    rw [zs_succ,cut_cons,if_pos rfl,ih,Finset.sum_range_succ']
    simp only [List.nil_append,zs_zero,Nat.add_sub_cancel,Nat.sub_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    rw [zs_succ]
    congr 2
    omega

theorem rooted_pair (f : Bool) (u v : Word) (G : Word → S) :
    cutSum f (u++v) (fun a b=>G (b++a)) =
      cutSum f u (fun a b => G (b++v++a)) + cutSum f v (fun a b=>G (b++u++a)) := by
  rw [cut_append]
  simp [List.append_assoc]

theorem cut_x_one (r : ℕ) (u v : Word) (F : Word → Word → S) :
    cutSum false (zs r++(false::u++v)) F =
      F (zs r) (u++v) + cutSum false (u++v) (fun a b => F (zs r++(false::a)) b) := by
  rw [cut_append,cut_z_empty]
  simp [cut_cons]

end AdS5CFT4.Perturbative.BMN
