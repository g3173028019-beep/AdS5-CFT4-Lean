import AdS5CFT4.Localization.BlackStringWeyl
import AdS5CFT4.Localization.BlackR4Contraction
/-! # Ten-dimensional Weyl subtraction on the product with the round S⁵
The round internal curvature 1/L² and the mixed product curvatures zero
are geometric inputs here. The external curvatures are independently
differentiated. The Schouten tensor uses the full dimension ten. -/
open Finset
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.BlackStringProduct
open BlackStringCartan BlackStringWeyl BlackR4Contraction
abbrev Ten := I⊕Fin 5

def sectionalR (L H r : ℝ) : Ten→Ten→ℝ
  | .inl a,.inl b => sectionK (spacetimeQ L H r) (radialQ L H r) a b
  | .inr a,.inr b => if a=b then 0 else 1/L^2
  | _,_ => 0
def ric (L H r : ℝ) (a : Ten) := ∑ b,sectionalR L H r a b
def scalar (L H r : ℝ) := ∑ a,ric L H r a
def sh (L H r : ℝ) (a : Ten) := (ric L H r a-scalar L H r/18)/8
def schSection (L H r : ℝ) (a b : Ten) :=
  if a=b then 0 else sectionalR L H r a b-(sh L H r a+sh L H r b)
def tenC (L H r : ℝ) : Tensor Ten ℝ := diagonal (schSection L H r)

theorem weighted_trace : ∀a : I, (∑ b,weights a b)=0 := by decide
theorem others {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (v : ℝ) :
    (∑ b:ι, if a=b then 0 else v)=((Fintype.card ι:ℝ)-1)*v := by
  have C (b : ι) : (if a=b then 0 else v) = v-(if b=a then v else 0) := by by_cases h : b=a <;>simp_all [eq_comm]
  simp_rw [C];simp [sum_sub_distrib];ring

def ricRef (L : ℝ) : Ten→ℝ | .inl _ => -(4/L^2) | .inr _ => 4/L^2

theorem contraction {L H r : ℝ} (hL : 0<L) (hH : 0≤H) (hr : H<r) (a : Ten) :
    ric L H r a=ricRef L a := by
  cases a with
  | inl a =>
    simp only [ric,Fintype.sum_sum_type,sectionalR,sectional hL hH hr,sum_add_distrib,
      ←mul_sum,←Int.cast_sum,weighted_trace,Int.cast_zero,mul_zero,add_zero,sum_const_zero,others]
    simp [ricRef,Fintype.card_option];ring
  | inr a =>
    simp [ric,Fintype.sum_sum_type,sectionalR,ricRef,others];ring

theorem scalar_zero {L H r : ℝ} (hL : 0<L) (hH : 0≤H) (hr : H<r) : scalar L H r=0 := by
  unfold scalar;simp_rw [contraction hL hH hr];simp [Fintype.sum_sum_type,ricRef,Fintype.card_option] <;>ring

def extweight (a b : Ten) : ℤ := match a,b with | .inl i,.inl j => weights i j | _,_ => 0

theorem subtracted {L H r : ℝ} (hL : 0<L) (hH : 0≤H) (hr : H<r) (a b : Ten) :
    schSection L H r a b=X L H r*(extweight a b:ℝ) := by
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      by_cases e : i=j
      · subst j;simp [schSection,extweight,weights]
      · simp [schSection,sectionalR,sh,contraction hL hH hr,scalar_zero hL hH hr,
          ricRef,sectional hL hH hr,extweight,e];ring
    | inr j => simp [schSection,sectionalR,sh,contraction hL hH hr,scalar_zero hL hH hr,
          ricRef,extweight];ring
  | inr i =>
    cases b with
    | inl j => simp [schSection,sectionalR,sh,contraction hL hH hr,scalar_zero hL hH hr,
          ricRef,extweight];ring
    | inr j =>
      by_cases e : i=j
      · subst j;simp [schSection,extweight]
      · simp [schSection,sectionalR,sh,contraction hL hH hr,scalar_zero hL hH hr,
          ricRef,extweight,e];ring

theorem scaledDiag {ι : Type*} [DecidableEq ι] (x : ℝ) (w : ι→ι→ℤ) (a b c d : ι) :
    diagonal (fun i j ↦x*(w i j:ℝ)) a b c d=x*((diagonal w a b c d:ℤ):ℝ) := by
  unfold diagonal;split_ifs <;>push_cast <;>ring

theorem Dext (a b c d : Ten) :
    diagonal extweight a b c d=liftC (diagonal weights) a b c d := by
  cases a <;>cases b <;>cases c <;>cases d <;>simp [diagonal,extweight,liftC]

theorem ten_reduction {L H r : ℝ} (hL : 0<L) (hH : 0≤H) (hr : H<r) :
    tenC L H r=liftC (fun a b c d ↦X L H r*((diagonal weights a b c d:ℤ):ℝ)) := by
  have e : schSection L H r = fun a b ↦X L H r*(extweight a b:ℝ) :=
    funext (fun a ↦funext (subtracted hL hH hr a))
  funext a b c d;rw [tenC,e,scaledDiag,Dext]
  cases a <;>cases b <;>cases c <;>cases d <;>simp [liftC]

#print axioms ten_reduction
end AdS5CFT4.Localization.BlackStringProduct
