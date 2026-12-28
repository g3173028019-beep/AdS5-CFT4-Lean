import AdS5CFT4.Localization.TwistedBetheGridDerivative
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Data.ZMod.Basic
/-! Actual r=0 rectangular standard Bethe grid as a finite additive
group. Logarithmic derivative of the literal elliptic kernel inherits
the two actual periods, then genuine modular addition of coordinates
identifies each row weight with a group difference. -/
noncomputable section
open Complex Finset Function
namespace AdS5CFT4.Localization.TwistedBethe

theorem L_period (τ:ℂ)(δ:Fin 3→ℂ)(d:ℂ)(H:Function.Periodic (kernel τ δ) d):
    Function.Periodic (L τ δ) d:=by
  intro z
  have E:deriv (fun w↦kernel τ δ (w+d)) z=deriv (kernel τ δ) z:=by rw [show (fun w↦kernel τ δ (w+d))=kernel τ δ from funext H]
  rw [deriv_comp_add_const] at E
  unfold L
  rw [E,H]

theorem L_lattice {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1)(a b:ℕ)(z:ℂ):
    L τ δ (z-(a:ℂ)-(b:ℂ)*τ)=L τ δ z:=by
  have H:=L_period τ δ 1 (kernelOne τ δ)
  have J:=L_period τ δ τ (kernelTau T δ B)
  have P:Function.Periodic (L τ δ) (a:ℂ):=by
    simpa only [nsmul_eq_mul,mul_one] using H.nsmul a
  have Q:Function.Periodic (L τ δ) ((b:ℂ)*τ):=by
    simpa only [nsmul_eq_mul] using J.nsmul b
  rw [Q.sub_eq,P.sub_eq]

variable {m n:ℕ}[NeZero m][NeZero n]
abbrev GridGroup(m n:ℕ):=ZMod m×ZMod n

def groupPoint(τ:ℂ)(g:GridGroup m n):ℂ:=(g.1.val:ℂ)/(m:ℂ)+(g.2.val:ℂ)*τ/(n:ℂ)
def labelEquiv (m n:ℕ)[NeZero m][NeZero n]:Label m n≃GridGroup m n:=
  (ZMod.finEquiv m).toEquiv.prodCongr (ZMod.finEquiv n).toEquiv

theorem equiv_val {k:ℕ}[NeZero k](j:Fin k):(ZMod.finEquiv k j).val=j.val:=by
  cases k with
  | zero=>exact False.elim (NeZero.ne 0 rfl)
  | succ k=>rfl

theorem mapped_point (τ:ℂ)(p:Label m n):
    groupPoint τ (labelEquiv m n p)=rawPoint τ m n 0 p:=by
  unfold groupPoint labelEquiv rawPoint point stepY
  change ((ZMod.finEquiv m p.1).val:ℂ)/(m:ℂ)+((ZMod.finEquiv n p.2).val:ℂ)*τ/(n:ℂ)=_
  rw [equiv_val,equiv_val]
  simp only [Nat.cast_zero,zero_div,add_zero]
  ring

def physicalGrid(τ:ℂ)(p:GridGroup m n):ℂ:=centered τ m n 0 ((labelEquiv m n).symm p)

theorem physical_diff (τ:ℂ)(p q:GridGroup m n):
    physicalGrid τ q-physicalGrid τ p=groupPoint τ q-groupPoint τ p:=by
  unfold physicalGrid
  rw [centered_diff,←mapped_point,←mapped_point]
  simp only [Equiv.apply_symm_apply]

theorem val_divmod {k:ℕ}[NeZero k](x y:ZMod k):
    ((x+y).val:ℂ)/(k:ℂ)+(↑((x.val+y.val)/k):ℂ)=(x.val:ℂ)/(k:ℂ)+(y.val:ℂ)/(k:ℂ):=by
  have K:(k:ℂ)≠0:=by exact_mod_cast (NeZero.ne k)
  have H:(((x.val+y.val)%k:ℕ):ℂ)+(k:ℂ)*(((x.val+y.val)/k:ℕ):ℂ)=(x.val:ℂ)+(y.val:ℂ):=by
    exact_mod_cast Nat.mod_add_div (x.val+y.val) k
  rw [ZMod.val_add]
  field_simp [K]
  linear_combination H

theorem group_shift (τ:ℂ)(p g:GridGroup m n):
    groupPoint τ (p+g)-groupPoint τ p=groupPoint τ g-
      (↑((p.1.val+g.1.val)/m):ℂ)-(↑((p.2.val+g.2.val)/n):ℂ)*τ:=by
  unfold groupPoint
  simp only [Prod.fst_add,Prod.snd_add]
  have A:=val_divmod p.1 g.1
  have B:=val_divmod p.2 g.2
  linear_combination A+τ*B

theorem physical_weight_shift {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1)(p g:GridGroup m n):
    L τ δ (physicalGrid τ (p+g)-physicalGrid τ p)=L τ δ (groupPoint τ g):=by
  rw [physical_diff,group_shift]
  exact L_lattice T δ B _ _ _
#print axioms physical_weight_shift
end AdS5CFT4.Localization.TwistedBethe
