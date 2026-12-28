import AdS5CFT4.Moduli.CoulombFermionRestAlgebra
import AdS5CFT4.SUSY.LatitudeChiral
import Mathlib.LinearAlgebra.Dimension.Constructions
/-! The actual massive rest solution space is the positive eigenspace
of the *Yukawa-derived* Clifford involution on one complex positive
Weyl chirality. The unused ordinary spatial Clifford direction
constructs a linear isomorphism of its two eigenspaces, and hence
exactly eight independent complex spin polarizations per oriented
root; the Majorana relation links conjugate roots/opposite frequencies. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombFermion
open Gauge Matrix Complex Finset SUSY.IIBSpin
open scoped BigOperators

theorem rest_internal_odd(d:ScalarLabel→ℝ):
    chirality*restInternal d= -(restInternal d*chirality):=by
  unfold restInternal lorentzSlash
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    ←Finset.sum_neg_distrib,chirality_anti10,smul_neg]

theorem rest_select_even(m:ℝ)(d:ScalarLabel→ℝ):
    chirality*restSelect m d=restSelect m d*chirality:=by
  unfold restSelect
  rw [mul_smul_comm,smul_mul_assoc]
  apply congrArg (fun A:M32=>((m⁻¹:ℝ):ℂ) • A)
  rw [←mul_assoc,gTime,chirality_anti10,neg_mul,mul_assoc,rest_internal_odd,
    mul_neg,neg_neg,←mul_assoc]

theorem rest_swap_even:chirality*restSwap=restSwap*chirality:=chirality_pair _ _

def restH(m:ℝ)(d:ScalarLabel→ℝ):V16→ₗ[ℂ]V16:=
    (Latitude.evenBlock (restSelect m d)).mulVecLin
def restT:V16→ₗ[ℂ]V16:=(Latitude.evenBlock restSwap).mulVecLin

theorem restH_action(m:ℝ)(d:ScalarLabel→ℝ)(v:V16):
    left (restH m d v)=restSelect m d*ᵥleft v:=
    (Latitude.even_action _ (rest_select_even m d) v).symm

theorem restT_action(v:V16):left (restT v)=restSwap*ᵥleft v:=
    (Latitude.even_action _ rest_swap_even v).symm

variable {m:ℝ}{d:ScalarLabel→ℝ}(hp:0<m)(hm:m^2=massSq d)

include hp hm in
theorem restH_twice(v:V16):restH m d (restH m d v)=v:=by
  apply left_inj_real
  rw [restH_action,restH_action,Matrix.mulVec_mulVec,actual_rest_select_square m d hp hm,Matrix.one_mulVec]

theorem restT_twice(v:V16):restT (restT v)=v:=by
  apply left_inj_real
  rw [restT_action,restT_action,Matrix.mulVec_mulVec,actual_rest_swap_square,Matrix.one_mulVec]

theorem restHT_anti(v:V16):restH m d (restT v)= -(restT (restH m d v)):=by
  apply left_inj_real
  rw [left_neg,restH_action,restT_action,restT_action,restH_action,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,actual_rest_anticommute,Matrix.neg_mulVec]

/- The following linear equivalence uses the two just-proven
involutions through their actions, keeping large concrete matrices
opaque during elementary module algebra. -/
section Count
variable (H T:V16→ₗ[ℂ]V16)
variable (H2:∀v,H (H v)=v)(T2:∀v,T (T v)=v)(HT:∀v,H (T v)= -(T (H v)))

def eigPlus:Submodule ℂ V16 where
  carrier:={v|H v=v}
  zero_mem':=H.map_zero
  add_mem':=by intro u v hu hv;change H (u+v)=_;rw [map_add,hu,hv]
  smul_mem':=by intro z v hv;change H (z • v)=_;rw [map_smul,hv]

def P(v:V16):V16:=(1/2:ℂ) • (v+H v)
def Mproj(v:V16):V16:=(1/2:ℂ) • (v-H v)

include H2 in
lemma P_fixed(v:V16):H (P H v)=P H v:=by rw [P,map_smul,map_add,H2,add_comm]
include H2 in
lemma M_signed(v:V16):H (Mproj H v)= -(Mproj H v):=by rw [Mproj,map_smul,map_sub,H2];module
lemma P_M_sum(v:V16):P H v+Mproj H v=v:=by unfold P Mproj;module

lemma plus_h(v:eigPlus H):H v.val=v.val:=v.property

def splitHalf(v:V16):eigPlus H×eigPlus H:=
    (⟨P H v,P_fixed H H2 v⟩,⟨T (Mproj H v),by
      change H (T (Mproj H v))=_
      rw [HT,M_signed H H2,map_neg,neg_neg]⟩)
def joinHalf(v:eigPlus H×eigPlus H):V16:=v.1.val+T v.2.val

def equivHalf:V16≃ₗ[ℂ](eigPlus H×eigPlus H) where
  toFun:=splitHalf H T H2 HT
  invFun:=joinHalf H T
  left_inv:=by
    intro v;change P H v+T (T (Mproj H v))=_
    rw [T2,P_M_sum]
  right_inv:=by
    intro p; apply Prod.ext <;>apply Subtype.ext
    · change P H (p.1.val+T p.2.val)=p.1.val
      unfold P
      rw [map_add,plus_h,HT,plus_h]
      module
    · change T (Mproj H (p.1.val+T p.2.val))=p.2.val
      unfold Mproj
      rw [map_add,plus_h,HT,plus_h,map_smul,map_sub,map_add,map_add,map_neg,T2]
      module
  map_add':=by
    intro u v;apply Prod.ext <;>apply Subtype.ext
    · change P H (u+v)=P H u+P H v
      unfold P;rw [map_add];module
    · change T (Mproj H (u+v))=T (Mproj H u)+T (Mproj H v)
      have J:Mproj H (u+v)=Mproj H u+Mproj H v:=by unfold Mproj;rw [map_add];module
      rw [J,map_add]
  map_smul':=by
    intro z v;apply Prod.ext <;>apply Subtype.ext
    · change P H (z • v)=z • P H v
      unfold P;rw [map_smul];module
    · change T (Mproj H (z • v))=z • T (Mproj H v)
      have J:Mproj H (z • v)=z • Mproj H v:=by unfold Mproj;rw [map_smul];module
      rw [J,map_smul]

include H2 T2 HT in
theorem half_dim:Module.finrank ℂ (eigPlus H)=8:=by
  letI:Module.Free ℂ (eigPlus H):=Module.Free.of_divisionRing ℂ _
  have E:=LinearEquiv.finrank_eq (equivHalf H T H2 T2 HT)
  rw [Module.finrank_prod,Module.finrank_pi_fintype] at E
  norm_num [Fintype.card_prod,Fintype.card_sum] at E
  omega
end Count

def restPlus(m:ℝ)(d:ScalarLabel→ℝ):Submodule ℂ V16:=eigPlus (restH m d)

include hp hm in
theorem actual_rest_spin_eight:Module.finrank ℂ (restPlus m d)=8:=
  half_dim (restH m d) restT (restH_twice hp hm) restT_twice restHT_anti

theorem actual_rest_positive_Weyl(v:V16)(h:0<m):
    restShell m d*ᵥleft v=0 ↔ v∈restPlus m d:=by
  rw [actual_rest_equation m d h,←restH_action]
  change left (restH m d v)=left v ↔ restH m d v=v
  exact left_inj_real.eq_iff

#print axioms actual_rest_spin_eight
#print axioms actual_rest_positive_Weyl
end AdS5CFT4.Moduli.CoulombFermion
