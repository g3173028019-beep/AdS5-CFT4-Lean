import AdS5CFT4.Perturbative.QSCPhysicalChargeReadout

/-! Physical twist-two spin-2 Konishi descendant (not its
spin-zero superprimary), J1=2,J2=J3=0,S1=2,S2=0.
The actual finite-coupling QSC charge invariant from Eq.2.12
is strictly invertible on the physical real Δ≥4 branch.
No assumed interpolation of Δ(g); this is an exact readout
from *actual* leading P amplitudes given the QQ/asymptotic input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Real Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

def twistTwoM:Vec4:=![2,1,0,-1]
def konishiHat(d:ℝ):Vec4:=fun i=>((![d/2,d/2+1,-d/2,1-d/2]:Fin 4→ℝ) i:ℂ)

theorem twistTwo_injective:Function.Injective twistTwoM:=by
  intro i j H
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [twistTwoM] at H

theorem konishiHat_injective(d:ℝ)(D:4≤d):Function.Injective (konishiHat d):=by
  intro i j H
  have E:=Complex.ofReal_injective H
  fin_cases i <;>fin_cases j <;> first | rfl | (norm_num [konishiHat] at E <;> linarith)

def konishiInvariant(d:ℝ):ℝ:=(d^2-16)*(d^2-4)/96

theorem konishi_product(d:ℝ):
    (I*(∏j:Fin 4, (twistTwoM 0-konishiHat d j))/
      (∏j∈Finset.univ.erase (0:Fin 4), (twistTwoM 0-twistTwoM j)))=
      I*(konishiInvariant d:ℂ):=by
  have E:Finset.univ.erase (0:Fin 4)={1,2,3}:=by decide
  rw [E,Fin.prod_univ_four]
  norm_num [twistTwoM,konishiHat,konishiInvariant]
  push_cast
  ring

theorem physical_konishi_invariant(p r:ℂ→Vec4)(q:ℂ→Mat4)(H:RightRayQQ p r q)
    (d:ℝ)(d0:4≤d)(A R:Vec4)(C D:Mat4)
    (B:SourceAsymptotics p r q twistTwoM (konishiHat d) A R C D)(N:∀i,C.col i≠0):
    A 0*R 0=I*(konishiInvariant d:ℂ):=by
  rw [actual_physical_charge_on_ray p r q H _ _ _ _ C D B twistTwo_injective
    (konishiHat_injective d d0) N 0,konishi_product]

theorem invariant_nonneg(d:ℝ)(D:4≤d):0≤konishiInvariant d:=by
  have A:0≤d^2-16:=by nlinarith
  have B:0≤d^2-4:=by linarith
  exact div_nonneg (mul_nonneg A B) (by norm_num)

def invariantReadout(a:ℝ):ℝ:=Real.sqrt (10+Real.sqrt (36+96*a))

theorem invariant_readout(d:ℝ)(D:4≤d):invariantReadout (konishiInvariant d)=d:=by
  have E:36+96*konishiInvariant d=(d^2-10)^2:=by unfold konishiInvariant;ring
  have H:0≤d^2-10:=by nlinarith
  unfold invariantReadout
  rw [E,Real.sqrt_sq_eq_abs,abs_of_nonneg H,show 10+(d^2-10)=d^2 by ring,
    Real.sqrt_sq_eq_abs,abs_of_nonneg (by linarith)]

theorem invariant_injective: Set.InjOn konishiInvariant (Set.Ici 4):=by
  intro d D e E H
  rw [←invariant_readout d D,←invariant_readout e E,H]

theorem actual_konishi_dimension_readout(p r:ℂ→Vec4)(q:ℂ→Mat4)(H:RightRayQQ p r q)
    (d:ℝ)(d0:4≤d)(A R:Vec4)(C D:Mat4)
    (B:SourceAsymptotics p r q twistTwoM (konishiHat d) A R C D)(N:∀i,C.col i≠0):
    d=invariantReadout ((-I*(A 0*R 0)).re):=by
  rw [physical_konishi_invariant p r q H d d0 A R C D B N]
  have E: -I*(I*(konishiInvariant d:ℂ))=(konishiInvariant d:ℂ):=by
    rw [←mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul]
  rw [E,Complex.ofReal_re,invariant_readout d d0]

#print axioms physical_konishi_invariant
#print axioms actual_konishi_dimension_readout
end AdS5CFT4.Perturbative.QSC.MixedQ
