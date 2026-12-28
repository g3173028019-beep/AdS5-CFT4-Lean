import AdS5CFT4.Moduli.D3ExtremalThroat
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic
/-! Actual AdS2×R³ Lorentzian product coframe, from the independently
checked extremal RN throat. Frame order z,x1,x2,x3,t. True coframe
derivatives determine the torsion-free, Lorentz-compatible
connection (Cartan uniqueness for a nondegenerate coframe).
Only the t-z factor is warped, unlike the AdS5 UV. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNDirac
open Real
abbrev Ix:=Fin 5
def eta(i:Ix):ℝ:=if i=4 then -1 else 1
def scale(ell b z:ℝ)(i:Ix):ℝ:=if i=0 ∨ i=4 then ell/z else b
def viel(ell b z:ℝ)(a μ:Ix):ℝ:=if a=μ then scale ell b z a else 0
def invViel(ell b z:ℝ)(a μ:Ix):ℝ:=if a=μ then (scale ell b z a)⁻¹ else 0
theorem scale_ne {ell b z:ℝ}(ep:0<ell)(bp:0<b)(zp:0<z)(i:Ix):scale ell b z i≠0:=by
  unfold scale;split_ifs <;>positivity
theorem actual_coframe_inverse {ell b z:ℝ}(ep:0<ell)(bp:0<b)(zp:0<z)(i j:Ix):
    (∑a:Ix,viel ell b z i a*invViel ell b z a j)=if i=j then 1 else 0:=by
  simp [viel,invViel,ite_mul,mul_ite]
  split_ifs with H
  · subst j;simp [scale_ne ep bp zp]
  · simp [H]
def induced(ell b z:ℝ)(i j:Ix):ℝ:=
  ∑a:Ix,eta a*viel ell b z a i*viel ell b z a j
theorem physical_pair(ell b z:ℝ)(v w:Ix→ℝ):
    (∑i:Ix,∑j:Ix,v i*induced ell b z i j*w j)=
      ell^2/z^2*(-v 4*w 4+v 0*w 0)+b^2*(v 1*w 1+v 2*w 2+v 3*w 3):=by
  norm_num [induced,eta,viel,scale,Fin.sum_univ_succ]
  ring
def de(ell z:ℝ)(ν a μ:Ix):ℝ:=
  if ν=0 ∧ a=μ ∧ (a=0 ∨ a=4) then -ell/z^2 else 0
theorem true_viel_jet(ell b:ℝ){z:ℝ}(zp:0<z)(a μ:Ix):
    HasDerivAt (fun u=>viel ell b u a μ) (de ell z 0 a μ) z:=by
  unfold viel scale de
  by_cases H:a=μ
  · subst μ;simp only [eq_self,ite_true,true_and]
    split_ifs
    · apply ((hasDerivAt_const z ell).div (hasDerivAt_id' z) zp.ne').congr_deriv;ring
    · exact hasDerivAt_const _ _
  · simp [H];exact hasDerivAt_const _ _
def omega(z:ℝ)(μ a b:Ix):ℝ:=
  if μ=4 then (if a=4 ∧ b=0 then 1/z else if a=0 ∧ b=4 then -1/z else 0) else 0
theorem metric_compatible (z:ℝ)(μ a b:Ix):omega z μ a b+omega z μ b a=0:=by
  unfold omega
  split_ifs <;>simp_all <;>ring
theorem coframe_torsion {ell b z:ℝ}(zp:0<z)(ν a μ:Ix):
    de ell z ν a μ-de ell z μ a ν+
      ∑j:Ix,eta a*(omega z ν a j*viel ell b z j μ-omega z μ a j*viel ell b z j ν)=0:=by
  fin_cases ν <;>fin_cases a <;>fin_cases μ <;>
    norm_num [de,eta,omega,viel,scale,Fin.sum_univ_succ] <;>field_simp [zp.ne'] <;>ring
theorem actual_electric_frame {ell z:ℝ}(ep:0<ell)(zp:0<z)(e:ℝ):
    HasDerivAt (fun z:ℝ=>e/z) (-e/z^2) z ∧
     invViel ell 1 z 0 0*invViel ell 1 z 4 4*(-e/z^2)= -e/ell^2:=by
  constructor
  · apply ((hasDerivAt_const z e).div (hasDerivAt_id' z) zp.ne').congr_deriv;ring
  · simp [invViel,scale];field_simp [zp.ne',ep.ne']
#print axioms actual_coframe_inverse
#print axioms physical_pair
#print axioms coframe_torsion
#print axioms actual_electric_frame
end AdS5CFT4.Gauge.RNDirac
