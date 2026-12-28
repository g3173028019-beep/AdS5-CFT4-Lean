import AdS5CFT4.Gauge.KasnerEinstein
import AdS5CFT4.Gauge.IIBRoundUplift
/-! Selected Kasner-AdS5 × round S5 frame EOM. The already-checked
product curvature splitting and actual round S5 frame curvature/RR
Hodge source are reused. The external curvature is the independently
measured orthonormal Kasner curvature, not a constant-AdS Riemann
substitution. We use the standard covariance of orthonormal-frame
Ricci under a frame reordering and the product top-form closedness
of the earlier generic IIB theorem; no arbitrary additional fields. -/
noncomputable section
namespace AdS5CFT4.Gauge.Kasner
open Real Matrix
open scoped BigOperators
open AdS5CFT4.Gauge.IIBProduct
open AdS5CFT4.Moduli.IIB
open AdS5CFT4.Moduli.IIB.RR
set_option maxRecDepth 3000
def index : Fin 5→Kasner.I:=![τ,space 0,space 1,space 2,r]
theorem index_inj:Function.Injective index:=by intro i j h;fin_cases i <;>fin_cases j <;>simp_all [index,r,τ,space]
theorem frame_signature(i j:Fin 5): (if index i=index j then sign (index i) else 0)=AdS5CFT4.Moduli.IIB.flat5 i j:=by
  fin_cases i <;>fin_cases j <;>norm_num [index,sign,r,τ,space,AdS5CFT4.Moduli.IIB.flat5]
def measuredExternal(L:ℝ)(p:Fin 3→ℝ)(t z:ℝ)(i j:Fin 5):ℝ:=
  ∑c:Kasner.I,sign c*physicalCurv L p t z c (index i) c (index j)
def measuredSphere(L:ℝ)(lp:0<L)(y:AdS5CFT4.Gauge.IIBProduct.X)(i j:Fin 5):ℝ:=
  pull (Round.internalFrame L lp y).E (IIBProduct.ricci (Round.patch L lp) y) i j
def tenFrameRicci(L:ℝ)(lp:0<L)(p:Fin 3→ℝ)(t z:ℝ)(y:AdS5CFT4.Gauge.IIBProduct.X):J→J→ℝ
  | .inl i,.inl j=>measuredExternal L p t z i j
  | .inr i,.inr j=>measuredSphere L lp y i j
  | _,_=>0
theorem actual_external_frame {L t z:ℝ}(lp:0<L)(tp:0<t)(zp:0<z){p:Fin 3→ℝ}(h:Condition p)(i j:Fin 5):
    measuredExternal L p t z i j=(-(4/L^2))*AdS5CFT4.Moduli.IIB.flat5 i j:=by
  unfold measuredExternal
  rw [original_vacuum_AdS5 lp tp zp h]
  rw [←frame_signature]
  split_ifs <;>ring
theorem actual_internal_frame {L:ℝ}(lp:0<L)(y:AdS5CFT4.Gauge.IIBProduct.X)(i j:Fin 5):
    measuredSphere L lp y i j=(4/L^2)*(1:AdS5CFT4.Gauge.IIBProduct.M) i j:=by
  have A:=Round.actual_round_internal lp y
  unfold IIBProduct.internalEinstein at A
  unfold measuredSphere
  rw [A,pull_smul,(Round.internalFrame L lp y).isometry]
  rfl
theorem product_exact_field_equations {L t z:ℝ}(lp:0<L)(tp:0<t)(zp:0<z){p:Fin 3→ℝ}(h:Condition p)
    (y:AdS5CFT4.Gauge.IIBProduct.X):
    (∀i j:J,tenFrameRicci L lp p t z y i j=RRstress (4/L) (join i) (join j)) ∧
    HodgePair (F5 (4/L)) (F5 (4/L)):=by
  refine ⟨?_,star_selfdual _⟩
  intro i j
  cases i with
  | inl i=>cases j with
    | inl j=>exact (actual_external_frame lp tp zp h i j).trans (physical_source_left lp i j).symm
    | inr j=>exact (mixed_src (4/L) i j).1.symm
  | inr i=>cases j with
    | inl j=>exact (mixed_src (4/L) j i).2.symm
    | inr j=>exact (actual_internal_frame lp y i j).trans (physical_source_right lp i j).symm
#print axioms product_exact_field_equations
end AdS5CFT4.Gauge.Kasner
