import AdS5CFT4.Moduli.TenS5SL3UpliftTau
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open Finset Matrix ChiralTTGeometry ChiralE6
open scoped Matrix BigOperators
/-- Actual K spectrum in the latitude, low S2, high S2 frame. -/
def angEig(a b:ℝ):Fin 5→ℝ:= ![1,a,a,b,b]
def angBlock(a b:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=Matrix.diagonal (angEig a b)
lemma actual_ang_det(a b:ℝ):(angBlock a b).det=a^2*b^2:=by
 rw [angBlock,Matrix.det_diagonal]
 norm_num [angEig,Fin.prod_univ_succ];ring
/-- BHS 5.25 volume read, δ=Delta, ρ=Delta^(−2/3)>0. Tangent orthonormal frame and original physical metric inverse factor ρ are the geometric inputs. -/
theorem actual_warp_fourth(a b ρ δ:ℝ)(ha:0<a)(hb:0<b)(hr:0<ρ)
 (H:δ^2=ρ^5/(angBlock a b).det)(J:ρ^3*δ^2=1):ρ^4=a*b:=by
 rw [actual_ang_det] at H
 have E:ρ^3*(ρ^5/(a^2*b^2))=1:=by rw [←H,J]
 field_simp [ha.ne',hb.ne'] at E
 have F:(ρ^4)^2=(a*b)^2:=by linear_combination E
 exact (sq_eq_sq₀ (pow_nonneg hr.le 4) (mul_nonneg ha.le hb.le)).mp F
lemma actual_weighted_pos(x y c s:ℝ)(hx:0<x)(hy:0<y)(hc:0≤c)(hs:0≤s)(H:c+s=1):0<c*x+s*y:=by
 by_cases h:0<c
 · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hs hy.le)
 · have hz:c=0:=by linarith
   have hs':s=1:=by linarith
   simpa [hz,hs'] using hy
lemma actual_positive_weights(P Q:Mat3)(hp:0<P 0 0)(hq:0<Q 0 0)(c s:ℝ)(hc:0≤c)(hs:0≤s)(H:c+s=1):0<aWeight P c s ∧ 0<bWeight Q c s:=by
 constructor
 · simpa [aWeight,mul_comm] using actual_weighted_pos (P 0 0) 1 c s hp zero_lt_one hc hs H
 · have E:s+c=1:=by linarith
   simpa [bWeight,mul_comm] using actual_weighted_pos (Q 0 0) 1 s c hq zero_lt_one hs hc E
/-- Physical inverse SL2 matrix in original BHS Eq5.31, ρ^-2=Delta^(4/3). -/
def upliftInvTau(P Q:Mat3)(c s ρ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=(ρ^2)⁻¹ • tauNumer P Q c s
/-- The true determinant-one inverse matrix; hypotheses on P,Q are encoded in the already proven detH=ab. -/
theorem actual_upliftInvTau_det(P Q:Mat3)(c s ρ:ℝ)(hr:0<ρ)
 (H:(tauNumer P Q c s).det=aWeight P c s*bWeight Q c s)
 (W:ρ^4=aWeight P c s*bWeight Q c s):(upliftInvTau P Q c s ρ).det=1:=by
 unfold upliftInvTau
 rw [Matrix.det_smul,Fintype.card_fin,H,←W]
 field_simp [hr.ne'] <;>ring
/-- Project ordered doublet convention: Im tau=1/m11, Re tau=m01/m11.
The diagonal-swapped doublet ordering in Bobev et al. Eq2.49 reads 1/m00 instead. -/
def readUpliftTau(m:Matrix (Fin 2) (Fin 2) ℝ):ℂ:=Complex.mk (m 0 1/m 1 1) (1/m 1 1)
def explicitUpliftTau(H:Matrix (Fin 2) (Fin 2) ℝ)(ρ:ℝ):ℂ:=Complex.mk (H 0 1/H 1 1) (ρ^2/H 1 1)
lemma actual_tauNumer_11_pos(P Q:Mat3)(c s:ℝ)(hq:0<Q 1 1)(hp:0<P 2 2)(hc:0≤c)(hs:0≤s)(H:c+s=1):0<tauNumer P Q c s 1 1:=by
 simpa [tauNumer,tensorI,tensorJ,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] using actual_weighted_pos (Q 1 1) (P 2 2) c s hq hp hc hs H
/-- Selected nonlinear uplift τ read, globally upper-half plane wherever both squared angle weights sum to one. -/
theorem actual_uplift_tau(P Q:Mat3)(c s ρ:ℝ)(hr:0<ρ)(hq:0<Q 1 1)(hp:0<P 2 2)(hc:0≤c)(hs:0≤s)(H:c+s=1):
 readUpliftTau (upliftInvTau P Q c s ρ)=explicitUpliftTau (tauNumer P Q c s) ρ ∧ 0<(explicitUpliftTau (tauNumer P Q c s) ρ).im:=by
 have h:=actual_tauNumer_11_pos P Q c s hq hp hc hs H
 constructor
 · apply Complex.ext <;> simp [readUpliftTau,explicitUpliftTau,upliftInvTau,Matrix.smul_apply,smul_eq_mul] <;>field_simp [hr.ne',h.ne'] <;>ring
 · exact div_pos (pow_pos hr 2) h
/-- BHS normalized inverse SL2 block on the original polar S5 chart.
Standard round tangent orthonormal basis/volume and BHS warp are named inputs. -/
theorem actual_SL3_polar_uplift(P Q:Mat3)(symP:Pᵀ=P)(symQ:Qᵀ=Q)(hPQ:P*Q=1)(hQP:Q*P=1)(dp:P.det=1)(dq:Q.det=1)(pP:P.PosDef)(pQ:Q.PosDef)
 (c s ρ δ:ℝ)(u v:Tri→ℝ)(hc:c^2+s^2=1)(hu:∑j:Tri,(u j)^2=1)(hv:∑j:Tri,(v j)^2=1)(hr:0<ρ)
 (H:δ^2=ρ^5/(angBlock (aWeight P (c^2) (s^2)) (bWeight Q (c^2) (s^2))).det)(J:ρ^3*δ^2=1):
 ρ^4=aWeight P (c^2) (s^2)*bWeight Q (c^2) (s^2) ∧
 (((ρ^2)⁻¹ • rawTauNumer P Q (sphereY c s u v)):TauMat).det=1 ∧
 readUpliftTau ((ρ^2)⁻¹ • rawTauNumer P Q (sphereY c s u v))=explicitUpliftTau (tauNumer P Q (c^2) (s^2)) ρ ∧
 0<(explicitUpliftTau (tauNumer P Q (c^2) (s^2)) ρ).im:=by
 obtain ⟨L,R,_,_⟩:=actual_polar_dots c s u v hu hv
 obtain ⟨a,b⟩:=actual_positive_weights P Q pP.diag_pos pQ.diag_pos (c^2) (s^2) (sq_nonneg c) (sq_nonneg s) hc
 have W:=actual_warp_fourth _ _ ρ δ a b hr H J
 have D:=actual_tauNumer_det P Q symP symQ hPQ hQP dp dq (c^2) (s^2)
 have T:=actual_uplift_tau P Q (c^2) (s^2) ρ hr pQ.diag_pos pP.diag_pos (sq_nonneg c) (sq_nonneg s) hc
 rw [actual_tauNumer_read,L,R]
 exact ⟨W,actual_upliftInvTau_det P Q (c^2) (s^2) ρ hr D W,T.1,T.2⟩
#print axioms actual_SL3_polar_uplift
#print axioms actual_ang_det
#print axioms actual_warp_fourth
#print axioms actual_upliftInvTau_det
#print axioms actual_uplift_tau
end AdS5CFT4.Moduli.ChiralSL3
