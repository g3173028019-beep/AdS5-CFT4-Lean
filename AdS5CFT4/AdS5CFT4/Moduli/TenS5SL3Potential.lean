import AdS5CFT4.Moduli.TenS5SL3GaugeTraceAll
import Mathlib.LinearAlgebra.Matrix.Adjugate
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open Finset Matrix ChiralTTGeometry ChiralE6
open scoped Matrix BigOperators
def gaugeMiss(g:Pair15):Axis:=if bOf g<3 then missLow g else missHigh g
def gaugeCoeff(P Q:Mat3)(g:Pair15):ℝ:=if mixed g then 1 else if aOf g<3 then P 0 0 else Q 0 0
lemma cert_gaugeMiss_half(g:Pair15):mixed g=false→(gaugeMiss g<3↔aOf g<3):=by fin_cases g <;>decide
lemma actual_newGauge_mixed(g:Pair15)(h:mixed g=true):newLabel (.inl g)=.inl (subAxis (aOf g),subAxis (bOf g)):=by simp [newLabel,h]
lemma actual_newGauge_inside(g:Pair15)(h:mixed g=false):newLabel (.inl g)=.inr (gaugeMiss g,0):=by simp [newLabel,h,gaugeMiss]
lemma actual_sector_gauge_diag(P Q:Mat3)(g:Pair15):sectorUpper P Q (.inl g) (.inl g)=gaugeCoeff P Q g:=by
 unfold sectorUpper signedPush
 calc _=blockMat 1 P Q (newLabel (.inl g)) (newLabel (.inl g)):=by
        calc _=(bs (newLabel (.inl g)))^2*blockMat 1 P Q (newLabel (.inl g)) (newLabel (.inl g)):=by ring
             _=_:=by rw [actual_bs_square,one_mul]
      _=_:=by
        cases h:mixed g with
        | true=>rw [actual_newGauge_mixed g h];simp [blockMat,gaugeCoeff,h]
        | false=>rw [actual_newGauge_inside g h];simp [blockMat,atHalf,gaugeCoeff,h,cert_gaugeMiss_half g h] <;> split_ifs <;> rfl
lemma actual_sector_gauge_off(P Q:Mat3)(g k:Pair15)(h:g≠k):sectorUpper P Q (.inl g) (.inl k)=0:=by
 have N:newLabel (.inl g)≠newLabel (.inl k):=by intro E;apply h;have H:=congrArg oldLabel E;rw [cert_SL3_labels.2,cert_SL3_labels.2] at H;exact Sum.inl.inj H
 have Z:blockMat 1 P Q (newLabel (.inl g)) (newLabel (.inl k))=0:=by
   cases hg:mixed g with
   | false=>cases hk:mixed k with
     | false=>
       rw [actual_newGauge_inside g hg,actual_newGauge_inside k hk] at N ⊢
       have H:gaugeMiss g≠gaugeMiss k:=by intro E;apply N;rw [E]
       simp [blockMat,H]
     | true=>rw [actual_newGauge_inside g hg,actual_newGauge_mixed k hk];rfl
   | true=>cases hk:mixed k with
     | false=>rw [actual_newGauge_mixed g hg,actual_newGauge_inside k hk];rfl
     | true=>
       rw [actual_newGauge_mixed g hg,actual_newGauge_mixed k hk] at N ⊢
       have H:(subAxis (aOf g),subAxis (bOf g))≠(subAxis (aOf k),subAxis (bOf k)):=by intro E;apply N;rw [E]
       simp [blockMat,H]
 unfold sectorUpper signedPush;rw [Z];ring
/-- Actual 2×2 tensor minor exactly dual gauge weight, det P=1. -/
lemma actual_SL3_cofactor(P Q:Mat3)(hPQ:P*Q=1)(dp:P.det=1):Q 0 0=P 1 1*P 2 2-P 1 2*P 2 1:=by
 have H:adjugate P*P=1:=by rw [Matrix.adjugate_mul,dp,one_smul]
 have E:Q=adjugate P:=by
   calc _=(adjugate P*P)*Q:=by rw [H,one_mul]
        _=_:=by rw [Matrix.mul_assoc,hPQ,mul_one]
 rw [E,Matrix.adjugate_apply,Matrix.det_fin_three];norm_num [Matrix.updateRow_apply,Pi.single_apply] <;>ring
/-- Raw actual 27 gauge traces reduce after symmetric inverse det1. -/
theorem actual_SL3_trace_reduced(P Q:Mat3)(symP:Pᵀ=P)(symQ:Qᵀ=Q)(hPQ:P*Q=1)(hQP:Q*P=1)(dp:P.det=1)(dq:Q.det=1)(g:Pair15):rawSectorGaugeTrace P Q g=if mixed g then 6*(P 0 0+Q 0 0) else 12:=by
 unfold rawSectorGaugeTrace
 cases hm:mixed g with
 | false=>simp [hm,hPQ,hQP] <;>norm_num [Matrix.trace_one]
 | true=>
   have A:P 1 2=P 2 1:=by have H:=congrArg (fun M:Mat3=>M 2 1) symP;exact H
   have B:Q 1 2=Q 2 1:=by have H:=congrArg (fun M:Mat3=>M 2 1) symQ;exact H
   have C:=actual_SL3_cofactor P Q hPQ dp
   have D:=actual_SL3_cofactor Q P hQP dq
   simp only [if_true]
   rw [←A] at C
   rw [←B] at D
   rw [←A,←B]
   linear_combination (-2)*C+(-2)*D
/-- Original BHS Eq4.14 potential, full five scalar P/Q path. -/
def originalSectorV(P Q:Mat3):ℝ:=(1/60)*(∑g:Pair15,∑k:Pair15,sectorUpper P Q (.inl g) (.inl k)*(5*(ordinaryJ g*ordinaryJ k).trace+(ordinaryJ g*sectorUpper P Q*(ordinaryJ k)ᵀ*sectorLower P Q).trace))
theorem actual_SL3_potential_of_trace(P Q:Mat3)(symP:Pᵀ=P)(symQ:Qᵀ=Q)(hPQ:P*Q=1)(hQP:Q*P=1)(dp:P.det=1)(dq:Q.det=1)(Hraw:∀g:Pair15,sectorGaugeTrace P Q g=rawSectorGaugeTrace P Q g):originalSectorV P Q= -9-(3/2)*(P 0 0+Q 0 0):=by
 have E(g:Pair15):(∑k:Pair15,sectorUpper P Q (.inl g) (.inl k)*(5*(ordinaryJ g*ordinaryJ k).trace+(ordinaryJ g*sectorUpper P Q*(ordinaryJ k)ᵀ*sectorLower P Q).trace))=gaugeCoeff P Q g*(5*(ordinaryJ g*ordinaryJ g).trace+sectorGaugeTrace P Q g):=by
   rw [sum_eq_single g]
   · rw [actual_sector_gauge_diag];rfl
   · intro k _ hk;rw [actual_sector_gauge_off P Q g k hk.symm,zero_mul]
   · simp
 unfold originalSectorV
 simp_rw [E,actual_Jtrace,Hraw,actual_SL3_trace_reduced P Q symP symQ hPQ hQP dp dq]
 unfold gaugeCoeff
 norm_num [aOf,bOf,mixed,Fin.sum_univ_succ] <;>ring
/-- Exact physical all-five-scalar potential, every original gauge
row checked. JHEP05(2020)134 App.A.9 independent corroboration. -/
theorem actual_SL3_potential(P Q:Mat3)(symP:Pᵀ=P)(symQ:Qᵀ=Q)(hPQ:P*Q=1)(hQP:Q*P=1)(dp:P.det=1)(dq:Q.det=1):originalSectorV P Q= -9-(3/2)*(P 0 0+Q 0 0):=actual_SL3_potential_of_trace P Q symP symQ hPQ hQP dp dq (actual_all_sectorGaugeTrace P Q)
#print axioms actual_sector_gauge_diag
#print axioms actual_sector_gauge_off
#print axioms actual_SL3_cofactor
#print axioms actual_SL3_trace_reduced
#print axioms actual_SL3_potential
end AdS5CFT4.Moduli.ChiralSL3
