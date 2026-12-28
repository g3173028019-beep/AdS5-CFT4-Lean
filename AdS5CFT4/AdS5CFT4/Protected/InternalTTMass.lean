import AdS5CFT4.Protected.InternalTTFlux
import AdS5CFT4.Gauge.IIBKKTensorLichnerowicz
/-! Physical sphere tensor metric sector in normal-frame jets,
first block S5 and second block AdS5. The round tidal term
must be retained: rough eigenvalue 10 produces mass 12,
not 10 or 18. The input curvature and rough eigenvalue are
tensorial identifications of the separately checked angular
chart data. No nonlinear KK truncation is asserted. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT
open Real Matrix
open Finset
open AdS5CFT4.Gauge.IIBLinear
open AdS5CFT4.Gauge.IIBLinear.GL
open AdS5CFT4.Gauge.IIBProduct (I J M MM block)

theorem round_unit_tidal(H:M)(E:DDMat I)(L:ℝ)(ht:H.trace=0)(hm:H.IsSymm)
 (round:∀i k j q:I,lowerRiemann E i k j q=((1:M) i j*(1:M) k q-(1:M) i q*(1:M) k j)/L^2)
 (i j:I):curvatureTidal (1:M) H E i j= -H i j/L^2:=by
 unfold curvatureTidal
 simp only [inv_one,one_mul,mul_one,round]
 have A:(∑k:I,∑q:I,(((1:M) i j*(1:M) k q-(1:M) i q*(1:M) k j)/L^2)*H k q)=
  ((1:M) i j/L^2)*H.trace-H j i/L^2:=by
   have B(k q:I):(((1:M) i j*(1:M) k q-(1:M) i q*(1:M) k j)/L^2)*H k q=
      ((1:M) i j/L^2)*((1:M) k q*H k q)-((1:M) k j*((1:M) i q*H k q))/L^2:=by ring
   simp_rw [B,sum_sub_distrib,←mul_sum,←sum_div]
   simp [Matrix.one_apply,Matrix.trace,Matrix.diag,ite_mul,eq_comm]
 rw [A,ht,mul_zero,zero_sub]
 have S:H j i=H i j:=congrArg (fun m:M=>m i j) hm
 rw [S,neg_div]

def sphereModeResidual(s g:M)(E S:DDMat I)(P:ModeJet)(L:ℝ)(i j:J):ℝ:=
 modeRicci s g E S P i j-internalRRMode P L i j

theorem actual_internal_mode_rows{g:M}(hg:g.det≠0)(E S:DDMat I)(P:ModeJet)
 (tt:TTJet (1:M) P)(tt2:TTSecond (1:M) P.H E P.F)(L:ℝ)
 (ein:∀i j:I,ricciJet (1:M) 0 E i j=(4/L^2)*(1:M) i j)
 (round:∀i k j q:I,lowerRiemann E i k j q=((1:M) i j*(1:M) k q-(1:M) i q*(1:M) k j)/L^2)
 (rough:∀i j:I,roughLaplacian (1:M) (normalHessian (1:M) P.H E P.F) i j= -(10/L^2)*P.H i j):
 (∀i j:I,sphereModeResidual (1:M) g E S P L (.inl i) (.inl j)=
    ((12/L^2)*P.Y-angularLaplacian g P)*P.H i j/2)∧
 (∀i j:I,sphereModeResidual (1:M) g E S P L (.inr i) (.inr j)=0)∧
 (∀i j:I,sphereModeResidual (1:M) g E S P L (.inl i) (.inr j)=0)∧
 (∀i j:I,sphereModeResidual (1:M) g E S P L (.inr i) (.inl j)=0):=by
 have ht:P.H.trace=0:=by
   have T:((1:M)⁻¹*P.H).trace=0:=(actual_mode_trace (1:M) P).trans tt.trace0
   simpa using T
 obtain ⟨A,B,C,D⟩:=actual_TT_product_rows (g:=(1:M)) (by simp) hg E S P tt
 refine ⟨?_,?_,?_,?_⟩
 · intro i j
   unfold sphereModeResidual
   rw [A,TT_Ricci_lichnerowicz (1:M) P.H E P.F (by simp) tt2 (4/L^2) ein]
   unfold shiftedLichnerowicz
   rw [rough,round_unit_tidal P.H E L ht tt2.tensorSymm round]
   change P.Y*((-(-(10/L^2)*P.H i j)-2*(-P.H i j/L^2))/2+
     4/L^2*P.H i j)-angularLaplacian g P*P.H i j/2-(4/L^2)*(P.Y*P.H i j)=_
   ring
 · intro i j;rw [sphereModeResidual,B];simp [internalRRMode,AdS5CFT4.Gauge.IIBProduct.block]
 · intro i j;rw [sphereModeResidual,C];simp [internalRRMode,AdS5CFT4.Gauge.IIBProduct.block]
 · intro i j;rw [sphereModeResidual,D];simp [internalRRMode,AdS5CFT4.Gauge.IIBProduct.block]

theorem scalar_mass_from_nonzero_row (L Y wave amplitude:ℝ)(hn:amplitude≠0):
 ((12/L^2)*Y-wave)*amplitude/2=0 ↔ wave=(12/L^2)*Y:=by
 rw [div_eq_zero_iff,mul_eq_zero]
 simp [hn,eq_comm];constructor <;>intro h <;>linarith

theorem boundary_k2_dimension(Δ:ℝ):Δ*(Δ-4)=12 ↔ Δ=6∨Δ= -2:=by
 constructor
 · intro H
   have E:(Δ-6)*(Δ+2)=0:=by nlinarith
   rcases mul_eq_zero.mp E with a|a
   · left;linarith
   · right;linarith
 · rintro (rfl|rfl) <;>norm_num

#print axioms round_unit_tidal
#print axioms actual_internal_mode_rows
#print axioms scalar_mass_from_nonzero_row
#print axioms boundary_k2_dimension
end AdS5CFT4.Protected.KK.InternalTT
